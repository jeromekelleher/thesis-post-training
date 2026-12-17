"""Check every published dataset, then run the replay which each batch requires.

The structural pass reads the files and pinned commits without Lean. It covers the expected files,
record fields, identities, source families, splits, exposures, contexts and imports, and compares
each task with its ledger. The replay pass starts the per-batch tools in separate processes, one at
a time unless --jobs allows more. Both passes report every failure before the command returns.

Only a run without --structure-only and --only validates the corpus. Others end with PARTIAL.
"""
import argparse
import json
import os
import re
import signal
import subprocess
import sys
import time
import zipfile
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path

from batch_manifests import INVENTORY_DIR, batch_manifests
from blueprint_lean import Problem, parse_module
from derived_library import (check_pins, header_imports, module_path, output_problems, project_closure, quote,
                             read_text, show)
from pilot_snapshot import INVENTORY, ROOT, check, sha
from split_registry import (CHAPTERS, DATASETS, check_exposure, evidence_split, family_splits, ledger_targets,
                            shown_families)

TOOLS = Path(__file__).resolve().parent
EXPOSURES = {"public-development", "blind"}
REPLAY_TIMEOUT = 4 * 3600  # seconds for one replay, which may build a pinned library first

RECORD = {"id": str, "family": str, "split": str, "source_revision": str}
TASK = RECORD | {"formal_revision": str, "source": dict, "reading": str, "declaration": str, "proof_role": str,
                 "context": dict, "statement": str, "completion": str}
PILOT = RECORD | {"kind": str, "formal_revision": str, "informal": str, "reviewed_target": str, "context": dict,
                  "declaration": str, "statement": str, "completion": str, "expected": str}
DERIVED = RECORD | {"kind": str, "exposure": str, "exposes": list, "formal_revision": str}
ATTEMPT = {"record_id": str, "prompt_context": str, "candidate": str, "accepted": bool, "tools": list}
# Each of these files must exist. Other records need a batch ledger, and evidence its own directory.
SCHEMAS = {
    "identity-table/evaluations.jsonl": {"family": str, "split": str, "source_revision": str, "kind": str,
                                         "first_n": int, "last_n": int, "counts": list},
    "numeric/items.jsonl": DERIVED | {"prompt": str, "answer": int, "restriction": dict, "n": int, "m": int,
                                      "quantity": str, "sources": list, "verifier": dict},
    "statement/derived.jsonl": DERIVED | {"batch": str, "source": dict, "reading": str, "formal": list,
                                          "review": dict, "proofs": dict},
    "critic/derived.jsonl": DERIVED | {"claim": str, "flaw": str, "source": dict, "repair": dict,
                                       "decision": dict, "expected": str},
    "augmentation/derived.jsonl": DERIVED | {"relation": str, "evidence": str},
    "verified_program/derived.jsonl": DERIVED | {"source": dict, "implementation": list, "correctness": list,
                                                 "module_sources": dict, "example": dict, "review": dict},
    "evaluation/evidence_index.jsonl": {"id": str, "kind": str, "batch": str, "split": str, "exposure": str,
                                        "evidence": dict, "mode": str, "outcome": str, "author_review": str},
    "evaluation/fresh_attempts.jsonl": ATTEMPT,
    "evaluation/machine_attempt.jsonl": ATTEMPT,
    "evaluation/authoring_attempts.jsonl": {"family": str, "attempt": int, "outcome": str},
    **{f"{kind}/pilot.jsonl": PILOT for kind in ("compiler_repair", "critic", "proof", "tactic", "verified_program")},
}
# Each manifest pins its Lean modules and the digests of the files exported with it.
MANIFESTS = {"numeric/manifest.json": ["numeric/items.jsonl"],
             "evaluation/derived_manifest.json": ["statement/derived.jsonl", "critic/derived.jsonl",
                                                  "augmentation/derived.jsonl", "verified_program/derived.jsonl",
                                                  "evaluation/evidence_index.jsonl"]}
OTHER_FILES = {"SCHEMA.md", "DERIVED.md", "evaluation/capture.json", "evaluation/pilot-sources.zip"}


class Report:
    """Collect every problem, so that one bad file or row cannot hide the next."""

    def __init__(self):
        self.problems = []

    def attempt(self, where, function, *args):
        try:
            return function(*args)
        except (ValueError, KeyError, TypeError, IndexError, AttributeError, OSError, Problem) as exc:
            detail = str(exc) if isinstance(exc, (ValueError, Problem)) else f"{type(exc).__name__}: {exc}"
            self.problems.append(detail if where in detail else f"{where}: {detail}")
            return None


def load(path):
    rows, name = [], path.relative_to(ROOT)
    for number, line in enumerate(read_text(path).removesuffix("\n").split("\n"), 1):
        try:
            rows.append(json.loads(line))
        except json.JSONDecodeError as exc:
            raise ValueError(f"{name}:{number}: {exc}") from exc
        check(isinstance(rows[-1], dict), f"{name}:{number}: expected an object")
    return rows


def check_fields(row, schema, where):
    for field, kind in schema.items():
        value = row.get(field)
        check(type(value) is kind if kind in (int, bool) else isinstance(value, kind),
              f"{where}: field {field} must be {kind.__name__}")
        check(kind is not str or value or field == "candidate", f"{where}: empty field {field}")


@cache
def import_closure(module, revision):
    """Return the Thesis modules which `module` imports at one revision, checking all their imports."""
    direct = [m for m in header_imports(show(revision, module_path(module))) if m.split(".")[0] == "Thesis"]
    return frozenset(project_closure(direct, lambda path: show(revision, path)))


@cache
def theorems(text):
    """Map the statement of each theorem in a source, without its name, to the names which have it."""
    found = {}
    for name, entry in parse_module("", text, False):
        if entry["kind"] in ("theorem", "lemma"):
            found.setdefault(" ".join(quote(text, entry)["statement"].split()[2:]), []).append(name)
    return found


def check_context(row, splits, where):
    """Authenticate a pre-declaration context, its imports and what follows it.

    Neither may declare the target or repeat its statement under another name. The check
    recognizes syntactically matching statements."""
    ref, revision = row["context"], row["formal_revision"]
    text = show(revision, ref["path"])
    check(text is not None, f"{where}: {ref['path']} is missing at {revision}")
    lines = "".join(line + "\n" for line in text.split("\n")[:ref["lines"]])
    prefix = text.encode()[:ref["bytes"]].decode() if "bytes" in ref else lines
    check(prefix.count("\n") == ref["lines"], f"{where}: context length differs")
    check(sha(prefix) == ref["sha256"], f"{where}: context digest differs")
    statement, rest = row["statement"], text[len(prefix):]
    check(rest.startswith(statement), f"{where}: the context is not followed by the statement")
    check(rest.startswith(statement + " :=") and all(
        statement.count(a) == statement.count(b) for a, b in ("()", "[]", "{}", "⟨⟩")),
        f"{where}: the statement does not end at its proof")
    module = ref["path"].removeprefix("lean/").removesuffix(".lean").replace("/", ".")
    check(header_imports(prefix) == header_imports(text), f"{where}: the context omits part of the module header")
    check(module_path(module) not in import_closure(module, revision), f"{where}: an import supplies the target itself")
    earlier = {name for name, _ in parse_module("", prefix, False)}
    check(row["declaration"] not in earlier, f"{where}: the context already declares the target")
    shown, restated = shown_families(prefix), " ".join(statement.split()[2:])
    check(restated not in theorems(prefix), f"{where}: the context proves the target as {theorems(prefix).get(restated)}")
    for path in import_closure(module, revision):
        imported = show(revision, path)
        names = theorems(imported).get(restated, [])
        check(not names, f"{where}: {path} proves the target as {names}")
        check(row["declaration"] not in dict(parse_module(path, imported, False)),
              f"{where}: {path} supplies the target itself")
        shown |= shown_families(imported)
    check_exposure(row["split"], shown, splits, where)
    return rest


def check_source(row, where):
    """Compare a quoted span with the pinned thesis."""
    source = row["source"]
    lo, hi = source["lines"]
    text = show(row["source_revision"], source["path"])
    check(text is not None, f"{where}: {source['path']} is missing at {row['source_revision']}")
    lines = text.removesuffix("\n").split("\n")
    check(1 <= lo <= hi <= len(lines), f"{where}: invalid source span")
    check(source["text"] == "\n".join(lines[lo - 1:hi]), f"{where}: quoted source differs")


def check_task(row, ledger, targets, items, where):
    """Compare a task with everything that its ledger and the chapter index say about it."""
    check(row["family"] in ledger["targets"], f"{where}: family is not a ledger target")
    check(row["declaration"] in targets, f"{where}: {row['declaration']} is not in the ledger")
    family, path, name = targets[row["declaration"]]
    target, item = ledger["targets"][family], items[family]
    span = target.get("source_lines", {}).get(name, item["lines"])
    role, = (role for role, names in ledger["task_roles"].items() if name in names)
    expected = dict(family=family, id=f"{family}/{name}", split=ledger["split"], reading=target["reading"],
                    proof_role=role, formal_revision=ledger["formal_revision"],
                    source_revision=ledger["source_revision"])
    for field, value in expected.items():
        check(row[field] == value, f"{where}: {field} differs from the ledger")
    check(row["context"]["path"] == path, f"{where}: context path differs from the ledger")
    check((row["source"]["path"], row["source"]["lines"]) == (item["file"], span["lines"] if isinstance(span, dict) else span),
          f"{where}: source span differs from the chapter index")


def check_row(row, schema, splits, revision, where):
    check_fields(row, schema, where)
    if "source_revision" in row:
        check(row["source_revision"] == revision, f"{where}: thesis revision differs")
    if "exposure" in row:
        check(row["exposure"] in EXPOSURES, f"{where}: unknown exposure")
        # Answers and proofs committed here are public. Only an attempt can have been blind.
        check(row["exposure"] != "blind" or row.get("mode") == "blind attempt",
              f"{where}: a published record is not blind")
    if "exposes" in row:
        stated = [entry["family"] for entry in row["exposes"]]
        check(check_exposure(row["split"], stated, splits, where) == row["exposes"], f"{where}: wrong exposures")
    if "source" in row:
        check_source(row, where)
    if schema in (TASK, PILOT):
        rest = check_context(row, splits, where)
        if schema is TASK:
            proof = row["statement"] + " :=" + row["completion"]
            check(rest.startswith(proof) and rest[len(proof):][:1] in ("", "\n"),
                  f"{where}: the proof is not the source text after the statement")


def check_manifest(name, outputs):
    """Compare a manifest with its commit, and its outputs with the digests it records."""
    path = DATASETS / name
    pins = json.loads(path.read_text(encoding="utf-8"))
    check_pins(pins)
    problems = output_problems(path, pins, [DATASETS / output for output in outputs])
    for output in outputs:
        if output != "evaluation/evidence_index.jsonl" and (DATASETS / output).is_file():
            # Statement and subgoal records name the revision of their batch instead.
            stale = [row["id"] for row in load(DATASETS / output) if row["formal_revision"] != pins["formal_revision"]
                     and row["kind"] != "statement" and row.get("relation") != "subgoal"]
            problems += [f"{output} names another revision in {stale}"] if stale else []
    check(not problems, "; ".join(problems))


def unpublished():
    """List the batch ledgers whose task files have not been exported."""
    return [batch for batch in batch_manifests() if not (DATASETS / batch / "tasks.jsonl").is_file()]


def check_pilot_evidence():
    """Compare the pilot's captured session and source archive with the records and digests that use them."""
    ledger = json.loads(INVENTORY.read_text())
    with zipfile.ZipFile(DATASETS / "evaluation/pilot-sources.zip") as archive:
        stored = {name: sha(archive.read(name).decode()) for name in archive.namelist()}
    pinned = {path: digest for path, digest in ledger["historical_files"].items() if path.startswith("lean/")}
    check(stored == pinned, f"pilot-sources.zip differs from results.json in {sorted(dict(stored.items() ^ pinned.items()))}")
    capture = json.loads(read_text(DATASETS / "evaluation/capture.json"))
    for kind, fields in (("compiler_repair", ("failed_completion", "expected_error")),
                         ("tactic", ("goals_before", "goals_after"))):
        for row in load(DATASETS / kind / "pilot.jsonl"):
            changed = [field for field in fields if row.get(field) != capture[field]]
            check(not changed, f"{row['id']}: {changed} differ from capture.json")


def check_ledgers():
    """`batch_manifests` skips a file without targets, and its replay with it. Only these two may lack them."""
    skipped = {path.stem for path in INVENTORY_DIR.glob("*.json")} - batch_manifests().keys() - {"chapters", "results"}
    check(not skipped, f"ledgers without targets: {sorted(skipped)}")


def expected_files():
    return [*SCHEMAS, *MANIFESTS, *sorted(OTHER_FILES)]


def check_structure():
    """Validate all files without Lean. Return the number of records in each file, and all problems."""
    report, counts, ids = Report(), {}, {}
    chapters, manifests = json.loads(CHAPTERS.read_text()), batch_manifests()
    items = {item["id"]: item for item in chapters["items"]}
    report.problems += [f"missing dataset file {name}" for name in expected_files() if not (DATASETS / name).is_file()]
    report.problems += [f"{batch}: the ledger has no published tasks.jsonl, run its replay tool with --export"
                        for batch in unpublished()]
    report.attempt("inventory", check_ledgers)
    report.attempt("pilot evidence", check_pilot_evidence)
    splits = report.attempt("splits", family_splits) or {}
    unknown = sorted(splits.keys() - items.keys())
    report.problems += [f"source families missing from the chapter index: {unknown}"] if unknown else []
    for name, outputs in MANIFESTS.items():
        if (DATASETS / name).is_file():
            report.attempt(name, check_manifest, name, outputs)

    for path in sorted(p for p in DATASETS.rglob("*") if not p.is_dir()):
        name = path.relative_to(DATASETS).as_posix()
        batch = path.parent.name if path.name == "tasks.jsonl" and path.parent.parent == DATASETS else None
        if name in MANIFESTS or name in OTHER_FILES:
            continue
        if re.fullmatch(r"[\w-]+/evidence/[\w-]+\.jsonl", name):
            rows = report.attempt(name, load, path)
            if rows:
                report.attempt(name, evidence_split, path, rows, splits, manifests)
            continue
        if batch and batch not in manifests:
            report.problems.append(f"{name} has no batch ledger")
        elif not batch and name not in SCHEMAS:
            report.problems.append(f"{name} is not a known dataset file")
        else:
            rows, schema = report.attempt(name, load, path) or [], TASK if batch else SCHEMAS[name]
            targets = report.attempt(f"{batch}.json", ledger_targets, manifests[batch]) or {} if batch else {}
            counts[name] = len(rows)
            for number, row in enumerate(rows, 1):
                where = f"{name}:{number}"
                report.attempt(where, check_row, row, schema, splits, chapters["source_revision"], where)
                if batch:
                    report.attempt(where, check_task, row, manifests[batch], targets, items, where)
                if "id" in row:
                    # Ledgers may share a source item, so a task is identified within its batch.
                    key = (batch, row["id"]) if batch else row["id"]
                    if key in ids:
                        report.problems.append(f"{where}: id also used at {ids[key]}")
                    ids.setdefault(key, where)
            absent = sorted(targets.keys() - {row.get("declaration") for row in rows})
            report.problems += [f"{name}: no task for {absent}"] if absent else []
            digest = manifests[batch].get("tasks_sha256") if batch else None
            if batch and manifests[batch].get("capture") == "git-snapshot" and digest != sha(read_text(path)):
                report.problems.append(f"{name}: the ledger does not pin this file's digest")
    pilot = {key for key, where in ids.items() if "/pilot.jsonl" in where}
    if pilot != set(json.loads(INVENTORY.read_text())["record_ids"]):
        report.problems.append("the pilot records differ from those in results.json")
    return counts, report.problems


def runner(batch, manifest):
    """Choose the replay tool which a ledger was written for."""
    if manifest.get("capture") == "git-snapshot":
        return ["replay_modules.py", batch]
    if batch == "counting":
        return ["replay_counting.py"]
    check("fresh_attempt" in manifest, f"no replay tool handles {batch}")
    return ["replay_algorithm.py", batch]


def replays():
    """List (name, command, shares the working tree's Lake build). Nothing here depends on which files exist."""
    plan = [("pilot", ["validate_datasets.py", "--pilot-only"], False),
            ("definition-baseline", ["validate_datasets.py", "--check-current"], False),
            ("approval-pins", ["pin_approvals.py"], False),
            ("audit-control", ["check_library_audit.py"], False),
            ("partition-repairs", ["check_partition_repairs.py"], False)]
    plan += [(batch, runner(batch, manifest), False) for batch, manifest in batch_manifests().items()]
    plan += [("identity-table", ["check_identity_table.py"], True), ("numeric", ["numeric_items.py"], True),
             ("derived", ["derived_records.py"], True)]
    return plan


def run(name, command, timeout=REPLAY_TIMEOUT):
    if not (TOOLS / command[0]).is_file():
        return name, f"tools/{command[0]} is not installed", 0.0
    started = time.monotonic()
    # Lean runs as a grandchild, so a timeout or an interrupt has to end the whole process group.
    process = subprocess.Popen([sys.executable, str(TOOLS / command[0]), *command[1:]], cwd=ROOT, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, start_new_session=True)
    problem = None
    try:
        output, _ = process.communicate(timeout=timeout)
        if process.returncode:
            problem = f"exit code {process.returncode}"
    except subprocess.TimeoutExpired:
        os.killpg(process.pid, signal.SIGKILL)
        output, problem = process.communicate()[0], f"stopped after {timeout} seconds"
    except BaseException:
        os.killpg(process.pid, signal.SIGKILL)
        raise
    elapsed = time.monotonic() - started
    print(f"{'FAIL' if problem else 'PASS'} {name} ({elapsed:.0f}s): {' '.join(command)}\n"
          + re.sub(r"^", "    ", output.rstrip()[-6000:], flags=re.M), flush=True)
    return name, problem, elapsed


def replay_all(only=(), jobs=1, timeout=REPLAY_TIMEOUT):
    """Run the plan in order. Return the failures, and the names which ran and which did not.

    With more than one job, the replays which share the working tree's Lake build still run in turn."""
    plan = replays()
    names = [name for name, _, _ in plan]
    unknown = set(only) - set(names)
    check(not unknown, f"unknown replay: {sorted(unknown)}")
    chosen = [entry for entry in plan if not only or entry[0] in only]
    lanes = [[entry] for entry in chosen if not entry[2]] + [[entry for entry in chosen if entry[2]]]

    def lane(entries):
        return [run(name, command, timeout) for name, command, _ in entries]
    with ThreadPoolExecutor(jobs) as pool:
        results = [row for rows in pool.map(lane, lanes) for row in rows]
    ran = [name for name, _, _ in results]
    return {name: problem for name, problem, _ in results if problem}, ran, [n for n in names if n not in ran]


def validate(structure_only=False, only=(), jobs=1, timeout=REPLAY_TIMEOUT):
    counts, problems = check_structure()
    print(f"Structure: {sum(counts.values())} records in {len(counts)} files, {len(problems)} problems.", flush=True)
    for problem in problems:
        print(f"FAILED structure: {problem}", flush=True)
    failures, ran, skipped = {}, [], [name for name, _, _ in replays()]
    if not structure_only:
        failures, ran, skipped = replay_all(only, jobs, timeout)
        for name, problem in failures.items():
            print(f"FAILED {name}: {problem}")
        print(f"{len(ran) - len(failures)} of {len(ran)} replays passed.")
    failed = bool(problems or failures)
    if skipped:
        print(f"PARTIAL: {len(skipped)} of {len(ran) + len(skipped)} replays did not run ({', '.join(skipped)}). "
              f"{'Some checks failed.' if failed else 'The checks that ran passed.'} This does not validate the corpus.")
    else:
        print("FAILED: the corpus is not valid." if failed else "COMPLETE: every structural check and replay passed.")
    return int(failed)


def positive(text):
    value = int(text)
    if value < 1:
        raise argparse.ArgumentTypeError("must be at least 1")
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--structure-only", action="store_true", help="skip the Lean replays, a partial run")
    parser.add_argument("--only", nargs="+", default=(), metavar="NAME", help="run only these replays, a partial run")
    parser.add_argument("--jobs", type=positive, default=1, metavar="N",
                        help="replays to run at once (default 1). Each can use a CPU and several gigabytes")
    parser.add_argument("--timeout", type=positive, default=REPLAY_TIMEOUT, metavar="SECONDS",
                        help="limit for each replay (default %(default)s)")
    args = parser.parse_args()
    return validate(args.structure_only, args.only, args.jobs, args.timeout)


if __name__ == "__main__":
    raise SystemExit(main())
