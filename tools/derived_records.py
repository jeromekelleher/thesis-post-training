"""Export or verify the statement, critic, augmentation, program and evidence records.

The records point to proofs, sources and evidence which are already published. Their text is copied
from pinned revisions at export time. After a ledger, task file or evidence file changes, commit it
and rerun `--export`. No record here claims an author review beyond the approval pin or the decision
it cites.
"""
import argparse
import json
import re

from batch_manifests import batch_manifests
from blueprint_lean import parse_module, strip_lean
from check_rulegen_buffer import compositions
from derived_catalog import AUGMENTATIONS, BLIND_ATTEMPTS, CRITICS, PILOT_PROGRAMS, PROGRAMS
from derived_library import (BULK_TIMEOUT, check_pins, committed_inputs, library, output_problems, pin, pinned_file,
                             project_closure, publish, quote, show)
from pilot_snapshot import INVENTORY, ROOT, check, sha
from review_status import decision, review
from split_registry import (CHAPTERS, DATASETS, check_exposure, evidence_split, family_splits, ledger_targets,
                            library_families, published, shown_families, split_of)
from validate_datasets import check_proof, elaborate, records
from witness_checks import recompute

PUBLIC = "public-development"
OUTPUTS = {kind: DATASETS / path for kind, path in {
    "statement": "statement/derived.jsonl", "critic": "critic/derived.jsonl",
    "augmentation": "augmentation/derived.jsonl", "program": "verified_program/derived.jsonl",
    "evidence": "evaluation/evidence_index.jsonl"}.items()}
MANIFEST = DATASETS / "evaluation/derived_manifest.json"


class Sources:
    """The chapter index, splits and pinned files which every builder reads."""

    def __init__(self, pins):
        chapters = json.loads(CHAPTERS.read_text())
        self.pins, self.revision = pins, chapters["source_revision"]
        self.items = {item["id"]: item for item in chapters["items"]}
        self.splits = family_splits(ignore=tuple(OUTPUTS.values()) + (DATASETS / "numeric",))
        self.batches = batch_manifests()
        self.declarations = {}
        for path in pins["files"]:
            for name, entry in parse_module(path, self.library_text(path), False) if path.endswith(".lean") else ():
                if not entry["private"]:
                    check(name not in self.declarations, f"{name} is declared twice in the pinned library")
                    self.declarations[name] = entry

    def base(self, record_id, kind, family, shown=(), modules=()):
        """Start a record. `shown` lists the families it quotes, and `modules` what a user imports."""
        check(family in self.items, f"{record_id}: unknown source family {family}")
        split = split_of(family, self.splits, record_id)
        if modules:
            shown = {*shown, *library_families(self.pins["formal_revision"], tuple(modules))}
        return dict(id=record_id, kind=kind, family=family, split=split, exposure=PUBLIC,
                    exposes=check_exposure(split, shown, self.splits, record_id), source_revision=self.revision)

    def span(self, family, lines=None):
        path, (lo, hi) = self.items[family]["file"], lines or self.items[family]["lines"]
        text = pinned_file(self.revision, path).split("\n")
        check(1 <= lo <= hi <= len(text), f"invalid source span for {family}")
        return dict(path=path, lines=[lo, hi], text="\n".join(text[lo - 1:hi]))

    def library_text(self, path):
        check(path in self.pins["files"], f"{path} is not in the pinned library")
        text = show(self.pins["formal_revision"], path)
        check(text is not None and sha(text) == self.pins["files"][path], f"pinned input unavailable: {path}")
        return text

    def quote(self, name, theorem=False):
        """Quote the declaration with this qualified name from the pinned library."""
        check(name in self.declarations, f"declaration not found in the pinned library: {name}")
        entry = self.declarations[name]
        check(not theorem or entry["kind"] in ("theorem", "lemma"), f"{name} is a {entry['kind']} and proves nothing")
        return quoted(name, entry, self.library_text(entry["file"]))


def quoted(name, entry, text):
    return dict(declaration=name, kind=entry["kind"], module=entry["file"], line=entry["line"], **quote(text, entry))


def families_of(parts):
    return {family for part in parts for family in published().get(part["declaration"], ())}


def statements(src):
    """One informal/formal pair per ledger target. Proofs stay in the batch's task file."""
    discrepancies = {}
    for entry in CRITICS:
        discrepancies.setdefault(entry["family"], []).append("critic/" + entry["id"])
    for batch, ledger in src.batches.items():
        tasks, revision = DATASETS / batch / "tasks.jsonl", ledger["formal_revision"]
        tasks = {t["declaration"]: t for t in records(tasks)} if tasks.is_file() else {}
        names = {(family, name): full for full, (family, _, name) in ledger_targets(ledger).items()}
        for family, target in ledger["targets"].items():
            if not target["declarations"]:
                continue
            path, formal = "lean/" + target["file"], []
            text = show(revision, path)
            entries = dict(parse_module(path, text, False))
            for name in target["declarations"]:
                part, task = quoted(names[family, name], entries[names[family, name]], text), None
                if part["declaration"] in tasks:
                    task = tasks[part["declaration"]]
                    check((task["family"], task["formal_revision"]) == (family, revision)
                          and task["statement"].split() == part["statement"].split(),
                          f"{batch}: the published task for {name} differs from its ledger")
                formal.append(part | dict(task=task and task["id"]))
            found = sum(part["task"] is not None for part in formal)
            yield dict(src.base(f"statement/{batch}/{family}", "statement", family, families_of(formal)),
                       formal_revision=revision, batch=batch, source=src.span(family),
                       reading=target["reading"], formal=formal,
                       proofs=dict(path=f"datasets/{batch}/tasks.jsonl" if found else None,
                                   status="published" if found == len(formal) else
                                   "partly published" if found else "no published task"),
                       review=review([part["declaration"] for part in formal], revision, batch, family,
                                     target["reading"]),
                       discrepancies=discrepancies.get(family, []))


def lean_check(src, entry):
    if "statement" in entry:
        return dict(imports=entry["modules"], statement=entry["statement"], proof=entry["proof"])
    if "refutes" in entry:
        return dict(imports=entry["modules"], **src.quote(entry["refutes"], theorem=True))
    return None


def critics(src):
    for entry in CRITICS:
        repair = {}
        if "repair" in entry:
            repair = src.quote(entry["repair"], theorem="bounded" not in entry)
            repair |= (dict(evidence="finite check only", records=entry["bounded"]) if "bounded" in entry
                       else dict(evidence="proved"))
        shown = families_of([repair] if repair else [])
        if "reading" in entry:
            repair |= dict(reading=entry["reading"])
        evidence = lean_check(src, entry)
        check(evidence or "decision" in entry, f"{entry['id']} has neither a Lean refutation nor a ledger note")
        yield dict(src.base("critic/" + entry["id"], "critic", entry["family"], shown, entry["modules"]),
                   formal_revision=src.pins["formal_revision"], source=src.span(entry["family"], entry["lines"]),
                   claim=entry["claim"], flaw=entry["flaw"],
                   expected="annotation" if evidence is None else "refuted",
                   witness=entry.get("witness"), witness_check=recompute(entry), check=evidence, repair=repair,
                   decision=decision(entry))


def context(task):
    """Return the source text before a published task, and everything after it."""
    ref = task["context"]
    text = show(task["formal_revision"], ref["path"])
    check(text is not None, f"{task['id']}: missing context {ref['path']}")
    # Batches from before byte offsets end every prefix at a line.
    prefix = (text.encode()[:ref["bytes"]].decode() if "bytes" in ref else
              "".join(line + "\n" for line in text.split("\n")[:ref["lines"]]))
    check(sha(prefix) == ref["sha256"], f"{task['id']}: context digest differs")
    return prefix, text[len(prefix):]


def holes(src):
    """Turn the first multi-line `have` of a published proof into an exercise."""
    for batch in src.batches:
        tasks = DATASETS / batch / "tasks.jsonl"
        for task in records(tasks) if tasks.is_file() else ():
            body = task["completion"]
            # Some completions run on into a following private lemma, which is not part of the exercise.
            own = re.split(r"\n(?=(?:private |public |@\[|/--|theorem |def ))", body, maxsplit=1)[0]
            match = re.search(r"^( *)(?:· )?have ([\w']+)[^\n]* := by\n", own, re.M)
            if match is None:
                continue
            indent = body.index("have", match.start()) - match.start()
            block = re.match(rf"(?: {{{indent + 1},}}\S[^\n]*(?:\n|$))+", body[match.end():])
            if block is None:
                continue
            start, stop = match.end() - len("by\n"), match.end() + len(block[0].rstrip("\n"))
            module = task["context"]["path"].removeprefix("lean/").removesuffix(".lean").replace("/", ".")
            shown = library_families(task["formal_revision"], (module,)) | shown_families(context(task)[0])
            row = dict(src.base(f"augmentation/subgoal/{batch}/{task['id']}", "augmentation", task["family"], shown),
                       formal_revision=task["formal_revision"], relation="subgoal",
                       evidence="a slice of the published proof",
                       task=dict(path=f"datasets/{batch}/tasks.jsonl", id=task["id"], sha256=sha(body)),
                       hole=dict(offset=start, length=stop - start, goal=body[match.start():start].strip(),
                                 replacement="sorry"),
                       expected="one sorry warning before the hole is filled")
            check(row["split"] == task["split"], f"{row['id']}: split differs from its task")
            yield row


def augmentations(src):
    for entry in AUGMENTATIONS:
        alternative = entry["relation"] == "alternative proof"
        parts = [src.quote(name, theorem=alternative) for name in entry["declarations"]]
        if alternative:
            first, second = (part["module"] for part in parts)
            for a, b in ((first, second), (second, first)):
                module = a.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
                check(b not in project_closure([module], src.library_text), f"{entry['id']}: {a} imports {b}")
        evidence = lean_check(src, entry)
        yield dict(src.base("augmentation/" + entry["id"], "augmentation", entry["family"], families_of(parts),
                            entry["modules"]),
                   formal_revision=src.pins["formal_revision"], relation=entry["relation"], note=entry["note"],
                   evidence="relation proved in Lean" if evidence else "editorial link between proved declarations",
                   imports=entry["modules"], declarations=parts, check=evidence)
    yield from holes(src)


def expected_run(entry):
    """Enumerate the outputs of a program's example run for partitions of 7, without using Lean.

    Orders 1 and -1 are ascending compositions in order and descending ones in reverse order. Order 3
    is descending compositions in order, 2 is a minimum, and 0 is the table of counts.
    """
    order = entry["run"]["order"]
    if order == 0:
        return [[sum(1 for _ in compositions(n, m, lambda x: x)) for m in range(1, n + 1)] for n in range(1, 8)]
    if order == 2:
        return [min(compositions(7, 2, lambda x: x))]
    rows = sorted(compositions(7, 1, lambda x: x))
    return rows if order == 1 else sorted((row[::-1] for row in rows), reverse=order == -1)


def check_coverage(src):
    """Every listing needs a derived program record or a reason for having none."""
    listed = {i for i, item in src.items.items() if item["kind"] == "Algorithm"}
    check(listed == PILOT_PROGRAMS.keys() | {e["family"] for e in PROGRAMS}, "a listing has no program entry")


def programs(src):
    check_coverage(src)
    for entry in PROGRAMS:
        space, family = entry["namespace"] + ".", entry["family"]
        parts = {role: [src.quote(space + name, theorem=role != "implementation") for name in entry[role]]
                 for role in ("implementation", "correctness", "cost")}
        cited = [part for role in parts.values() for part in role]
        yield dict(src.base("program/" + family, "verified_program", family, families_of(cited), entry["modules"]),
                   formal_revision=src.pins["formal_revision"], source=src.span(family), domain=entry["domain"],
                   reading=entry.get("reading"), imports=entry["modules"],
                   module_sources={path: src.pins["files"][path] for path in sorted({p["module"] for p in cited})},
                   **parts, example=dict(evaluate=entry["run"]["call"], expected=expected_run(entry)),
                   discrepancies=["critic/" + c["id"] for c in CRITICS if c["family"] == family],
                   review=review([part["declaration"] for part in cited], src.pins["formal_revision"]))


def ledger_attempt(batch, path, number, line, row, src):
    """Return the ledger's outcome for exactly the row that `BLIND_ATTEMPTS` names, or None."""
    attempt = src.batches.get(batch, {}).get("fresh_attempt")
    if not attempt or BLIND_ATTEMPTS.get(batch, ())[:2] != (str(path.relative_to(ROOT)), number):
        return None
    check(sha(line) == BLIND_ATTEMPTS[batch][2], f"{batch}: the recorded tool-free attempt changed")
    check(row["target"] == attempt["target"] and row["tools"] == [] and sha(row["prompt"]) == attempt["prompt_sha256"],
          f"{batch}: the ledger's fresh attempt is not this tool-free row")
    check(not row["provider_error"], f"{batch}: the ledger gives a provider error an outcome")
    check(row.get("accepted", attempt["accepted"]) == attempt["accepted"], f"{batch}: attempt and ledger disagree")
    return attempt


def pilot_prompts(src):
    """Map each pilot attempt to its family and the digests of the prompts recorded for it."""
    contexts = {r["id"]: r["first_attempt_context_sha256"] for r in json.loads(INVENTORY.read_text())["results"]}
    found = {}
    for path in sorted(DATASETS.glob("*/pilot.jsonl")):
        for record in records(path):
            found[record["id"]] = (record["family"], contexts[record["family"]])
            if "machine_task" in record:
                task = record["machine_task"]
                found[task["id"]] = (record["family"], sha(task["prompt_context"]))
    return found


def outcome(accepted, rejection=None):
    return dict(accepted=accepted, rejection=rejection, outcome="accepted" if accepted else "rejected")


def classify_evidence(path, lines, src, prompts):
    """Yield (key, line, fields) for the rows of an evidence file. A ledger or stream is one entry."""
    batch = path.parent.parent.name if path.parent.name == "evidence" else None
    rows = [json.loads(line) for line in lines]
    if all("exit_code" in row and "edit" in row for row in rows):
        cached = [r for r in rows if r["exit_code"] and "error: object file" in r["diagnostics"]]
        rejected = sum(bool(r["exit_code"]) for r in rows) - len(cached)
        yield path.stem, None, dict(mode="compiler ledger", submissions=len(rows), rejected=rejected,
                                    environment_failures=len(cached),
                                    outcome="rejections preserved" if rejected else "no rejection recorded")
    elif any(row.get("kind") == "request" for row in rows):
        calls = sum(row.get("kind") == "tool_call" for row in rows)
        failed = any(row.get("provider_error") is True for row in rows)
        yield path.stem, None, dict(mode="tool-using authoring", tool_calls=calls,
                                    outcome="stream ended by a provider error" if failed else "stream preserved")
    else:
        for number, (line, row) in enumerate(zip(lines, rows), 1):
            key = row.get("id") or row.get("record_id") or row.get("target") or f"{row.get('family')}/{number}"
            common, failed = dict(model=row.get("model")), row.get("provider_error") is True
            if path.name in ("fresh_attempts.jsonl", "machine_attempt.jsonl"):
                check(row["tools"] == [] and sha(row["prompt_context"]) == prompts[row["record_id"]][1],
                      f"{key}: not a tool-free attempt on the recorded prompt")
                result = dict(outcome="provider error") if failed else outcome(row["accepted"], row.get("rejection"))
                yield key, number, dict(common, mode="blind attempt", **result)
            elif attempt := ledger_attempt(batch, path, number, line, row, src):
                yield key, number, dict(common, mode="blind attempt", outcome_source=f"inventory/{batch}.json",
                                        **outcome(attempt["accepted"], attempt.get("rejection")))
            elif "response" in row:
                result = ("provider error" if failed else row.get("outcome")
                          or ("response recorded" if row["response"].strip() else "empty response"))
                yield key, number, dict(common, mode="adversarial model review", outcome=result)
            elif "proposal" in row:
                mode = "tool-free proposal" if row.get("tools") == [] else "proposal, tools not excluded"
                yield key, number, dict(common, mode=mode, outcome="provider error" if failed else "proposal recorded")
            else:
                result = "provider error" if failed else row.get("outcome", "recorded")
                yield key, number, dict(common, mode="authoring attempt", outcome=result)


def evidence(src):
    """Index how each attempt ended. Only a pinned tool-free row on a fixed target counts as blind."""
    prompts, blind = pilot_prompts(src), set()
    pilot = [DATASETS / "evaluation" / name for name in
             ("authoring_attempts.jsonl", "fresh_attempts.jsonl", "machine_attempt.jsonl")]
    for path in [*sorted(DATASETS.glob("*/evidence/*.jsonl")), *pilot]:
        batch = "pilot" if path in pilot else path.parent.parent.name
        text = path.read_text(encoding="utf-8")
        lines = text.removesuffix("\n").split("\n")
        rows = [json.loads(line) for line in lines]
        if path in pilot:
            families = [row.get("family") or prompts[row["record_id"]][0] for row in rows]
            split, = {split_of(family, src.splits, path.name) for family in families}
        else:
            split = evidence_split(path, rows, src.splits, src.batches)
        for key, number, fields in classify_evidence(path, lines, src, prompts):
            if fields["mode"] == "blind attempt":
                blind.add(batch)
            yield dict(id=f"evidence/{batch}/{path.stem}/{key}"
                       + (f"/{number}" if number and "record_id" in rows[number - 1] else ""),
                       kind="evidence", batch=batch, split=split,
                       exposure="blind" if fields["mode"] == "blind attempt" else PUBLIC,
                       evidence=dict(path=str(path.relative_to(ROOT)), line=number,
                                     sha256=sha(lines[number - 1] if number else text)),
                       author_review="none", **{k: v for k, v in fields.items() if v is not None})
    expected = {"pilot"} | {batch for batch, ledger in src.batches.items() if ledger.get("fresh_attempt")}
    check(blind == expected, f"ledgers and tool-free evidence disagree: {sorted(blind ^ expected)}")


BUILDERS = dict(statement=statements, critic=critics, augmentation=augmentations, program=programs,
                evidence=evidence)


def library_modules():
    return sorted({module for entry in [*CRITICS, *AUGMENTATIONS, *PROGRAMS] for module in entry["modules"]})


def build(pins):
    src = Sources(pins)
    data = {kind: list(builder(src)) for kind, builder in BUILDERS.items()}
    ids = [row["id"] for rows in data.values() for row in rows]
    check(len(ids) == len(set(ids)), f"duplicate record ids: {sorted(i for i in set(ids) if ids.count(i) > 1)}")
    return data


def quotations(data):
    """Map every declaration which a record quotes from the pinned library to its quotation."""
    curated = data["critic"] + [row for row in data["augmentation"] if row["relation"] != "subgoal"]
    parts = [row["check"] for row in curated if row["check"]] + [row["repair"] for row in data["critic"]]
    parts += [part for row in curated for part in row.get("declarations", [])]
    parts += [part for row in data["program"] for role in ("implementation", "correctness", "cost") for part in row[role]]
    return {part["declaration"]: part for part in parts if "declaration" in part}


def location_audit(modules, quotes):
    """Lean code which compares each quoted name with the compiler's record of its module, line and kind."""
    rows = ",\n    ".join(f"(`{name}, `{part['module'].removeprefix('lean/').removesuffix('.lean').replace('/', '.')}, "
                          f"{part['line']}, {str(part['kind'] in ('theorem', 'lemma')).lower()})"
                          for name, part in sorted(quotes.items()))
    return "import Lean\n" + "".join(f"import {m}\n" for m in modules) + f"""
open Lean in
run_cmd Elab.Command.liftCoreM do
  let quotes : Array (Name × Name × Nat × Bool) := #[
    {rows}]
  for (name, module, line, proved) in quotes do
    let env ← getEnv
    let info ← getConstInfo name
    let some index := env.getModuleIdxFor? name | throwError "{{name}} is not imported"
    let some ranges ← findDeclarationRanges? name | throwError "{{name}} has no recorded position"
    let found := (env.header.moduleNames[index.toNat]!, ranges.selectionRange.pos.line, info matches .thmInfo _)
    unless found == (module, line, proved) do
      throwError "{{name}} was compiled at {{found}}, not {{(module, line, proved)}}"
"""


def verify_library(data, modules):
    """Prove the stated checks, audit every cited declaration and run each listing once."""
    local = [row["check"] for row in data["critic"] + data["augmentation"] if row.get("check") and "proof" in row["check"]]
    quotes = quotations(data)
    located = elaborate(location_audit(modules, quotes), BULK_TIMEOUT)
    check(located.returncode == 0, located.stdout)
    code = "".join(f"import {m}\n" for m in modules) + "\n"
    code += "\n\n".join(f"{c['statement']} :=\n  {c['proof']}" for c in local)
    code += "\n\nopen Thesis\n"
    for index, row in enumerate(data["program"]):
        code += f"#eval IO.println (reprStr ({index}, ({row['example']['evaluate']} : Option (List (List Nat)))))\n"
    output = check_proof(code, *(re.match(r"theorem (\S+)", c["statement"])[1] for c in local), *sorted(quotes),
                         timeout=BULK_TIMEOUT)
    runs = {int(i): json.loads(v) for i, v in re.findall(r"\((\d+),\s*some (\[\[.*?\]\])\)", output, re.S)}
    for index, row in enumerate(data["program"]):
        check(runs.get(index) == row["example"]["expected"], f"{row['id']}: example run differs: {runs.get(index)}")
    return len(local), len(quotes)


def holes_in(code):
    return len(re.findall(r"\bsorry\b", strip_lean(code)))


def prompt_with_hole(row):
    """Rebuild an exercise from its task. The removed text is a slice of the committed proof.

    Putting it back gives the pinned source exactly, which the batch's own replay compiles."""
    task, = (t for t in records(ROOT / row["task"]["path"]) if t["id"] == row["task"]["id"])
    body, hole = task["completion"], row["hole"]
    check(sha(body) == row["task"]["sha256"], f"{row['id']}: the published proof changed")
    prefix, rest = context(task)
    front, start, stop = prefix + task["statement"] + " :=", hole["offset"], hole["offset"] + hole["length"]
    check(rest.startswith(task["statement"] + " :=" + body), f"{row['id']}: the task is not a slice of its module")
    check(body[start:].startswith("by\n"), f"{row['id']}: the hole does not cover a proof block")
    prompt = front + body[:start] + hole["replacement"] + body[stop:] + "\n"
    # Lean reports `sorry` once per declaration, so the number of holes is counted here.
    check((holes_in(front + body), holes_in(prompt)) == (0, 1), f"{row['id']}: expected exactly one hole")
    return prompt


def verify_holes(rows):
    for row in rows:
        result = elaborate(prompt_with_hole(row), BULK_TIMEOUT)
        problems = re.findall(r"(?:error|warning): (.*)", result.stdout)
        check(len(problems) == 1 and "declaration uses `sorry`" in problems[0],
              f"{row['id']}: expected one warning for the hole, found {result.stdout}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true", help="regenerate the records after verifying them in Lean")
    args = parser.parse_args()
    if args.export:
        revision = committed_inputs()
        pins = pin(library_modules()) | dict(inputs_revision=revision)
    else:
        check(MANIFEST.is_file(), f"missing {MANIFEST.relative_to(ROOT)}; export the records first")
        pins = json.loads(MANIFEST.read_text())
        check_pins(pins, library_modules())
    data, problems = build(pins), []
    if not args.export:
        # A missing or stale file must not hide the result of checking the others.
        problems = output_problems(MANIFEST, pins, OUTPUTS.values())
        problems += [f"{path.parent.name}/{path.name} differs from its sources; export the records again"
                     for kind, path in OUTPUTS.items() if path.is_file() and records(path) != data[kind]]
        for problem in problems:
            print(f"FAILED {problem}", flush=True)
    exercises = [row for row in data["augmentation"] if row["relation"] == "subgoal"]
    with library(pins):
        local, names = verify_library(data, pins["modules"])
        verify_holes(exercises)
    check(not problems, f"the Lean checks passed, but {len(problems)} file checks failed: {problems}")
    if args.export:
        check(committed_inputs() == revision, "the inputs changed during the export")
        publish(MANIFEST, pins, {path: "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in data[kind])
                                 for kind, path in OUTPUTS.items()})
    print(", ".join(f"{len(rows)} {kind}" for kind, rows in data.items()) + " records match their sources.")
    print(f"{local} stated checks proved, {names} cited declarations located and audited, "
          f"{len(data['program'])} listings run and {len(exercises)} exercises elaborated with one hole each.")
    for family, reason in PILOT_PROGRAMS.items():
        print(f"No derived program record for {family}: {reason}.")


if __name__ == "__main__":
    main()
