"""Bind each recorded author approval to the text that the author approved.

    uv run tools/pin_approvals.py           compare blueprint/approvals.json with git history
    uv run tools/pin_approvals.py --add     pin every approval in the ledgers that has no pin yet
    uv run tools/pin_approvals.py --compiled [--seed BUILD]
                                            compile the approved revisions and record what the
                                            pinned statements elaborate to

A pin describes the revision at which the approval was recorded, or the reviewed revision that the
ledger names. It never describes the working tree, so a later edit cannot inherit an approval.
Adding a pin does not create an approval. The ledger has to list one in a commit first. An
existing pin is never replaced. After a new review of a changed text, name the revision that the
author read under `reviewed_revisions` in the ledger, and delete the old entry by hand.

`--compiled` builds only the Thesis modules behind the pins, against the installed packages. A
trusted `.lake/build` directory as BUILD saves compiling unchanged modules. If a pin already holds
compiled evidence, the run has to reproduce it. When the compiler is shared, run
`lake env python3 ../tools/pin_approvals.py --compiled` from lean/.
"""
import argparse
import functools
import io
import json
import os
import re
import subprocess
import tarfile
from pathlib import Path

from audit_blueprint import DUMPER, RECORD, SETTINGS, audit_problems, dump, meanings
from blueprint_lean import Problem, lean_library, require, sha

ROOT = Path(__file__).resolve().parents[1]
PINS = "blueprint/approvals.json"
PILOT = "results"
COMMENT = ("Written by tools/pin_approvals.py from git history. Each entry records what one approval covered: the "
           "digest of the reading, the coverage text, and digests of the Lean statements that the ledger listed, with the Thesis definitions "
           "they use. `compiled` holds digests of what those statements elaborated to at the same revision, including every "
           "Thesis constant behind them. Lean and Mathlib constants are covered by name and by the package lock. The blueprint "
           "withdraws an approval whose text or meaning has changed, and limits one with no `compiled` entry.")


def git(*args):
    result = subprocess.run(["git", *args], cwd=ROOT, capture_output=True)
    return result.stdout.decode() if result.returncode == 0 else None


@functools.cache
def texts_at(revision):
    """The files below lean/ at a commit, read in one git call."""
    archive = subprocess.run(["git", "archive", revision, "lean"], cwd=ROOT, capture_output=True)
    require(archive.returncode == 0, f"cannot read the Lean library at {revision}")
    with tarfile.open(fileobj=io.BytesIO(archive.stdout)) as files:
        return {m.name: files.extractfile(m).read().decode() for m in files if m.isfile()}


@functools.cache
def declarations_at(revision):
    return lean_library(texts_at(revision).get)[0]


def ledger_entry(ledger, batch, key):
    """Return (reading, coverage, decision text) if this version of the ledger records an approval."""
    if batch == PILOT:
        row = next((r for r in ledger["results"] if r["id"] == key), None)
        if row and re.fullmatch(r"Author approved the mathematical target on \d{4}-\d\d-\d\d\.", row["review"]):
            return row["statement"], row.get("coverage"), row["review"]
    elif key in ledger.get("author_review", {}).get("approved_targets", []) and key in ledger["targets"]:
        target = ledger["targets"][key]
        return target["reading"], target.get("coverage"), None
    return None


def statements(ledger, key):
    """The Lean names that the ledger listed for a target, as written there."""
    target = ledger["targets"][key]
    names = [(n, "lean/" + target["file"]) for n in target["declarations"]]
    extra = ledger.get("additional_current_theorems", []) if len(ledger["targets"]) == 1 else []
    return names + [(n, None) for n in target.get("current_evidence", []) + extra]


def closure(uses, names):
    """The definitions and theorems that fix the meaning of some statements."""
    seen, queue = set(), list(names)
    while queue:
        for used in uses.get(queue.pop(), {}).get("uses", []):
            if used not in seen:
                seen.add(used)
                queue.append(used)
    return seen


def target_revision(ledger, key):
    """The revision that the author read for one target, or None for the commit of the approval."""
    review = ledger.get("author_review", {})
    return review.get("reviewed_revisions", {}).get(key, review.get("reviewed_revision"))


def pin(batch, key, reviewed=None, uses=None, known=()):
    """Describe the first approval whose ledger names `reviewed` as its reviewed revision.

    `uses` is the current graph of the Lean audit, which selects the definitions to pin. Without
    it, `known` names the definitions.
    """
    path, named = f"inventory/{batch}.json", []
    for commit in (git("log", "--reverse", "--format=%H", "--", path) or "").split():
        ledger = json.loads(git("show", f"{commit}:{path}"))
        entry = ledger_entry(ledger, batch, key)
        if entry is None:
            continue
        named.append(target_revision(ledger, key))
        # A batch-wide revision speaks for the targets approved with it. If it moves later, the
        # ledger does not say which of them the author read again.
        own = key in ledger.get("author_review", {}).get("reviewed_revisions", {})
        if named[-1] == reviewed and (own or reviewed == named[0]):
            break
    else:
        require(reviewed not in named, f"{path} changed its batch-wide reviewed revision after it approved {key}. "
                f"Name the revision that the author read for {key} under reviewed_revisions")
        raise Problem(f"no commit of {path} records an approval of {key} with the reviewed revision {reviewed}")
    reading, coverage, decision = entry
    record = dict(batch=batch, target=key, outcome="approved", recorded_in=commit, reviewed_revision=reviewed,
                  reading_sha256=sha(reading), coverage=coverage)
    if batch == PILOT:
        # The pilot ledger limits its approvals to the informal targets.
        record.update(covers="reading", decision_sha256=sha(decision), scope=ledger["author_review"]["scope"])
        return record
    revision = reviewed or commit
    viewed = json.loads(git("show", f"{revision}:{path}") or "{}")
    target = viewed.get("targets", {}).get(key)
    require(target, f"{path} has no target {key} at the reviewed revision {revision[:7]}")
    require(target["reading"] == reading and target.get("coverage") == coverage,
            f"the reading or coverage of {key} differs from the approved revision")
    require(statements(viewed, key) == statements(ledger, key),
            f"{path} approves {key} with other statements than it listed at the reviewed revision {revision[:7]}")
    declarations, names = declarations_at(revision), []
    for name, file in statements(viewed, key):
        found = [n for n, d in declarations.items() if n == name or file == d["file"] and n.endswith("." + name)]
        require(len(found) == 1, f"{path} lists {name}, which matches {found} at {revision[:7]}")
        names += found
    if uses is not None:
        # The graph of the present library applies to the old one while the texts agree. Once a
        # statement or definition differs, the approval lapses whatever else is pinned.
        known = closure(uses, names) - set(names)
        present = declarations_at("HEAD")
        same = all(present.get(n, {}).get("digest") == declarations[n]["digest"] for n in {*names, *known} & declarations.keys())
        absent = sorted(known - declarations.keys())
        require(not (same and absent), f"{key} uses {absent}, absent at {revision[:7]}, through unchanged text")
        known = [n for n in known if n in declarations and declarations[n]["kind"] not in ("theorem", "lemma")]
    missing = sorted(set(known) - declarations.keys())
    require(not missing, f"{missing} did not exist at {revision[:7]}")
    record.update(covers="reading at a Lean revision", lean_revision=revision,
                  statements={n: declarations[n]["digest"] for n in names},
                  definitions={n: declarations[n]["digest"] for n in sorted(known)})
    return record


def source_files(record):
    """Digests of the modules behind the pinned statements, and of the Lean settings, at the pinned revision."""
    revision = record["lean_revision"]
    texts, declarations = texts_at(revision), declarations_at(revision)
    roots = sorted({module_name(declarations[n]["file"]) for n in record["statements"]})
    _, _, files = lean_library(texts.get, roots=roots)
    return {**files, **{p: sha(texts[p]) for p in SETTINGS}}


def module_name(path):
    return path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")


def compiled_inputs(files):
    """What has to agree before two compiled digests can be compared. See compare_compiled in build_blueprint.py."""
    return {DUMPER: sha((ROOT / DUMPER).read_bytes()), **{p: files[p] for p in SETTINGS}}


def compile_pins(pins, seed):
    """Add what the statements elaborate to at the approved revisions. Yields the pins after each build."""
    from pilot_snapshot import build_package
    groups = []  # (files, indices) for pins whose modules fit in one build
    for i, record in enumerate(pins):
        if "lean_revision" not in record:
            continue
        files = source_files(record)
        group = next((g for g in groups if all(g[0].get(p, d) == d for p, d in files.items())), None)
        if group is None:
            groups.append(group := ({}, []))
        group[0].update(files)
        group[1].append((i, files))
    pins = list(pins)
    for files, members in groups:
        texts = {p: texts_at(pins[i]["lean_revision"])[p] for i, own in members for p in own}
        modules = sorted(module_name(p) for p in files if p.endswith(".lean"))
        print(f"compiling {len(modules)} modules for {len(members)} approvals", flush=True)
        with build_package({Path(p).relative_to("lean"): text for p, text in texts.items()}, modules, seed=seed) as (work, path):
            rows = dump(["lean", "--run", str(ROOT / DUMPER), *modules], cwd=work, env=dict(os.environ, LEAN_PATH=path))
        for i, own in members:
            evidence = dict(sources_sha256=sha(json.dumps(own, sort_keys=True)), inputs=compiled_inputs(own),
                            meanings=meanings(rows, pins[i]["statements"]))
            old = pins[i].get("compiled")
            require(old is None or old["inputs"] != evidence["inputs"] or old == evidence,
                    f"{pins[i]['batch']} {pins[i]['target']} compiles to other statements than its pin records")
            pins[i] = {**pins[i], "compiled": evidence}
        yield list(pins)


def check_pin(record, audit=None):
    """Compare one pin with git history.

    The definitions behind a statement come from the graph of the Lean audit. That graph applies to
    the approved revision as long as no text in it has changed, and the pin then has to list exactly
    these definitions. Otherwise the approval has lapsed, and the pin has to show that too.
    """
    where = f"{PINS} differs from git history for {record['batch']} {record['target']}"
    key = record["batch"], record["target"], record["reviewed_revision"]
    stored = {k: v for k, v in record.items() if k != "compiled"}
    require(stored == pin(*key, known=record.get("definitions", {})), where)
    if "statements" not in record:
        require("compiled" not in record, f"{where}: it covers no Lean text")
        return
    if compiled := record.get("compiled"):
        files = source_files(record)
        require(compiled["sources_sha256"] == sha(json.dumps(files, sort_keys=True))
                and compiled["meanings"].keys() == record["statements"].keys()
                and all(compiled["inputs"].get(p) == files[p] for p in SETTINGS),
                f"{where}: its compiled evidence describes other sources")
    if audit is not None:
        fresh, present = pin(*key, uses=audit["declarations"]), declarations_in_tree()

        def changed(p):
            return {n for n, d in {**p["statements"], **p["definitions"]}.items() if present.get(n, {}).get("digest") != d}
        require(changed(record) if changed(fresh) else fresh == stored,
                f"{where}: its definitions are not those behind the statements")


def declarations_in_tree():
    return lean_library(lambda p: (ROOT / p).read_text() if (ROOT / p).is_file() else None)[0]


def check_pins(pins, audit=None):
    """Compare every pin with git history and with the approvals in the ledgers."""
    for record in pins:
        check_pin(record, audit)
    pinned, listed = {(r["batch"], r["target"]): r["reviewed_revision"] for r in pins}, approvals()
    moved = [a for a in listed if pinned.get(a[:2], a[2]) != a[2]]
    require(not moved, "the ledger names another reviewed revision than the pin of "
            + ", ".join(" ".join(a[:2]) for a in moved) + ". Delete the old pin only if the author read the new revision")
    return [a for a in listed if a[:2] not in pinned]


def approvals():
    """Every (batch, target, reviewed revision) that a ledger in the working tree lists as approved."""
    found = []
    for path in sorted((ROOT / "inventory").glob("*.json")):
        ledger = json.loads(path.read_text())
        if path.stem == PILOT:
            found += [(PILOT, r["id"], None) for r in ledger["results"] if ledger_entry(ledger, PILOT, r["id"])]
        elif path.stem != "chapters" and "targets" in ledger:
            review = ledger.get("author_review", {})
            found += [(path.stem, key, target_revision(ledger, key)) for key in review.get("approved_targets", [])]
    return found


def write(path, pins):
    path.write_text(json.dumps(dict(comment=COMMENT, approvals=pins), indent=2, ensure_ascii=False) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--add", action="store_true")
    mode.add_argument("--compiled", action="store_true")
    parser.add_argument("--seed", type=Path, metavar="BUILD", default=ROOT / "lean/.lake/build")
    args = parser.parse_args()
    path = ROOT / PINS
    pins = json.loads(path.read_text())["approvals"] if path.is_file() else []
    try:
        audit = json.loads((ROOT / RECORD).read_text()) if (ROOT / RECORD).is_file() else None
        problems = audit_problems(audit, ROOT)
        new = check_pins(pins, None if problems else audit)
        old = list(pins)
        if args.add and new:
            require(not problems, "run tools/audit_blueprint.py first: " + "; ".join(problems[:1]))
            require(audit["library_revision"], "commit the audited Lean sources first")
            pins = sorted(pins + [pin(*a, uses=audit["declarations"]) for a in new], key=lambda r: (r["batch"], r["target"]))
        elif args.compiled:
            for pins in compile_pins(pins, args.seed):
                write(path, pins)
        elif new:
            raise Problem(f"no pin for {', '.join(' '.join(a[:2]) for a in new)}. Run with --add after committing the ledger")
        if pins != old:
            write(path, pins)
            print(f"wrote {PINS}")
    except Problem as problem:
        raise SystemExit(f"error: {problem}")
    lean = [r for r in pins if "statements" in r]
    print(f"ok: {len(pins)} pinned approvals agree with git history")
    print(f"{sum('compiled' in r for r in lean)} of {len(lean)} approvals of Lean statements hold compiled evidence"
          + (". It was recomputed" if args.compiled else ". This run compared its sources and not its digests"))
    if problems:
        print("not checked: the definitions behind the statements, since the Lean audit is out of date")


if __name__ == "__main__":
    main()
