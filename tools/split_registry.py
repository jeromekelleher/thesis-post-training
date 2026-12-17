"""Assign one split to every source family, record and evidence file, and fail on anything unknown.

`pilot` and `counting-development` are published for prompting and training. Evidence may also be
`provenance-only`, which keeps it out of both. No held-out split exists: every proof in this
repository is public. A later one has to be listed in HELD_OUT, and `check_exposure` then rejects
each record that shows one of its families.
"""
import json
from functools import cache

from batch_manifests import batch_manifests
from blueprint_lean import parse_module
from derived_library import project_closure, read_text, show
from pilot_snapshot import INVENTORY, ROOT, check, sha
from split_checks import PUBLIC_SPLITS

CHAPTERS = ROOT / "inventory/chapters.json"
DATASETS = ROOT / "datasets"
EVIDENCE_ONLY = "provenance-only"
HELD_OUT = frozenset()

# Families which a derived record uses although no ledger target or published record has them.
REGISTERED = {family: "counting-development" for family in ("alg-rec-gen", "def-interpart-restriction", "def-nirc")}

# Evidence published before its rows carried a split. Each file keeps its batch's split only while
# its bytes are unchanged, so new evidence has to state a split of its own.
UNLABELLED = {
    "counting/evidence/authoring.jsonl": "14b842b50647edbc5a33b664b3a95801128fd96a1c3de8eefc83acc77da7c8db",
    "counting/evidence/compiler.jsonl": "caa9053151038d1a218ab5fe7f4995e9ac60e94f2cab62f971efe6a93a6e07d3",
    "feasibility/evidence/compiler.jsonl": "61931ec53445efb64c15bad7d9019d3fc15f36a15f8301bc21c3583e3138558c",
    "identity-table/evidence/compiler.jsonl": "8418812f811d741b0b3eea54c8621525de445213c83ea8045a8327eee7f2f350",
    "lexmin/evidence/authoring.jsonl": "27ab282ebc4ae7dfe06ab2a3a8dc6c3f474d5ce34393ecbec8f5f8a144e74bd1",
    "lexmin/evidence/compiler.jsonl": "d37c9730ed34e9b4c6a73851ef3cae1bfd961a52a95023c14aaa3580c823529d",
    "lexsucc/evidence/compiler.jsonl": "7ae903c9833a51ae8dfc56308629f9987665369bc3483b21eecf88c8ed540af8",
    "recgen-cost/evidence/authoring.jsonl": "cb827eb5e8fba863a78f324ad698b1c2785680cfab9f1ca092c17bd82169687e",
    "recgen-cost/evidence/compiler.jsonl": "aa8425bf0eb99af308c99223f76b35ee814ec4a7c89b3677eb08f1983b727ee8",
    "rulegen-buffer/evidence/compiler.jsonl": "0d44ed9dfba1e0d64270ff81aae813aa275810134474bfd062db729392255be6",
    "rulegen-cost/evidence/compiler.jsonl": "08002f4d719e65c4dd4e3e9403b10d8993069846fdd127991fdbaba08e345c0c",
    "rulegen/evidence/compiler.jsonl": "e18c8df08470608411ff55f86b184cb2a230708e24a70437f34e357c909839a4",
    "tabulate-cost/evidence/compiler.jsonl": "1364bbfc788d717cf05a880dd0f27abab5636e46de8493c8f2d8af32ac202e8d",
    "tabulate/evidence/authoring.jsonl": "2eb4de223b0ca578804e6e7232496fcf0b567a23a66360a981f7de206476627a",
    "tabulate/evidence/compiler.jsonl": "f42bd3ccec49374f7763c2f322b802608df3a871bf1b240721b9027f16c9e821",
    "terminal/evidence/compiler.jsonl": "57986a7878082fdd0cc866cbc74da48edba936b2b770ac6e8700623ba1354d35",
}


def known_split(split, where, evidence=False):
    allowed = PUBLIC_SPLITS | HELD_OUT | ({EVIDENCE_ONLY} if evidence else set())
    check(split in allowed, f"{where}: unknown split {split!r}")
    return split


def claims(ignore=()):
    """Yield (family, split, where) for each ledger target, record and registered family."""
    for family, split in REGISTERED.items():
        yield family, split, "split_registry.py"
    for row in json.loads(INVENTORY.read_text())["results"]:
        yield row["id"], row["split"], INVENTORY.name
    for batch, manifest in batch_manifests().items():
        for family in manifest["targets"]:
            yield family, manifest["split"], f"{batch}.json"
    for path in sorted(DATASETS.glob("*/*.jsonl")):
        if path.parent not in ignore and path not in ignore:
            for line in path.read_text(encoding="utf-8").split("\n"):
                row = json.loads(line) if line.strip() else {}
                if "family" in row and "split" in row:
                    yield row["family"], row["split"], str(path.relative_to(ROOT))


def family_splits(ignore=()):
    """Return one split per family, or report every family with more than one."""
    ignore = ignore if isinstance(ignore, (tuple, list, set)) else (ignore,)
    seen = {}
    for family, split, where in claims(ignore):
        seen.setdefault(family, {}).setdefault(known_split(split, where), where)
    crossed = {family: places for family, places in seen.items() if len(places) > 1}
    check(not crossed, f"source families assigned to more than one split: {crossed}")
    return {family: next(iter(places)) for family, places in seen.items()}


def split_of(family, splits, where):
    check(family in splits, f"{where}: source family {family} has no registered split")
    return splits[family]


def check_exposure(split, families, splits, where):
    """List the families of other splits that a record shows. Crossing a held-out split is an error."""
    crossed = sorted({(family, split_of(family, splits, where)) for family in families})
    crossed = [(family, other) for family, other in crossed if other != split]
    hidden = [entry for entry in crossed if {split, entry[1]} & HELD_OUT]
    check(not hidden, f"{where}: split {split} exposes {hidden}")
    return [dict(family=family, split=other) for family, other in crossed]


def qualify(name, target, text):
    """Older ledgers list short names, which belong to the only namespace of the target's module."""
    if name.startswith("Thesis."):
        return name
    if "namespace" in target and name in target["declarations"]:
        return f"{target['namespace']}.{name}"
    spaces = {found.rsplit(".", 1)[0] for found, _ in parse_module("", text, False)
              if found.rsplit(".", 1)[-1] == name}
    check(len(spaces) == 1, f"{name} is declared in {sorted(spaces) or 'no namespace'}")
    return f"{spaces.pop()}.{name}"


def ledger_targets(ledger):
    """Map every qualified task of a ledger to (family, module path, name as written there)."""
    found = {}
    for family, target in ledger["targets"].items():
        for name, file in [*((name, target["file"]) for name in target["declarations"]),
                           *target.get("supporting_tasks", {}).items()]:
            path = "lean/" + file
            full = qualify(name, target, show(ledger["formal_revision"], path))
            check(full not in found, f"{full} is assigned to two source families")
            found[full] = (family, path, name)
    return found


@cache
def published():
    """Map each Lean declaration which some ledger assigns to a source family to those families."""
    families = {}
    for ledger in batch_manifests().values():
        for name, (family, _, _) in ledger_targets(ledger).items():
            families.setdefault(name, set()).add(family)
    for row in json.loads(INVENTORY.read_text())["results"]:
        for name in row["declarations"]:
            families.setdefault(name, set()).add(row["id"])
    return families


def shown_families(*texts):
    """Return the families whose declarations occur in some Lean sources."""
    return {family for text in texts for name, _ in parse_module("", text, False)
            for family in published().get(name, ())}


@cache
def library_families(revision, modules):
    """Return the families which a tuple of modules shows through its import closure at a revision."""
    return frozenset(shown_families(*project_closure(modules, lambda path: show(revision, path)).values()))


def evidence_split(path, rows, splits, manifests):
    """Return the single split of an evidence file. `rows` are its parsed lines."""
    name = str(path.relative_to(DATASETS))
    stated = {row["split"] for row in rows if "split" in row}
    batch = path.parent.parent.name
    if not stated:
        check(name in UNLABELLED, f"{name}: no row states a split")
        check(sha(read_text(path)) == UNLABELLED[name], f"{name}: changed since its split was recorded")
        return manifests[batch]["split"] if batch in manifests else EVIDENCE_ONLY
    check(len(stated) == 1, f"{name}: rows from different splits {sorted(stated)}")
    # The opening request states the split of an authoring stream. Any other file states it per row.
    stream = rows[0].get("kind") == "request" and "split" in rows[0]
    check(stream or all("split" in row for row in rows), f"{name}: some rows have no split")
    check(sum(row.get("kind") == "request" for row in rows) == int(stream), f"{name}: expected one opening request")
    split = known_split(stated.pop(), name, evidence=True)
    covered = ({manifests[batch]["split"]} if batch in manifests else
               {row["split"] for file in path.parent.parent.glob("*.jsonl") for row in
                map(json.loads, filter(str.strip, file.read_text(encoding="utf-8").split("\n")))})
    check(split == EVIDENCE_ONLY or split in covered, f"{name}: split {split} is not a split of its batch")
    for row in rows:
        family = row.get("source_family", batch)
        check(family == batch or splits.get(family) == split or split == EVIDENCE_ONLY,
              f"{name}: split {split} differs from source family {family}")
    return split
