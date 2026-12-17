"""Check a recorded source migration against the compiled declarations before and after it.

A migration file pins exact file digests. Batch manifests keep their historical digests, and
`current_matches` lets a current file differ from one only when the pair is recorded here.
`verify` compiles the recorded earlier tree with and without the migration and compares every
declaration. Only the listed proofs may differ, and each of them must differ.
"""
import argparse
import json
import os
import re
import subprocess
from collections import Counter
from pathlib import Path

from package_extension import FILES as PACKAGE_FILES, exact_extension
from pilot_snapshot import ROOT, build_package, check, sha

MIGRATION = ROOT / "inventory/migrations/enumeration-steps.json"
CONFIGURATION = ("lean/lake-manifest.json", "lean/lakefile.toml", "lean/lean-toolchain")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:public )?import (Thesis(?:\.\w+)*)$", re.M)


def load():
    return json.loads(MIGRATION.read_text())


def current(path):
    return (ROOT / path).read_text()


def at_revision(revision):
    """Return a reader for the sources at a revision."""
    def historical(path):
        result = subprocess.run(["git", "show", f"{revision}:{path}"], cwd=ROOT, text=True, capture_output=True)
        if result.returncode:
            raise FileNotFoundError(result.stderr.strip())
        return result.stdout
    return historical


def digest_of(read, path):
    """Return the digest of a source, or None if it is absent."""
    try:
        return sha(read(path))
    except FileNotFoundError:
        return None


def current_matches(path, digest, migration=None, recorded=None):
    """Identify an unchanged file, the recorded source migration, or the verified package extension."""
    actual = sha(current(path))
    if actual == digest:
        return "same"
    if path in PACKAGE_FILES and recorded and recorded.get(path) == digest:
        if exact_extension(recorded, {p: digest_of(current, p) for p in CONFIGURATION}):
            return "extended"
    pair = (migration or load())["files"].get(path)
    if pair and pair["before"] is not None and (digest, actual) == (pair["before"], pair["after"]):
        return "migrated"
    return None


def module_path(module):
    return "lean/" + module.replace(".", "/") + ".lean"


def module_name(path):
    return path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")


def closure(modules, read):
    """Read the named modules and their transitive project imports."""
    sources, pending = {}, list(modules)
    while pending:
        path = module_path(pending.pop())
        if path not in sources:
            sources[path] = read(path)
            pending += IMPORT.findall(sources[path])
    return sources


def audited_imports(path, recorded):
    """Return the imports of a current module and their sources. Every digest must be in the batch
    manifest, directly or through the migration, or belong to a file the migration adds."""
    migration = load()
    targets = IMPORT.findall(current(path))
    sources = {**closure(targets, current), **{name: current(name) for name in CONFIGURATION}}
    check(path not in sources, "target imported by its own context")
    for name, text in sources.items():
        if name in recorded:
            check(current_matches(name, recorded[name], migration, recorded), f"current source mismatch: {name}")
        else:
            pair = migration["files"].get(name, {"before": "absent", "after": None})
            check(pair["before"] is None and pair["after"] == sha(text), f"unrecorded import: {name}")
    return {Path(name).relative_to("lean"): text for name, text in sources.items()}, targets


def check_record(migration, historical):
    """Check both digests of every migrated file. An added file must be absent before the move."""
    for path, pair in migration["files"].items():
        check(digest_of(current, path) == pair["after"], f"migrated source changed: {path}")
        check(digest_of(historical, path) == pair["before"], f"historical source mismatch: {path}")


def check_baseline(recorded, migration, historical):
    """Check that a batch describes the tree on one side of the migration or the other."""
    for path, digest in recorded.items():
        known = [digest_of(historical, path), migration["files"].get(path, {}).get("after")]
        check(digest in known, f"batch digest is not from the migration baseline: {path}")


def unrecorded_changes(paths, migration, historical):
    """List the sources outside the migration that differ from the earlier tree."""
    return sorted(path for path in paths if path not in migration["files"]
                  and digest_of(current, path) != digest_of(historical, path))


def parse(output, modules):
    """Read a dump, which must cover exactly the named modules and every declaration in them."""
    lines = [json.loads(line) for line in output.split("\n") if line]
    check(lines and lines[0].keys() == {"modules"}, "the dump has no module list")
    loaded, rows = lines[0]["modules"], lines[1:]
    check(loaded.keys() == set(modules), f"loaded modules differ: {sorted(loaded.keys() ^ set(modules))}")
    check(Counter(row["module"] for row in rows) == Counter(loaded), "the dump is incomplete")
    # Separate modules can emit the same equation lemma on demand. Compare each
    # serialized declaration with its counterpart, including its own proof body.
    counts = Counter(row["name"] for row in rows)
    table = {}
    for row in rows:
        name = row["name"]
        key = name if counts[name] == 1 else f"[{row['module']}]:{name}"
        check(key not in table, f"repeated declaration in {row['module']}: {name}")
        table[key] = row
    return table


def dump(work, path, modules, audited=()):
    result = subprocess.run(
        ["lean", "--run", str(ROOT / "tools/dump_declarations.lean"), *modules, "--axioms", *audited],
        cwd=work, env=dict(os.environ, LEAN_PATH=path), text=True, capture_output=True)
    check(result.returncode == 0, result.stderr + result.stdout[-2000:])
    return parse(result.stdout, modules)


def generated(row, parents):
    """Recognize the theorems Lean derives from a proof, such as `parent._unary` and the private
    `parent._proof_1`. Their names start with an underscore after the parent's name."""
    name = row["name"].removeprefix(f"_private.{row['module']}.0.")
    return row["kind"] == "theorem" and any(name.startswith(parent + "._") for parent in parents)


def compare(before, after, migration, modules):
    """Compare the declaration tables of the named modules. Return the names whose proofs changed,
    which must be exactly the recorded ones."""
    added = {module_name(p) for p, pair in migration["files"].items() if pair["before"] is None}
    renamed, reproved = migration["renamed"], migration["reproved"]
    expected = {name for name, module in reproved.items() if module in modules}
    moved = {old: new for old, new in renamed.items() if old in expected}
    for name in expected:
        for rows in (before, after):
            check(name in rows and rows[name]["module"] == reproved[name], f"recorded declaration missing: {name}")
    for new in moved.values():
        check(new in after and after[new]["module"] in added, f"moved declaration missing: {new}")

    removed = {name for name in before.keys() - after.keys() if not generated(before[name], expected)}
    check(not removed, f"declarations removed: {sorted(removed)}")
    for name in after.keys() - before.keys():
        row = after[name]
        if row["module"] in added:
            check(name in moved.values() or generated(row, moved.values()),
                  f"unexpected declaration in the new module: {name}")
        else:
            check(generated(row, expected), f"unexpected declaration: {name}")

    changed = set()
    for name in before.keys() & after.keys():
        old, new = before[name], after[name]
        if generated(old, expected) and generated(new, expected):
            continue
        for field in ("module", "kind", "levels", "type"):
            check(old[field] == new[field], f"{name}: {field} changed")
        if old["value"] != new["value"]:
            check(old["kind"] == "theorem", f"{name}: definition changed")
            changed.add(name)
    check(changed == expected, f"changed proofs differ from the record: {sorted(changed ^ expected)}")
    for old, new in moved.items():
        for field in ("kind", "levels", "type"):
            check(before[old][field] == after[new][field], f"{new}: {field} differs from {old}")
    for name in expected | set(moved.values()):
        check(set(after[name]["axioms"]) <= ALLOWED_AXIOMS, f"disallowed axiom in {name}")
    return changed


def verify_extension(recorded, seed=None):
    """Compile the same reviewed sources under the original and extended package locks."""
    historical = at_revision(load()["before_revision"])
    old = {p: historical(p) for p in CONFIGURATION}
    new = {p: current(p) for p in CONFIGURATION}
    check(all(recorded.get(p) == sha(text) for p, text in old.items()), "package baseline mismatch")
    check(exact_extension(recorded, {p: sha(t) for p, t in new.items()}), "unrecognized package extension")
    roots = [module_name(p) for p in recorded if p.endswith(".lean")]
    sources = closure(roots, current)
    for path, text in sources.items():
        if path in recorded:
            check(sha(text) == recorded[path], f"current source mismatch: {path}")
        else:
            pair = load()["files"].get(path, {})
            check(pair.get("before") is None and pair.get("after") == sha(text), f"unrecorded import: {path}")
    modules = sorted(module_name(path) for path in sources)

    def package(config, seed):
        files = {Path(p).relative_to("lean"): text for p, text in {**sources, **config}.items()}
        return build_package(files, modules, seed=seed)

    with package(old, seed) as (work, path):
        before = dump(work, path, modules)
        with package(new, work / ".lake/build") as (second, path):
            after = dump(second, path, modules)
    compare(before, after, {"files": {}, "renamed": {}, "reproved": {}}, modules)
    print(f"Both package locks preserve all {len(before)} declarations in {len(modules)} modules.", flush=True)


def verify(recorded=None, seed=None):
    """Compare the earlier library with and without the migration.

    Without arguments this covers the whole library and compiles it from source. Later changes
    outside the migration are listed, because the comparison says nothing about them. Given a
    batch's digests it covers that batch, rejects such changes, and can start from a seed build."""
    migration = load()
    revision = migration["before_revision"]
    historical = at_revision(revision)
    check_record(migration, historical)
    if recorded is not None:
        check_baseline(recorded, migration, historical)

    def migrated(path):
        return current(path) if path in migration["files"] else historical(path)

    roots = ["Thesis"] if recorded is None else [
        module_name(path) for path in recorded
        if path.endswith(".lean") and digest_of(historical, path) is not None]
    old = closure(roots, historical)
    modules = sorted(module_name(path) for path in old)
    new = closure(modules, migrated)
    all_modules = sorted(module_name(path) for path in new)
    changes = unrecorded_changes({*new, *closure(roots, current), *CONFIGURATION}, migration, historical)
    old_config = {p: historical(p) for p in CONFIGURATION}
    new_config = old_config
    if recorded and exact_extension(recorded, {p: digest_of(current, p) for p in CONFIGURATION}):
        new_config = {p: current(p) for p in CONFIGURATION}
        changes = [p for p in changes if p not in PACKAGE_FILES]
    if recorded is None:
        check(set(migration["reproved"].values()) <= set(modules), "the library omits a recorded module")
    else:
        check(not changes, f"unrecorded source changes: {changes}")

    audited = [*migration["renamed"].values(), *migration["reproved"]]

    def package(config, sources, targets, seed):
        sources = {Path(name).relative_to("lean"): text for name, text in {**config, **sources}.items()}
        return build_package(sources, targets, seed=seed)

    with package(old_config, old, modules, seed) as (work, path):
        before = dump(work, path, modules)
        # The second build reuses only the unchanged modules that the first one has just provided.
        with package(new_config, new, all_modules, work / ".lake/build") as (work, path):
            after = dump(work, path, all_modules, audited)
    changed = compare(before, after, migration, modules)
    kept = sum(not generated(row, changed) for row in before.values())
    print(f"Tree {revision[:7]} with and without the migration: {kept} compiled declarations in "
          f"{len(modules)} modules keep their types and definitions. {len(changed)} recorded proofs changed.",
          flush=True)
    if changes:
        print(f"Not covered, changed since {revision[:7]} outside the migration: {', '.join(changes)}", flush=True)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    verify()
