"""Export and replay proof tasks from committed multi-module batches.

Every input comes from the revisions and digests in the batch manifest. Lean's parser supplies the
boundary between a statement and its proof, see extract_proofs.lean. The library used to extract
and replay a module holds its import closure and nothing else from the project. Lake supplies the
options of each module, and split_checks.py the rules for crossing a dataset split.

When the compiler is shared, run `lake env python3 ../tools/replay_modules.py BATCH` from lean/.
"""
import argparse
import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from contextlib import contextmanager, nullcontext
from pathlib import Path
from typing import NamedTuple

import batch_manifests
from pilot_snapshot import LEAN, ROOT, check, lock_is_current, package_directory, sha
from split_checks import (check_recorded_contexts, documented_exposures, recorded_tasks, source_overlaps,
                          split_exposures)
from validate_datasets import check_proof, pinned_environment

EXTRACTOR = ROOT / "tools/extract_proofs.lean"
LAKEFILES = {"lakefile.toml", "lakefile.lean"}
PACKAGE_PINS = ("lean-toolchain", "lake-manifest.json")
CONFIGURATION = {*PACKAGE_PINS, *LAKEFILES}
TOOLCHAIN_LIBRARIES = {"Init", "Std", "Lean", "Lake"}
# Set by elan or an enclosing `lake env`. Any of these could replace the snapshot's toolchain or library.
AMBIENT = ("ELAN_TOOLCHAIN", "LAKE", "LAKE_HOME", "LAKE_OVERRIDE_LEAN", "LEAN", "LEAN_GITHASH",
           "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT")
PROOF_TIMEOUT = 120  # seconds for each proof in a submission
UNREVIEWED = {"id", "source_revision", "formal_revision", "completion"}


class Module(NamedTuple):
    """Where a target module is elaborated, and what it sees there."""
    location: tuple  # working directory and LEAN_PATH
    imports: list
    project: list
    options: dict


def git(*args, cwd=None):
    return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=cwd or ROOT).decode()


def read_sources(ledger, check_current=False):
    # Digests pin committed bytes, so nothing here may translate line endings.
    sources = {}
    for path, digest in ledger["files"].items():
        revision = ledger["source_revision"] if path.startswith("thesis/") else ledger["formal_revision"]
        sources[path] = git("show", f"{revision}:{path}")
        check(sha(sources[path]) == digest, f"pinned input changed: {path}")
        if check_current:
            check(hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == digest,
                  f"current input differs: {path}")
    tree = git("ls-tree", "--name-only", f"{ledger['formal_revision']}:lean").splitlines()
    missing = sorted("lean/" + name for name in CONFIGURATION.intersection(tree) if "lean/" + name not in sources)
    check(not missing, f"manifest omits Lean configuration: {missing}")
    return sources


def declared_targets(ledger, sources):
    """List (family, target, module path, qualified name, role) and reject ambiguous manifests."""
    rows = [(family, target, "lean/" + file, name)
            for family, target in ledger["targets"].items()
            for name, file in [*((name, target["file"]) for name in target["declarations"]),
                               *target.get("supporting_tasks", {}).items()]]
    names = {row[3] for row in rows}
    repeated = [name for name, count in Counter(row[3] for row in rows).items() if count > 1]
    check(not repeated, f"declarations assigned more than once: {repeated}")
    roles = [(name, role) for role, names_ in ledger["task_roles"].items() for name in names_]
    check(sorted(name for name, _ in roles) == sorted(names),
          "task_roles must name each qualified declaration exactly once")
    for family, target in ledger["targets"].items():
        unknown = set(target.get("source_lines", {})) - {row[3] for row in rows if row[0] == family}
        check(not unknown, f"{family}: source_lines for unknown declarations {sorted(unknown)}")
    unknown = set(ledger.get("approvals", {})) - names
    check(not unknown, f"approvals for unknown declarations: {sorted(unknown)}")
    for _, _, path, name in rows:
        check(path in sources, f"{name}: {path} is not a pinned input")
    return [(*row, dict(roles)[row[3]]) for row in rows]


def source_span(target, name, sources):
    """Resolve a source passage. An override outside the family's span must say why."""
    path, (first, last) = target["source"]["path"], target["source"]["lines"]
    span = target.get("source_lines", {}).get(name, [first, last])
    reason = {}
    if isinstance(span, dict):
        check(span.keys() == {"lines", "outside_family"} and span["outside_family"].strip(),
              f"{name}: a source span outside its family needs `lines` and an `outside_family` reason")
        span, reason = span["lines"], {"outside_family": span["outside_family"]}
    lo, hi = span
    # TeX and the chapter index count newlines. splitlines() would also split at form feeds.
    lines = sources[path].removesuffix("\n").split("\n")
    check(1 <= lo <= hi <= len(lines), f"invalid source span for {name}")
    check((first <= lo and hi <= last) != bool(reason), f"{name}: source span {[lo, hi]} and family span "
          f"{[first, last]} disagree with its `outside_family` reason")
    return dict(path=path, lines=[lo, hi], text="\n".join(lines[lo-1:hi]), **reason)


def extract(request, work, toolchain):
    proc = subprocess.run(["lean", "--run", EXTRACTOR], cwd=work, input=json.dumps(request),
                          text=True, capture_output=True)
    check(proc.returncode == 0, proc.stderr + proc.stdout)
    reply = json.loads(proc.stdout)
    check(reply["lean"].endswith(toolchain.strip().split(":")[-1].removeprefix("v")),
          f"ran Lean {reply['lean']}, but the snapshot pins {toolchain.strip()}")
    return reply["result"]


def module_path(name):
    return "lean/" + name.replace(".", "/") + ".lean"


def module_name(path):
    return path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")


def import_closure(module, imports):
    """Return the project modules and the external modules which a pinned module imports."""
    roots = {module_name(path).split(".")[0] for path in imports}
    project, external, pending = set(), set(), [module]
    while pending:
        path = pending.pop()
        for name in imports[path]:
            root = name.split(".")[0]
            if root in roots:
                check(module_path(name) in imports, f"{path} imports {name}, which the manifest does not pin")
                if module_path(name) not in project:
                    project.add(module_path(name))
                    pending.append(module_path(name))
            elif root not in TOOLCHAIN_LIBRARIES:
                external.add(name)
    check(module not in project, f"target imported by its own context: {module}")
    return project, external


def select_pinned_toolchain():
    """Let elan read the snapshot's lean-toolchain instead of inheriting a compiler from the caller."""
    for name in AMBIENT:
        os.environ.pop(name, None)
    path = os.pathsep.join(entry for entry in os.environ["PATH"].split(os.pathsep)
                           if Path(entry).parent.parent.name != "toolchains")
    if shutil.which("lean", path=path) and shutil.which("lake", path=path):
        os.environ["PATH"] = path


def lake(work, *args, required=True):
    proc = subprocess.run(["lake", *args], cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    check(proc.returncode == 0 or not required, f"lake {' '.join(args)} failed:\n{proc.stdout}")
    return proc.returncode == 0


def package_problem(directory, packages):
    """Explain why installed packages differ from the locked ones, or return None."""
    for package in packages:
        path = directory / package_directory(package)
        if not (path / ".git").exists() or git("rev-parse", "HEAD", cwd=path).strip() != package["rev"]:
            return f"package is not installed at its locked revision: {package['name']}"
        if git("status", "--porcelain", "--untracked-files=no", cwd=path):
            return f"package has local edits: {package['name']}"
    return None


def package_cache():
    base = os.environ.get("THESIS_PACKAGE_CACHE")
    return Path(base) if base else Path.home() / ".cache/thesis-post-training/packages"


def build_external(work, external, packages):
    """Fetch the Mathlib prerequisites and compile external modules outside its cache."""
    if not external or lake(work, "build", "--no-build", *external, required=False):
        return
    if any(p["name"] == "mathlib" for p in packages):
        # The upstream cache follows imports within Mathlib. Cross the two packages in
        # the Rogers–Ramanujan proof first, so a fresh installation needs only its closure.
        sources = {"PaperLib": "FormalPapers", "TauCeti": "TauCeti"}
        seen, pending, mathlib = set(), set(external), set()
        while pending:
            headers = {}
            for module in pending - seen:
                root = module.split(".")[0]
                if root == "Mathlib":
                    mathlib.add(module)
                elif root in sources:
                    path = work / ".lake/packages" / sources[root] / (module.replace(".", "/") + ".lean")
                    headers[module] = path.read_text()
            seen.update(pending)
            if not headers:
                break
            imports = extract({"headers": headers}, work, (work / "lean-toolchain").read_text())
            pending = {name for names in imports.values() for name in names} - seen
        if mathlib:
            lake(work, "exe", "cache", "get", *sorted(mathlib))
    lake(work, "build", *external)


def provide_packages(work, external):
    """Link compiled packages at exactly the pinned revisions.

    The working tree's packages are used, read-only, while its lock includes every pinned entry. Otherwise Lake
    installs the pinned lock into a cache directory named by the toolchain and lock digests."""
    pins = [(work / name).read_text() for name in PACKAGE_PINS]
    packages = json.loads(pins[1])["packages"]
    check(all(package["type"] == "git" for package in packages), "only locked Git packages can be replayed")
    if not packages:
        return
    link = work / ".lake/packages"
    link.parent.mkdir()
    shared = LEAN / ".lake/packages"
    if lock_is_current(work) and not package_problem(shared, packages):
        link.symlink_to(shared, target_is_directory=True)
        build_external(work, external, packages)
        return
    store = package_cache().resolve() / sha(json.dumps(pins))[:24]
    (store / "packages").mkdir(parents=True, exist_ok=True)
    link.symlink_to(store / "packages", target_is_directory=True)
    print(f"Packages differ from the working tree. Using the pinned lock in {store}", file=sys.stderr, flush=True)
    with (store / "lock").open("w") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        lake(work, "env", "true")  # Loading the workspace checks out the locked revisions.
        check((work / "lake-manifest.json").read_text() == pins[1], "Lake changed the pinned lock")
        problem = package_problem(store / "packages", packages)
        check(problem is None, f"{store}: {problem}")
        build_external(work, external, packages)


def module_options(work, stem):
    """Read the options with which Lake compiled a target module."""
    setup = json.loads((work / ".lake/build/ir" / f"{stem}.setup.json").read_text())
    check(not setup["plugins"] and not setup["dynlibs"], f"{stem}: compiler plugins are unsupported")
    unsafe = [name for name in setup["options"] if name.removeprefix("weak.").startswith("debug.")]
    check(not unsafe, f"{stem}: debugging options can disable the kernel: {unsafe}")
    return setup["options"]


@contextmanager
def build_snapshot(sources, modules):
    """Build the pinned modules with Lake and yield the isolated environment of each target."""
    config = {path.removeprefix("lean/"): text for path, text in sources.items()
              if path.removeprefix("lean/") in CONFIGURATION}
    check(set(PACKAGE_PINS) <= config.keys() and LAKEFILES & config.keys(),
          "manifest must pin lean-toolchain, lake-manifest.json and a lakefile")
    for name in LAKEFILES & config.keys():
        check(not re.search("(more|weak)LeanArgs", config[name]), f"{name}: extra Lean arguments are unsupported")
    select_pinned_toolchain()
    with tempfile.TemporaryDirectory(prefix="thesis-replay-") as directory:
        work = Path(directory).resolve()
        for name, text in config.items():
            (work / name).write_text(text, newline="")
        imports = extract({"headers": {path: text for path, text in sources.items() if path.endswith(".lean")
                                       and path.removeprefix("lean/") not in CONFIGURATION}},
                          work, config["lean-toolchain"])
        closures = {module: import_closure(module, imports) for module in modules}
        project = set(modules).union(*(project for project, _ in closures.values()))
        provide_packages(work, sorted(set().union(*(external for _, external in closures.values()))))
        for path in project:
            dest = work / path.removeprefix("lean/")
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(sources[path], newline="")
        # Targets are compiled too. That checks them under Lake's own options and records these.
        lake(work, "build", *sorted(map(module_name, project)))
        search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=work, text=True)
        compiled = work / ".lake/build/lib/lean"
        environments = {}
        for index, (module, (visible, _)) in enumerate(closures.items()):
            library = work / "isolated" / str(index)
            library.mkdir(parents=True)
            for path in visible:
                stem = Path(path.removeprefix("lean/")).with_suffix("")
                (library / stem).parent.mkdir(parents=True, exist_ok=True)
                for artifact in (compiled / stem).parent.glob(stem.name + ".*"):
                    (library / stem).with_name(artifact.name).symlink_to(artifact)
            entries = [str(library) if Path(p).resolve() == compiled.resolve() else p
                       for p in search.strip().split(os.pathsep)]
            check(entries.count(str(library)) == 1, "Lake did not report the snapshot's library")
            environments[module] = Module((work, os.pathsep.join(entries)), imports[module], sorted(visible),
                                          module_options(work, module.removeprefix("lean/").removesuffix(".lean")))
        yield environments


def extract_parts(rows, sources, environments, known):
    """Split every target once, whatever the number of targets in its module."""
    parts = {}
    for path, module in environments.items():
        with pinned_environment(nullcontext(module.location)):
            request = dict(module=module_name(path), source=sources[path], options=module.options,
                           known=sorted(known), targets=[row[3] for row in rows if row[2] == path])
            parts.update(extract(request, module.location[0], sources["lean/lean-toolchain"]))
    return parts


def recorded_context(work, toolchain):
    """Return a function that lists the project source texts a recorded task shows its prover."""
    revisions = {}

    def load(revision):
        listing = git("ls-tree", "-r", "-z", "--name-only", "--full-tree", revision, "lean/")
        files = {path: git("show", f"{revision}:{path}") for path in listing.split("\0")
                 if path.endswith(".lean") and path.removeprefix("lean/") not in CONFIGURATION}
        return files, extract({"headers": files}, work, toolchain)

    def context(task):
        ref, revision = task["context"], task["formal_revision"]
        if revision not in revisions:
            revisions[revision] = load(revision)
        files, imports = revisions[revision]
        source = files[ref["path"]]
        # Batches from before byte offsets end every prefix at a line.
        prefix = (source.encode()[:ref["bytes"]].decode() if "bytes" in ref else
                  "".join(line + "\n" for line in source.split("\n")[:ref["lines"]]))
        check(sha(prefix) == ref["sha256"], f"{task['id']}: recorded context cannot be reconstructed")
        return [prefix, *(files[path] for path in import_closure(ref["path"], imports)[0])]

    return context


def tasks(ledger, sources, environments, parts):
    """Return (prefix, task) pairs. They depend on the manifest and its pinned inputs alone."""
    rows = declared_targets(ledger, sources)
    ids = {name: f"{family}/{name}" for family, _, _, name, _ in rows}
    exposures = documented_exposures(ledger)
    unused = {key for key in exposures if key[0] not in ids or key[1] not in parts[key[0]]["visible"]}
    check(not unused, f"manifest documents exposures that do not occur: {sorted(unused)}")
    pairs = []
    for family, target, path, name, role in rows:
        part, module = parts[name], environments[path]
        prefix = part["prefix"]
        check(sources[path].startswith(compose(prefix, part)), f"{name}: not a contiguous source slice")
        task = dict(
            id=ids[name], family=family, split=ledger["split"],
            source_revision=ledger["source_revision"], formal_revision=ledger["formal_revision"],
            source=source_span(target, name, sources), reading=target["reading"],
            declaration=name, proof_role=role,
            context=dict(path=path, lines=prefix.count("\n"), bytes=len(prefix.encode()), sha256=sha(prefix),
                         module=module_name(path), imports=module.imports,
                         project_imports={module_name(other): sha(sources[other]) for other in module.project},
                         lean_options=module.options,
                         visible_tasks=[ids[other] for other in part["visible"] if other in ids]),
            split_exposures=[dict(declaration=other, split=split, **({"reason": reason} if reason else {}))
                             for (exposing, other, split), reason in exposures.items() if exposing == name],
            source_overlaps=[dict(family=row["overlaps"], split=row["split"])
                             for row in ledger.get("source_overlaps", []) if row["family"] == family],
            answer_hints=dict(same_type=part["same_type"], docstring=part["docstring"]),
            statement=part["statement"], completion=part["completion"])
        pairs.append((prefix, {**task, **approval(ledger, task)}))
    return pairs


def approval(ledger, task):
    """Bind an explicit approval to everything the author reads. Only an entry for this task counts."""
    reviewed = {key: value for key, value in task.items() if key not in UNREVIEWED}
    digest = sha(json.dumps(reviewed, sort_keys=True, ensure_ascii=False))
    entry = ledger.get("approvals", {}).get(task["declaration"])
    if entry is None:
        return dict(review_digest=digest, author_approval="pending")
    check(entry.keys() == {"review_digest", "approved_by", "date"} and all(entry.values()),
          f"{task['declaration']}: an approval needs review_digest, approved_by and date")
    check(entry["review_digest"] == digest,
          f"{task['declaration']}: approval is stale, the reviewed content now has digest {digest}")
    return dict(review_digest=digest, author_approval="approved")


def compose(prefix, task):
    return prefix + task["statement"] + " :=" + task["completion"]


def submissions(group, isolated=False):
    """Return (code, declarations) for the proofs of one module.

    Proofs taken from one file are nested prefixes of it. Lean elaborates commands in order, and
    the extractor has established that every proof ends its command, so compiling the longest
    prefix under the same strict options also checks the shorter ones."""
    chains = []
    for code, name in sorted(((compose(prefix, task), task["declaration"]) for prefix, task in group),
                             key=lambda item: len(item[0]), reverse=True):
        chain = None if isolated else next(
            (chain for chain in chains if chain[0].startswith(code) and chain[0][len(code):][:1] in ("", "\n")), None)
        if chain:
            chain[1].append(name)
        else:
            chains.append((code, [name]))
    return chains


def replay(pairs, environments, isolated=False):
    for path, module in environments.items():
        group = [(prefix, task) for prefix, task in pairs if task["context"]["path"] == path]
        chains = submissions(group, isolated)
        with pinned_environment(nullcontext(module.location)):
            for code, names in chains:
                check_proof(code, *names, options=module.options, timeout=PROOF_TIMEOUT * len(names))
        print(f"{path}: {len(group)} proofs replayed and audited in {len(chains)} fresh compilations", flush=True)


def check_index(ledger):
    """Compare the pinned source spans with the working tree's chapter index."""
    chapters = json.loads((ROOT / "inventory/chapters.json").read_text())
    check(ledger["source_revision"] == chapters["source_revision"], "chapter revision differs")
    items = {item["id"]: item for item in chapters["items"]}
    for family, target in ledger["targets"].items():
        item = items.get(family, {})
        check(target["source"] == dict(path=item.get("file"), lines=item.get("lines")),
              f"chapter index differs: {family}")


def check_approved(pairs):
    pending = [task["id"] for _, task in pairs if task["author_approval"] != "approved"]
    check(not pending, f"tasks without author approval: {pending}")


def write_atomically(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=path.name, delete=False) as handle:
        handle.write(data)
    os.chmod(handle.name, 0o644)
    os.replace(handle.name, path)


def main():
    manifests = {k: v for k, v in batch_manifests.batch_manifests().items() if v.get("capture") == "git-snapshot"}
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("batch", choices=manifests)
    parser.add_argument("--export", action="store_true",
                        help="replay the proofs, then write the records and pin them in the manifest")
    parser.add_argument("--replace", action="store_true", help="let --export overwrite existing records")
    parser.add_argument("--check-current", action="store_true",
                        help="also compare the working tree's sources, chapter index and splits with the manifest")
    parser.add_argument("--require-approved", action="store_true",
                        help="fail unless the author approved every task, as a release must")
    parser.add_argument("--isolated", action="store_true", help="compile every proof in its own process")
    args = parser.parse_args()
    ledger = manifests[args.batch]
    out = ROOT / "datasets" / args.batch / "tasks.jsonl"
    # Compare records before the slow builds. Compare them with the regenerated ones afterwards.
    if args.export:
        check(args.replace or not out.exists(), f"{out} exists. Use --replace to rewrite published records")
    else:
        check(ledger.get("tasks_sha256"), "the manifest pins no exported records")
        check(hashlib.sha256(out.read_bytes()).hexdigest() == ledger["tasks_sha256"],
              "recorded proof tasks differ from the digest in the manifest")
    sources = read_sources(ledger, args.check_current)
    rows = declared_targets(ledger, sources)
    updated, recorded = ledger, []
    # Later batches and index revisions must not affect the replay of an older batch.
    if args.export or args.check_current:
        check_index(ledger)
        recorded = recorded_tasks(ROOT, args.batch)
        overlaps = source_overlaps(
            ledger, [(name, family, source_span(target, name, sources)) for family, target, _, name, _ in rows], recorded)
        updated = {**ledger, "source_overlaps": overlaps}
    known = {row[3] for row in rows} | {task["declaration"] for task in recorded}
    known |= {name for _, name, _ in documented_exposures(ledger)}
    with build_snapshot(sources, dict.fromkeys(row[2] for row in rows)) as environments:
        parts = extract_parts(rows, sources, environments, known)
        if args.export or args.check_current:
            updated["split_exposures"] = split_exposures(
                ledger, {row[3]: parts[row[3]]["visible"] for row in rows}, recorded)
            work = next(iter(environments.values())).location[0]
            check_recorded_contexts(ledger, parts, recorded, recorded_context(work, sources["lean/lean-toolchain"]))
        pairs = tasks(updated if args.export else ledger, sources, environments, parts)
        body = "".join(json.dumps(task, ensure_ascii=False) + "\n" for _, task in pairs).encode()
        check(args.export or out.read_bytes() == body, "regenerated proof tasks differ from the snapshot")
        if args.require_approved:
            check_approved(pairs)
        replay(pairs, environments, args.isolated)
    if args.export:
        check(batch_manifests.batch_manifests()[args.batch] == ledger, "the manifest changed during the export")
        updated["tasks_sha256"] = hashlib.sha256(body).hexdigest()
        write_atomically(out, body)
        write_atomically(batch_manifests.INVENTORY_DIR / f"{args.batch}.json",
                         (json.dumps(updated, indent=2, ensure_ascii=False) + "\n").encode())
    pending = sum(task["author_approval"] == "pending" for _, task in pairs)
    print(f"{len(pairs)} tasks, {pending} awaiting author approval")


if __name__ == "__main__":
    main()
