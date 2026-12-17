"""Pin the Thesis modules behind derived records and provide the matching compiled library.

Derived records quote evaluators and theorems from several batches. A pin lists the import closure
of those modules with digests, and one commit which holds all of them. Replay uses the working tree
while it still matches the pin and otherwise rebuilds the pinned revision, as the batch replays do.
"""
import atexit
import json
import os
import re
import subprocess
import tempfile
from contextlib import contextmanager, nullcontext
from functools import cache
from pathlib import Path

from blueprint_lean import COMMAND, parse_module, strip_lean
from pilot_snapshot import LEAN, ROOT, build_package, check, git_file, sha
from validate_datasets import pinned_environment

# Seconds for one submission which checks many records. The limit also has to cover a busy machine.
BULK_TIMEOUT = 1800
CONFIGURATION = ("lean/lean-toolchain", "lean/lake-manifest.json", "lean/lakefile.toml")
PERMITTED_IMPORTS = {"Init", "Std", "Mathlib", "Thesis"}
EXTERNAL_MODULE = "PaperLib.NumberTheory.QSeries.RogersRamanujanPartitions"
MANIFEST_FIELDS = {"formal_revision", "inputs_revision", "modules", "files", "outputs"}
# Generated files are outputs of an export, so they need not be committed before the next one.
GENERATED = ("datasets/numeric/items.jsonl", "datasets/numeric/manifest.json", "datasets/statement/derived.jsonl",
             "datasets/critic/derived.jsonl", "datasets/augmentation/derived.jsonl",
             "datasets/verified_program/derived.jsonl", "datasets/evaluation/evidence_index.jsonl",
             "datasets/evaluation/derived_manifest.json")
# Everything that decides the content of a derived record, including the code which writes it.
GENERATORS = tuple(f"tools/{name}.py" for name in (
    "blueprint_lean", "check_partition_algorithms", "check_rulegen_buffer", "derived_catalog", "derived_library",
    "derived_records", "numeric_items", "review_status", "split_registry", "witness_checks"))
INPUTS = ("inventory", "blueprint/approvals.json", ":(glob)datasets/**/*.jsonl", *GENERATORS)


def read_text(path):
    """Read a file without translating line endings, which would hide a change from its digest."""
    return path.read_bytes().decode()


def module_path(module):
    return "lean/" + module.replace(".", "/") + ".lean"


def header_tokens(text):
    """Yield the words at the start of a module, without whitespace and comments."""
    position, word = 0, re.compile(r"(?:(?!--|/-)\S)+")
    while position < len(text):
        if text[position].isspace():
            position += 1
        elif text.startswith("--", position):
            position = (text.find("\n", position) + 1) or len(text)
        elif text.startswith(("/--", "/-!"), position):
            return  # A documentation comment is already a command.
        elif text.startswith("/-", position):
            depth, position = 1, position + 2
            while depth:
                boundary = re.compile("/-|-/").search(text, position)
                check(boundary, "unterminated comment in a module header")
                depth, position = depth + (1 if boundary[0] == "/-" else -1), boundary.end()
        else:
            match = word.match(text, position)
            yield match[0]
            position = match.end()


def header_imports(text):
    """Return the imports of a module header. Lean's own parser confirms them in `confirm_headers`."""
    tokens, found = list(header_tokens(text)), []
    index = int(tokens[:1] == ["module"])
    index += int(tokens[index:index + 1] == ["prelude"])
    while True:
        start = index
        while tokens[index:index + 1] in (["public"], ["meta"]):
            index += 1
        if tokens[index:index + 1] != ["import"]:
            check(start == index or tokens[index:], "the module header is incomplete")
            return found
        index += 1 + int(tokens[index + 1:index + 2] == ["all"])
        check(tokens[index:] and re.fullmatch(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*", tokens[index]),
              f"unsupported import {tokens[index:index + 1]}")
        found.append(tokens[index])
        index += 1


def project_closure(modules, read):
    """Map every Thesis module reachable from `modules` to its source, using `read(path)`.

    A module anywhere in the closure may import the permitted libraries and nothing else."""
    sources, pending = {}, [module_path(m) for m in modules]
    while pending:
        path = pending.pop()
        if path not in sources:
            sources[path] = read(path)
            check(sources[path] is not None, f"missing import {path}")
            imports = header_imports(sources[path])
            foreign = sorted(m for m in imports if m.split(".")[0] not in PERMITTED_IMPORTS and m != EXTERNAL_MODULE)
            check(not foreign, f"{path}: imports outside the permitted libraries: {foreign}")
            pending += [module_path(m) for m in imports if m.split(".")[0] == "Thesis"]
    return sources


@cache
def object_reader():
    """Start one `git cat-file` for all reads. A process per file would dominate the structural pass."""
    process = subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    atexit.register(process.communicate)
    return process


# Revisions are immutable, and many records quote the same few files.
@cache
def show(revision, path):
    """Read a committed file, or return None if the revision lacks it."""
    check("\n" not in f"{revision}{path}", "invalid object name")
    reader = object_reader()
    reader.stdin.write(f"{revision}:{path}\n".encode())
    reader.stdin.flush()
    header = reader.stdout.readline().decode().split()
    if header[-1] == "missing":
        return None
    check(header[-2] in ("blob", "tree"), f"unreadable object {revision}:{path}")
    body = reader.stdout.read(int(header[-1]) + 1)[:-1]
    return body.decode() if header[-2] == "blob" else None


@cache
def pinned_file(revision, path):
    """Read a pinned file. The pilot's archive stands in for commits which a shallow clone lacks."""
    text = show(revision, path)
    return git_file(revision, path) if text is None else text


def header_end(body):
    """Find the `:=` which starts a proof or value. A `let` or `have` in the statement owns the next one."""
    depth = local = 0
    for match in re.finditer(r"[(\[{⟨)\]}⟩]|(?<![\w.'])(?:let|have)(?![\w'])|(?<=\s):=(?=\s)", body):
        token = match[0]
        if token in "([{⟨":
            depth += 1
        elif token in ")]}⟩":
            depth -= 1
        elif depth == 0 and token != ":=":
            local += 1
        elif depth == 0 and local:
            local -= 1
        elif depth == 0:
            return match.start()
    return len(body)


def quote(text, entry):
    """Return the header of a parsed declaration, together with the section variables in scope."""
    lines, code = text.split("\n"), strip_lean(text).split("\n")
    start = entry["line"] - 1
    stop = next((i for i in range(start + 1, len(code)) if COMMAND.match(code[i])), len(code))
    while not code[stop - 1].strip():
        stop -= 1  # Comments before the next command document that command.
    body = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", "\n".join(lines[start:stop])).rstrip()
    end = header_end(body)
    scopes = [[]]
    for block in re.split(r"\n(?=\S)", "\n".join(lines[:start])):
        if re.match(r"(?:noncomputable )?section\b|namespace\b|mutual\b", block):
            scopes.append([])
        elif re.match(r"end\b", block) and len(scopes) > 1:
            scopes.pop()
        elif re.match(r"(?:variable|include)\b", block):
            scopes[-1].append(block.rstrip())
    variables = "\n".join(line for scope in scopes for line in scope)
    return dict(statement=body[:end].rstrip()) | (dict(variables=variables) if variables else {})


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def committed_revision(files):
    """Return a commit which holds exactly these inputs, or None while some are uncommitted."""
    for revision in filter(None, (git("log", "-1", "--format=%H", "--", *files), git("rev-parse", "HEAD"))):
        texts = {path: show(revision, path) for path in files}
        if all(text is not None and sha(text) == files[path] for path, text in texts.items()):
            return revision
    return None


def committed_inputs():
    """Return the commit which holds every ledger, task, review, evidence and code input of an export."""
    changed = git("status", "--porcelain", "--untracked-files=all", "--", *INPUTS,
                  *(f":(exclude){path}" for path in GENERATED))
    check(not changed, f"commit these inputs before exporting:\n{changed}")
    return git("rev-parse", "HEAD")


def pin(modules):
    """Describe the working tree's modules. Uncommitted modules cannot be pinned."""
    sources = project_closure(modules, lambda path: read_text(ROOT / path))
    sources |= {path: read_text(ROOT / path) for path in CONFIGURATION}
    files = {path: sha(sources[path]) for path in sorted(sources)}
    revision = committed_revision(files)
    check(revision, "no commit holds these Lean inputs; commit them before exporting")
    return dict(formal_revision=revision, modules=sorted(modules), files=files)


def check_pins(pins, modules=None):
    """Compare a manifest with its commit and with the modules that the catalogue needs now."""
    missing = sorted(MANIFEST_FIELDS - pins.keys())
    check(not missing, f"the manifest lacks {missing}; export the records again")
    revision = pins["formal_revision"]
    check(isinstance(revision, str) and re.fullmatch(r"[0-9a-f]{40}", revision), "the manifest names no commit")
    exported = pins["inputs_revision"]
    check(isinstance(exported, str) and re.fullmatch(r"[0-9a-f]{40}", exported), "the manifest names no inputs commit")
    absent = [path for path in GENERATORS if show(exported, path) is None]
    check(not absent, f"the inputs commit {exported} lacks {absent}")
    check(modules is None or pins["modules"] == sorted(modules), "the catalogue needs other modules than the manifest "
          f"pins: {sorted(set(modules or ()) ^ set(pins['modules']))}; export the records again")
    sources = project_closure(pins["modules"], lambda path: show(revision, path))
    sources |= {path: show(revision, path) for path in CONFIGURATION}
    check({path: text and sha(text) for path, text in sources.items()} == pins["files"],
          f"the pinned digests differ from the import closure at {revision}")


def publish(manifest, pins, outputs):
    """Replace each output atomically and the manifest last. It pins the digest of every output."""
    digests = {path.name if path.parent == manifest.parent else f"../{path.parent.name}/{path.name}": sha(text)
               for path, text in outputs.items()}
    for path, text in [*outputs.items(), (manifest, json.dumps(pins | dict(outputs=digests), indent=2) + "\n")]:
        path.parent.mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=path.parent, prefix=path.name, delete=False) as file:
            file.write(text)
        os.chmod(file.name, 0o644)
        os.replace(file.name, path)


def output_problems(manifest, pins, expected):
    """Compare the outputs on disk with the digests in their manifest."""
    names = {(manifest.parent / name).resolve(): digest for name, digest in pins["outputs"].items()}
    problems = [] if names.keys() == {path.resolve() for path in expected} else [
        "the manifest lists other outputs than the exporter writes"]
    for path in expected:
        if not path.is_file():
            problems.append(f"missing output {path.parent.name}/{path.name}")
        elif sha(read_text(path)) != names.get(path.resolve()):
            problems.append(f"{path.parent.name}/{path.name} differs from the digest in its manifest")
    return problems


def matches_working_tree(pins):
    return all((ROOT / path).is_file() and sha(read_text(ROOT / path)) == digest
               for path, digest in pins["files"].items())


def confirm_headers(sources, toolchain):
    """Compare `header_imports` with Lean's parser, which reads a header without elaborating it."""
    from replay_modules import extract
    modules = {path: text for path, text in sources.items() if path.endswith(".lean")}
    parsed = extract({"headers": modules}, LEAN, toolchain)
    for path, text in modules.items():
        check(parsed[path] == header_imports(text), f"{path}: Lean reads the imports {parsed[path]}")


@contextmanager
def library(pins):
    """Compile the pinned modules and direct `check_proof` and `elaborate` to them."""
    revision = pins["formal_revision"]
    sources = {path: show(revision, path) for path in pins["files"]}
    for path, text in sources.items():
        check(text is not None and sha(text) == pins["files"][path], f"pinned input unavailable: {path}")
    confirm_headers(sources, sources["lean/lean-toolchain"])
    if matches_working_tree(pins):
        built = subprocess.run(["lake", "build", *pins["modules"]], cwd=LEAN, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        check(built.returncode == 0, built.stdout[-4000:])
        env = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
        path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=LEAN, env=env, text=True)
        build = nullcontext((LEAN, path.strip()))
    else:
        build = build_package({Path(path).relative_to("lean"): text for path, text in sources.items()},
                              pins["modules"])
    with pinned_environment(build):
        yield
