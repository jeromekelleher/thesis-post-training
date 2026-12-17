"""Run Lean on the thesis library and write blueprint/lean-audit.json.

    uv run tools/audit_blueprint.py            build, audit and write the record
    uv run tools/audit_blueprint.py --check    build, audit and compare with the record

The record holds the SHA-256 of every Lean input and the outcome of the finite identity-table
comparison. For every declaration in the source it holds the kind, the axioms, the direct uses, the
line that Lean reports, and a digest of what the compiled declaration means. The blueprint generator
compares the input digests with the working tree and runs nothing itself.

When the compiler is shared, run `lake env python3 ../tools/audit_blueprint.py` from lean/.
"""
import argparse
import json
import re
import subprocess
import tempfile
from pathlib import Path

from blueprint_lean import Problem, lean_library, require, sha

ROOT = Path(__file__).resolve().parents[1]
RECORD = "blueprint/lean-audit.json"
SETTINGS = ["lean/lean-toolchain", "lean/lake-manifest.json", "lean/lakefile.toml"]
DUMPER = "tools/dump_declarations.lean"  # prints compiled declarations, shared with source_migration.py
CHECKS = ["lean/CheckThesis.lean", "lean/CheckBlueprint.lean", DUMPER]
# The finite comparison: its Lean evaluator, the Python side and the saved counts.
BOUNDED = ["lean/CheckIdentityTable.lean", "tools/check_identity_table.py", "datasets/identity-table/evaluations.jsonl"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def reader(root):
    return lambda path: (root / path).read_text() if (root / path).is_file() else None


def input_digests(root):
    """The current digest of every file that the audit depends on. A missing file maps to None."""
    _, _, library = lean_library(reader(root), quick_check=False)
    rest = {p: sha((root / p).read_bytes()) if (root / p).is_file() else None for p in SETTINGS + CHECKS + BOUNDED}
    return dict(sorted({**library, **rest}.items()))


def source_revision(root, files):
    """The last commit that changed the library, if it holds the same sources as the working tree."""
    library = [p for p in files if p == "lean/Thesis.lean" or p.startswith("lean/Thesis/")]

    def git(*args):
        return subprocess.run(["git", *args], cwd=root, capture_output=True)
    revision = git("log", "-1", "--format=%H", "--", *library).stdout.decode().strip()
    same = revision and all(sha(git("show", f"{revision}:{p}").stdout) == files[p] for p in library)
    return revision if same else None


# The rows of a dumped term that refer to a constant.
REFERENCE = re.compile(r"^(?:c (.+) \[[^\[\]]*\]|j (.+) \d+ \d+)$", re.M)
NESTED = re.compile(r'Lean\.Name\.mk(?:Num (?P<a>.+) (?P<n>\d+)|Str (?P<b>.+) (?P<s>"(?:[^"\\]|\\.)*"))')


def plain_name(text):
    """Undo Lean's `repr` of a name. It writes some generated names as nested constructor calls."""
    parts = []
    while match := NESTED.fullmatch(text):
        parts.append(match["n"] or json.loads(match["s"]))
        text = match["a"] or match["b"]
        text = text[1:-1] if text.startswith("(") else text
    return unquoted_name(".".join([text.removeprefix("`"), *reversed(parts)]))


def unquoted_name(name):
    return name.replace("«", "").replace("»", "")


def read_dump(lines):
    """Reduce the output of dump_declarations.lean to {name: (digest, constants used)}.

    A theorem is its type. Any other constant is also its body. Proofs are not kept.
    """
    lines = iter(lines)
    loaded, counts, rows, constructors = json.loads(next(lines, "{}")).get("modules"), {}, {}, {}
    require(loaded, "the declaration dump has no module list")
    for line in lines:
        row = json.loads(line)
        counts[row["module"]] = counts.get(row["module"], 0) + 1
        value = "" if row["kind"] == "theorem" else row["value"]
        uses = {plain_name(a or b) for a, b in REFERENCE.findall(row["type"] + "\n" + value)}
        if constructor := re.fullmatch(r"constructor (.+) \d+ \d+ \d+", row["kind"]):
            constructors.setdefault(plain_name(constructor[1]), set()).add(unquoted_name(row["name"]))
        digest = sha(json.dumps([row["name"], row["kind"], row["levels"], row["type"], value], ensure_ascii=False))
        # Two modules can hold the same equation lemma, which Lean generates on demand.
        old = rows.get(row["name"], (digest, set()))
        rows[row["name"]] = (digest if old[0] == digest else sha("".join(sorted([old[0], digest]))), old[1] | uses)
    require(counts == {m: n for m, n in loaded.items() if n}, "the declaration dump is incomplete")
    names = {unquoted_name(name): name for name in rows}
    require(len(names) == len(rows), "two constants in the declaration dump have the same name")
    lost = []
    for name, (digest, uses) in rows.items():
        uses |= constructors.get(unquoted_name(name), set())
        lost += [f"{name} uses {u}" for u in uses if u not in names and re.match(r"(?:_private\.)?Thesis\b", u)]
        rows[name] = digest, {names[u] for u in uses if u in names}
    require(not lost, f"the declaration dump does not contain {len(lost)} constants that it refers to: {lost[:5]}")
    return rows


def meanings(rows, names):
    """Digest each named declaration with every Thesis constant that fixes its meaning.

    This covers what the source text leaves open: included variables, notation, instances and
    generated constants. Constants of Lean and Mathlib are covered by name.
    """
    found = {}
    for name in names:
        require(name in rows, f"{name} is absent from the compiled library")
        seen, queue = {name}, [name]
        while queue:
            new = rows[queue.pop()][1] - seen
            seen |= new
            queue += new
        found[name] = sha("".join(f"{n} {rows[n][0]}\n" for n in sorted(seen)))
    return found


def dump(command, **options):
    """Run dump_declarations.lean and read its output as a stream, since proofs make it long."""
    with tempfile.TemporaryFile("w+") as errors, \
            subprocess.Popen(command, text=True, stdout=subprocess.PIPE, stderr=errors, **options) as process:
        try:
            rows, problem = read_dump(process.stdout), None
        except (Problem, ValueError) as error:
            problem = error
            process.kill()
        if process.wait() or problem:
            errors.seek(0)
            raise Problem(f"{DUMPER} failed: {problem or ''}\n{errors.read()[-3000:]}")
    return rows


def summarize(constants, declarations):
    """Reduce the Lean environment to the declarations in the source.

    Constants that Lean generates, such as matchers and constructors, are replaced by what they use.
    """
    def source_name(name):
        name = re.sub(r"^_private\..*?\.0\.", "", name)
        return name if name in declarations else None

    rows = {}
    for constant in constants.values():
        name = source_name(constant["name"])
        if not name:
            continue
        require(name not in rows, f"the Lean environment has two constants named {name}")
        uses, seen, queue = set(), set(), list(constant["uses"])
        while queue:
            used = queue.pop()
            if used in seen:
                continue
            seen.add(used)
            if source_name(used):
                uses.add(source_name(used))
            elif used in constants:
                queue += constants[used]["uses"]
        rows[name] = dict(kind=constant["kind"], axioms=sorted(constant["axioms"]), uses=sorted(uses - {name}),
                          line=constant.get("line"))
    missing = sorted(set(declarations) - set(rows))
    require(not missing, f"declared in the source and absent from the Lean environment: {missing[:5]}")
    return dict(sorted(rows.items()))


def audit(root):
    lean = root / "lean"

    def run(*command, cwd=lean):
        result = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(result.returncode == 0, f"{' '.join(command)} failed:\n{result.stdout[-3000:]}")
        return result.stdout

    before = input_digests(root)
    require(None not in before.values(), f"missing audit inputs: {[p for p, d in before.items() if d is None]}")
    run("lake", "build", "Thesis")
    version = run("lake", "env", "lean", "--version").strip()
    audited = re.search(r"Audited (\d+) thesis declarations", run("lake", "env", "lean", "CheckThesis.lean"))
    require(audited, "CheckThesis.lean did not report an audit")
    output = run("lake", "env", "lean", "CheckBlueprint.lean")
    constants = {row["name"]: row for row in map(json.loads, output.splitlines())}
    declarations, modules, _ = lean_library(reader(root))
    rows = summarize(constants, declarations)
    compiled = dump(["lake", "env", "lean", "--run", str(root / DUMPER), *sorted(modules)], cwd=lean)
    for name, digest in meanings(compiled, [n for n in rows if not declarations[n]["private"]]).items():
        rows[name]["meaning"] = digest
    for name, row in rows.items():
        require(set(row["axioms"]) <= ALLOWED_AXIOMS, f"{name} uses the axioms {row['axioms']}")
        # Links use the line found by the text parser, so Lean has to agree with it.
        require(row["line"] == declarations[name]["line"],
                f"Lean places {name} at line {row['line']} and the parser at line {declarations[name]['line']}")
    bounded = re.search(r"(\d+) rows and (\d+) positive totals checked",
                        run("python3", str(root / BOUNDED[1]), cwd=root))
    require(bounded, "the identity-table comparison did not report its totals")
    require(input_digests(root) == before, "an input changed during the audit")
    return dict(
        comment="Written by tools/audit_blueprint.py from a Lean run. Do not edit.",
        lean_version=version, library_revision=source_revision(root, before),
        declarations_audited=int(audited[1]), allowed_axioms=sorted(ALLOWED_AXIOMS),
        bounded_comparison=dict(rows=int(bounded[1]), totals=int(bounded[2]), outcome="equal"),
        inputs=before, declarations=rows)


def render(record):
    """JSON with one line per declaration, which keeps diffs readable."""
    rows = record["declarations"]
    top = json.dumps({**record, "declarations": {}}, indent=2, ensure_ascii=False)
    body = ",\n".join(f"    {json.dumps(k, ensure_ascii=False)}: {json.dumps(v, ensure_ascii=False)}" for k, v in rows.items())
    return top[:top.rindex("{}")] + "{\n" + body + "\n  }\n}\n"


def audit_problems(record, root):
    """Reasons why the record does not describe the working tree."""
    if record is None:
        return [f"{RECORD} is missing"]
    current = input_digests(root)
    changed = sorted(p for p in current.keys() | record["inputs"].keys()
                     if current.get(p) is None or current.get(p) != record["inputs"].get(p))
    return [f"{p} differs from the audited file" for p in changed]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = ROOT / RECORD
    try:
        record = audit(ROOT)
        if args.check:
            old = json.loads(path.read_text()) if path.is_file() else {}
            different = [k for k in record if old.get(k) != record[k]]
            require(not different, f"{RECORD} differs from this Lean run in {', '.join(different)}")
        else:
            path.write_text(render(record))
    except Problem as problem:
        raise SystemExit(f"error: {problem}")
    print(f"{'ok' if args.check else 'wrote ' + RECORD}: {record['declarations_audited']} declarations audited, "
          f"{len(record['declarations'])} source declarations, "
          f"{record['bounded_comparison']['totals']} finite totals equal")


if __name__ == "__main__":
    main()
