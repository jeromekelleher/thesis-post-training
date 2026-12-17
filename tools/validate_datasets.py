"""Validate every published dataset, or replay the pilot alone with --pilot-only.

The default checks all files and runs each batch's replay through corpus.py. The functions here
check the pilot and supply proof checking to the batch tools. Uses only Python's stdlib.

Trust: every proof replayed here comes from this repository's pinned history, which its author
controls. Lean code can run programs while it elaborates, and the axiom audit reads an environment
which that code produced. The checks therefore catch drift and mistakes in trusted records. They
are no sandbox and give no verdict on code from an untrusted source.
"""
import argparse
import tempfile
from contextlib import contextmanager
import json
import os
import re
import subprocess
from collections import Counter
from pathlib import Path

from pilot_baseline import verify_baseline
from pilot_program import program_bundle
from pilot_snapshot import ROOT, LEAN, INVENTORY, historical_build, git_file, sha, check

ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")


@contextmanager
def pinned_environment(build):
    global LEAN
    previous_dir = LEAN
    previous_path = os.environ.get("LEAN_PATH")
    with build as (work, path):
        LEAN = work
        os.environ["LEAN_PATH"] = path
        try:
            yield work
        finally:
            LEAN = previous_dir
            if previous_path is None:
                os.environ.pop("LEAN_PATH", None)
            else:
                os.environ["LEAN_PATH"] = previous_path


def context(record, revision):
    ref = record["context"]
    source = git_file(revision, ref["path"])
    lines = source.splitlines(keepends=True)
    prefix = "".join(lines[:ref["lines"]])
    check(sha(prefix) == ref["sha256"], "context hash mismatch")
    check(source[len(prefix):].startswith(record["statement"] + " := "), "statement drift")
    return prefix + record["statement"] + " := "


def elaborate(code, timeout=120):
    return subprocess.run(
        ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "--stdin"],
        cwd=LEAN, text=True, input=code, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        timeout=timeout,
    )


def check_proof(code, *declarations, warnings_as_errors=True, options=None, timeout=120):
    # Candidate diagnostics are returned for tactic replay but never authorize an axiom.
    # `code` must be trusted, see the module docstring.
    # Project options may change elaboration, but not the treatment of warnings such as `sorry`.
    options = {"autoImplicit": False} if options is None else {
        name: value for name, value in options.items() if name.removeprefix("weak.") != "warningAsError"}
    options["warningAsError"] = warnings_as_errors
    flags = [f"-D{name}={str(value).lower() if isinstance(value, bool) else value}"
             for name, value in options.items()]
    with tempfile.TemporaryDirectory(prefix="lean-proof-") as work:
        source = Path(work) / "Submission.lean"
        source.write_text(code)
        result = subprocess.run(["lean", *flags, "-R", work, "-o", source.with_suffix(".olean"), source],
                                cwd=LEAN, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=timeout)
        check(result.returncode == 0, result.stdout)
        for name in declarations:
            check(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*\??", name) is not None, "invalid declaration")
        names = ", ".join("`" + name for name in declarations)
        allow = ", ".join("`" + name for name in ALLOWED_AXIOMS)
        audit = f"""import Lean
import Submission
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  for name in #[{names}] do
    discard <| getConstInfo name
    for ax in ← collectAxioms name do
      unless (#[{allow}] : Array Name).contains ax do
        throwError "disallowed axiom {{ax}} in {{name}}"
"""
        env = dict(os.environ, LEAN_PATH=work + os.pathsep + os.environ.get("LEAN_PATH", ""))
        audited = subprocess.run(["lean", "--stdin"], cwd=LEAN, env=env, input=audit, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
        check(audited.returncode == 0, audited.stdout)
        return result.stdout


def classify(prompt, candidate, declaration):
    try:
        check_proof(prompt + " " + candidate, declaration)
    except (ValueError, subprocess.TimeoutExpired) as err:
        # Temporary submission paths do not identify a result.
        return False, re.sub(r"/[^\s:]*lean-proof-[^/\s]+/Submission.lean", "Submission.lean", str(err))
    return True, ""


def rejection_reason(prompt, candidate, declaration, strict_diagnostic):
    """Classify a strict rejection by checking the same proof with ordinary warnings."""
    try:
        output = check_proof(prompt + " " + candidate, declaration, warnings_as_errors=False)
    except subprocess.TimeoutExpired:
        return {"kind": "diagnostic_timeout"}
    except ValueError:
        return {"kind": "proof_check_failed"}
    warnings = re.findall(r"^.*?:\d+:\d+: warning: (.*)$", output, re.M)
    errors = re.findall(r"^.*?:\d+:\d+: error: (.*)$", strict_diagnostic, re.M)
    if warnings and warnings == errors:
        return {"kind": "warnings_as_errors", "warnings": warnings}
    return {"kind": "unexplained_rejection"}


def records(path):
    # JSON strings may contain Unicode line separators, which splitlines() would break.
    return [json.loads(line) for line in path.read_text(encoding="utf-8").split("\n") if line.strip()]


def replay(record, base):
    code = base + record["completion"]
    name = record["declaration"]
    if record["kind"] == "tactic":
        old = "by\n  " + record["tactic"] + "\n"
        check(record["completion"].startswith(old), "tactic does not match proof prefix")
        traced = base + record["completion"].replace(
            old, "by\n  trace_state\n  " + record["tactic"] + "\n  trace_state\n", 1)
        output = check_proof(traced, name).strip()
        check(output == record["goals_before"] + "\n" + record["goals_after"], "goal trace changed")
    elif record["kind"] == "compiler_repair":
        failed = elaborate(base + record["failed_completion"])
        check(failed.returncode != 0 and record["expected_error"] in failed.stdout,
              f"failed attempt no longer reproduces: {failed.stdout}")
    elif record["kind"] == "critic":
        witness = record["counterexample"]
        n, printed, actual = (witness[k] for k in ("n", "printed_count", "actual_count"))
        check(all(type(x) is int for x in (n, printed, actual)) and min(n, actual) >= 0,
              "invalid witness fields")
        # Lean checks the recorded integers against the already certified proposition.
        code += (f"\nexample : ((rows {n} 2).card : Int) - (rows {n} 1).card + "
                 f"(rows {n} 3).card = ({printed} : Int) ∧ (withoutTwo {n}).card = {actual} "
                 f":= {name}\n")
    elif record["kind"] == "verified_program":
        bundle = program_bundle(json.loads(INVENTORY.read_text()))
        check(all(record.get(k) == v for k, v in bundle.items()), "verified-program bundle drift")
        task = record["machine_task"]
        check_proof(task["prompt_context"] + " " + task["completion"], task["declaration"])
        check_proof("import Thesis.Algorithms.RuleAscCount\n", *record["supporting_declarations"])
    else:
        check(record["kind"] == "proof", "unexpected record kind")
    check_proof(code, name)


def validate(inv):
    revision = inv["formal_revision"]
    families = {i["id"]: i for i in inv["results"]}
    data = [r for f in sorted((ROOT / "datasets").glob("*/pilot.jsonl")) for r in records(f)]
    check({r["id"] for r in data} == set(inv["record_ids"]) and len(data) == len(inv["record_ids"]),
          "missing or duplicate pilot records")
    by_id = {}
    for r in data:
        family = families[r["family"]]
        check(r["split"] == family["split"] and r["source_revision"] == inv["source_revision"]
              and r["formal_revision"] == revision, "family split or provenance mismatch")
        check(r["reviewed_target"] == family["statement"] and r["declaration"] in family["declarations"],
              "reviewed target mismatch")
        loc = family["source"]
        lines = git_file(inv["source_revision"], loc["path"]).splitlines()
        check(r["informal"] == "\n".join(lines[loc["first_line"]-1:loc["last_line"]]), "source span drift")
        base = context(r, revision)
        replay(r, base)
        by_id[r["id"]] = r
        print(f"PASS {r['id']}", flush=True)
    attempts = records(ROOT / "datasets/evaluation/fresh_attempts.jsonl")
    check(len(attempts) == len(families) == len({by_id[a["record_id"]]["family"] for a in attempts}),
          "expected one fresh attempt per family")
    fresh = validate_attempts(attempts, by_id, inv, original=True)
    machine = records(ROOT / "datasets/evaluation/machine_attempt.jsonl")
    check(len(machine) == 1 and machine[0]["record_id"] == "ruleasc.block_writes", "missing machine attempt")
    program = validate_attempts(machine, by_id, inv)
    print(f"{len(data)} curated records replayed. Tool-free attempts: {summary(fresh)} on the original prompts, "
          f"{summary(program)} on the definition-only program task.")


def summary(outcomes):
    """Describe replayed outcomes. A provider error is neither a success nor a rejection."""
    text = f"{outcomes['accepted']} of {outcomes['accepted'] + outcomes['rejected']} accepted"
    return text + (f" with {outcomes['provider error']} provider errors" if outcomes["provider error"] else "")


def validate_attempts(attempts, by_id, inv, original=False):
    """Replay each attempt, compare it with its recorded outcome and return the number of each outcome."""
    families, outcomes = {row["id"]: row for row in inv["results"]}, Counter()
    for a in attempts:
        prompt = a["prompt_context"]
        if a["record_id"] == "ruleasc.block_writes":
            task = by_id["ruleasc.program"]["machine_task"]
            check(prompt == task["prompt_context"], "machine task context drift")
            name = task["declaration"]
        else:
            r = by_id[a["record_id"]]
            digest = families[r["family"]]["first_attempt_context_sha256"]
            check(sha(prompt) == digest or (not original and prompt == context(r, inv["formal_revision"])),
                  "fresh attempt context drift")
            check(prompt.rstrip().endswith(r["statement"] + " :="), "fresh target drift")
            name = r["declaration"]
        check(a["tools"] == [] and a["model"] in a["usage"] and
              a["model"] == inv["tool_versions"]["fresh_prover_model"], "model configuration drift")
        check(a.get("prompt_sha256", sha(prompt)) == sha(prompt), "attempt hash drift")
        if a.get("provider_error"):
            check(a["accepted"] is False and a["diagnostic"] == "provider error", "provider outcome drift")
            outcomes["provider error"] += 1
            print(f"{a['record_id']}: provider error", flush=True)
            continue
        accepted, diagnostic = classify(prompt, a["candidate"], name)
        check(accepted == a["accepted"] and diagnostic == a.get("diagnostic", ""), diagnostic or "outcome drift")
        if "rejection" in a:
            check(not accepted and rejection_reason(prompt, a["candidate"], name, diagnostic) == a["rejection"],
                  "recorded rejection reason changed")
        outcome = "accepted" if accepted else "rejected"
        outcomes[outcome] += 1
        print(f"{a['record_id']}: {outcome}", flush=True)
    return outcomes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--attempts", type=Path, help="classify and verify newly captured attempts. This runs their "
                        "Lean code with your permissions, so read it first")
    parser.add_argument("--check-current", action="store_true",
                        help="only compare the current definitions and signatures with the review baseline")
    parser.add_argument("--pilot-only", action="store_true", help="replay only the historical pilot records")
    args = parser.parse_args()
    inv = json.loads(INVENTORY.read_text())
    if args.check_current:
        verify_baseline(inv)
        print("Current named declarations match the proposed definition-review baseline.")
        return
    if not args.attempts and not args.pilot_only:
        from corpus import validate as validate_corpus
        raise SystemExit(validate_corpus())
    with pinned_environment(historical_build(inv)):
        if args.attempts:
            data = {r["id"]: r for path in (ROOT / "datasets").glob("*/pilot.jsonl") for r in records(path)}
            validate_attempts(records(args.attempts), data, inv)
        else:
            validate(inv)


if __name__ == "__main__":
    main()
