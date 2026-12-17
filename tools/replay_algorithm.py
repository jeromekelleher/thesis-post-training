"""Replay a single-module algorithm batch, including any recorded tool-free attempt."""
import argparse
import json
import re
import subprocess
from pathlib import Path

from batch_manifests import batch_manifests
from counting_attempt import snapshots
from pilot_snapshot import LEAN, ROOT, build_package, check, sha
from replay_counting import replay, tasks
from source_migration import audited_imports, current_matches, verify, verify_extension
from validate_datasets import check_proof, classify, pinned_environment, records, rejection_reason


def replay_fresh(attempt, data, edits, pairs):
    call, = records(data / "evidence/authoring.jsonl")
    check(call["target"] == attempt["target"] and call["tools"] == [] and not call["provider_error"]
          and call["model"] in call["usage"] and sha(call["prompt"]) == attempt["prompt_sha256"],
          "fresh attempt metadata mismatch")
    (prefix, task), = (p for p in pairs if p[1]["declaration"].rsplit(".", 1)[1] == call["target"])
    prompt = call["prompt"][call["prompt"].index("\n\nmodule\n") + 2:]
    if "original_prefix_sha256" in attempt:
        # A pre-declaration repair can make the final task prefix differ from the first submission.
        prefix, separator, _ = edits[0][1].partition(task["statement"] + " := ")
        check(separator and sha(prefix) == attempt["original_prefix_sha256"], "first submission context drift")
    base = prefix + task["statement"]
    suffix = attempt["statement_suffix"]
    check(re.fullmatch(r"\s*:=\n", suffix) and prompt == base + suffix,
          "fresh prompt has a different Lean context")
    namespace = task["declaration"].rsplit(".", 1)[0]
    check(edits[0][1] == base + " := " + call["proposal"] + f"\n\nend {namespace}\n",
          "first compiler submission differs from the proposal")

    accepted, diagnostic = classify(prompt, call["proposal"], task["declaration"])
    check(accepted == attempt["accepted"], diagnostic or "fresh classification changed")
    reason = None
    if not accepted:
        reason = rejection_reason(prompt, call["proposal"], task["declaration"], diagnostic)
    check(reason == attempt.get("rejection"), f"fresh rejection reason changed: {reason}")
    print(f"Fresh tool-free {call['target']}: {'accepted' if accepted else 'rejected'}", flush=True)


def check_current(batch, inv, file, pairs, reviewed, migrated, seed):
    """Audit the current module against its current imports, which can differ from the frozen library
    even when the module itself has been approved again. Then compare any migrated sources."""
    names = [task["declaration"] for _, task in pairs]
    for target in inv["targets"].values():
        names.extend(target.get("current_evidence", []))
    with pinned_environment(build_package(*audited_imports(file, reviewed), seed=seed)):
        check_proof((ROOT / file).read_text(), *names, *inv.get("additional_current_theorems", []))
    print(f"Current {batch} theorems audited.", flush=True)
    if migrated:
        verify(reviewed, seed)
    elif any(current_matches(p, reviewed[p], recorded=reviewed) == "extended"
             for p in ("lean/lake-manifest.json", "lean/lakefile.toml") if p in reviewed):
        verify_extension(reviewed, seed)


def main(default_batch=None):
    parser = argparse.ArgumentParser(description=__doc__)
    manifests = batch_manifests()
    if default_batch is None:
        batches = [name for name, manifest in manifests.items() if "fresh_attempt" in manifest]
        parser.add_argument("batch", choices=batches)
    parser.add_argument("--export", action="store_true", help="regenerate the historical proof records")
    parser.add_argument("--check-current", action="store_true", help="also check and audit the current module")
    args = parser.parse_args()
    batch = default_batch or args.batch
    data = ROOT / "datasets" / batch
    ledger = data / "evidence/compiler.jsonl"
    inv = manifests[batch]
    edits = list(snapshots(records(ledger)))
    paths = {target["file"] for target in inv["targets"].values()}
    check(len(paths) == 1, f"{batch} requires one Lean module, found {sorted(paths)}")
    module_path, = paths
    file = "lean/" + module_path
    check(all("lean/" + r["file"] == file for r, _ in edits), "unexpected compiler input")
    final, module = edits[-1]
    check(final["exit_code"] == 0, "unverified final submission")
    frozen = {file: module}
    reviewed, migrated = {}, False
    for path, digest in inv["files"].items():
        if args.check_current:
            # A pending review can be recorded as null.
            review = inv.get("author_review") or {}
            reviewed[path] = review.get("module_sha256", digest) if path == file else digest
            match = current_matches(path, reviewed[path], recorded=inv["files"])
            check(match, f"current source mismatch: {path}")
            migrated |= match == "migrated"
        if path not in frozen:
            current = ROOT / path
            if current.is_file() and sha(current.read_text()) == digest:
                frozen[path] = current.read_text()
            else:
                revision = inv["source_revision"] if path.startswith("thesis/") else inv["pre_edit_revision"]
                frozen[path] = subprocess.check_output(["git", "show", f"{revision}:{path}"], cwd=ROOT, text=True)
        check(sha(frozen[path]) == digest, f"historical source mismatch: {path}")

    inventory = json.loads((ROOT / "inventory/chapters.json").read_text())
    check(inventory["source_revision"] == inv["source_revision"], "thesis revision mismatch")
    pairs = list(tasks(inv, {r["id"]: r for r in inventory["items"]}, frozen))
    path = data / "tasks.jsonl"
    output = "".join(json.dumps(task, ensure_ascii=False) + "\n" for _, task in pairs)
    if args.export:
        path.write_text(output)
        return
    check(path.read_text() == output, "historical proof records differ")
    # Build only the imports. The target module itself is absent from the prover's library.
    imports = {Path(p).relative_to("lean"): s for p, s in frozen.items() if p.startswith("lean/") and p != file}
    targets = re.findall(r"^public import (Thesis\.[\w.]+)$", module, re.M)
    with pinned_environment(build_package(imports, targets)) as work:
        if inv["fresh_attempt"] is not None:
            replay_fresh(inv["fresh_attempt"], data, edits, pairs)
        replay(pairs, len({task["family"] for _, task in pairs}), ledger)
        if args.check_current:
            check_current(batch, inv, file, pairs, reviewed, migrated, work / ".lake/build")


if __name__ == "__main__":
    main()
