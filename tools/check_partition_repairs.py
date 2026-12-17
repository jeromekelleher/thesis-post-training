"""Replay four rejected RuleDesc summation proofs in their pinned import environment."""
import json
from pathlib import Path

from counting_attempt import snapshots
from pilot_snapshot import ROOT, build_package, check, git_file, sha
from validate_datasets import elaborate, pinned_environment, records

BATCH = "partition-algorithms"
TARGET = "Thesis/PartitionAlgorithms/RuleDescSum.lean"


def main():
    ledger = json.loads((ROOT / "inventory" / f"{BATCH}.json").read_text())
    source = ledger["formal_revision"]
    inputs = {}
    for name, digest in ledger["files"].items():
        if name.startswith("lean/") and name != f"lean/{TARGET}":
            text = git_file(source, name)
            check(sha(text) == digest, f"pinned import mismatch in {name}")
            inputs[Path(name).relative_to("lean")] = text
    path = ROOT / "datasets" / BATCH / "evidence" / "ruledesc-compiler.jsonl"
    modules = ["Thesis.PartitionAlgorithms.RuleDesc", "Thesis.PartitionTheory.Descending"]
    with pinned_environment(build_package(inputs, modules)):
        checked = 0
        for row, attempt in snapshots(records(path)):
            check(row["file"] == TARGET and row["expected_outcome"] == "rejected",
                  "invalid compiler repair record")
            result = elaborate(attempt)
            check(result.returncode != 0 and row["expected_error"] in result.stdout,
                  f"{row['session_step']} no longer gives its original diagnostic")
            checked += 1
        check(checked == 4, "missing rejected RuleDesc proof")
    print(f"Reproduced {checked} rejected RuleDesc proofs in their pinned environment.")


if __name__ == "__main__":
    main()
