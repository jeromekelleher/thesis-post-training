"""Replay the finite identity table and compare it to a coin-change calculation."""
import argparse
import json
import subprocess

from pilot_snapshot import LEAN, ROOT, check

# Each tuple specifies allowed part residues, whether a part may occur only
# once, and the upper end of the positive totals checked for this source row.
ROWS = [
    ("distinct", 2, {1}, False, 25),
    ("rogers-ramanujan-1", 5, {1, 4}, False, 25),
    ("rogers-ramanujan-2", 5, {2, 3}, False, 25),
    ("even-no-repeat", 4, {1, 2, 3}, False, 25),
    ("odd-no-repeat", 4, {0, 1, 3}, False, 25),
    ("gollnitz-gordon-1", 8, {1, 4, 7}, False, 25),
    ("gollnitz-gordon-2", 8, {3, 4, 5}, False, 25),
    ("gollnitz-1", 4, {0, 1, 2}, True, 25),
    ("gollnitz-2", 4, {0, 2, 3}, True, 25),
    ("schur-1", 6, {1, 5}, False, 25),
    ("schur-2", 3, {1, 2}, True, 25),
    ("alladi", 2, {1}, True, 45),
    ("gollnitz-big", 6, {2, 4, 5}, True, 45),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true")
    args = parser.parse_args()
    subprocess.run(["lake", "build", "Thesis.IRC.IdentityTable"], cwd=LEAN, check=True)
    run = subprocess.run(["lake", "env", "lean", "--run", "CheckIdentityTable.lean"],
                         cwd=LEAN, check=True, text=True, capture_output=True)
    outputs = iter(map(json.loads, run.stdout.splitlines()))
    pilot = json.loads((ROOT / "inventory/results.json").read_text())
    splits = {r["id"]: r["split"] for r in pilot["results"]}
    records = []
    for index, (name, modulus, allowed, distinct, limit) in enumerate(ROWS, 1):
        counts = [1] + [0] * limit
        for part in range(1, limit + 1):
            if part % modulus not in allowed:
                continue
            totals = range(limit, part - 1, -1) if distinct else range(part, limit + 1)
            for n in totals:
                counts[n] += counts[n - part]
        for n in range(1, limit + 1):
            check(next(outputs, None) == [index, n, counts[n]], f"{name} at n={n}")
        family = f"tab-enumerative-dualities/{name}"
        records.append(dict(family=family, kind="bounded evaluation",
                            split=splits.get(family, "counting-development"), first_n=1, last_n=limit,
                            source_revision="702ccf5c40e862bd862f6e86bfa2a4d9200473c3",
                            counts=counts[1:]))
    check(next(outputs, None) is None, "unexpected trailing evaluator output")
    path = ROOT / "datasets/identity-table/evaluations.jsonl"
    data = "".join(json.dumps(r) + "\n" for r in records)
    if args.export:
        path.write_text(data)
    else:
        check(path.read_text() == data, "finite table values differ from saved evaluations")
    print(f"{len(records)} rows and {sum(r['last_n'] for r in records)} positive totals checked.")


if __name__ == "__main__":
    main()
