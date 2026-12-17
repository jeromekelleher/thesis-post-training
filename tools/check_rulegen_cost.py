"""Check every charged operand against successive independently enumerated compositions."""
import json
import subprocess

from check_rulegen_buffer import compositions
from pilot_snapshot import LEAN, check


def main():
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                             "CheckRuleGenCost.lean"], cwd=LEAN, capture_output=True,
                            text=True, timeout=240)
    check(result.returncode == 0, result.stderr + result.stdout[:2000])
    rows = iter(map(json.loads, result.stdout.splitlines()))
    visits = runs = 0
    for name, sigma, limit in [("all", lambda _: 1, 10), ("ascending", lambda x: x, 25),
                               ("distinct", lambda x: x + 1, 25)]:
        for n in range(1, limit + 1):
            for m in range(1, n + 1):
                runs += 1
                previous = [m - 1, n - m + 1]
                for parts in compositions(n, m, sigma):
                    start = len(previous) - 2
                    inner = [[i, parts[i]] for i in range(start, len(parts) - 1)]
                    expected = [name, n, m, [start + 1, previous[-1]], [start, previous[-2]],
                                inner, [len(parts) - 1, parts[-1]], parts]
                    actual = next(rows, None)
                    check(actual == expected, f"operand mismatch: {actual} != {expected}")
                    previous = parts
                    visits += 1
    check(next(rows, None) is None, "unexpected trailing visits")
    print(f"All operand logs matched across {runs} runs and {visits} visits.")


if __name__ == "__main__":
    main()
