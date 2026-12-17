"""Compare Chapter 5 listing runs against independent partitions, events and line counts."""
import json
import subprocess

from check_rulegen_buffer import compositions
from pilot_snapshot import LEAN, check


def recdesc_printed(n):
    cells = [1] * (n + 1)
    visits = []

    def visit(total, first, k):
        cells[k] = first
        if total == first or first == 1:
            visits.append(cells[1:k + 1 + total - first])
        else:
            for x in range(1, min(first, total - first) + 1):
                visit(total - first, x, k + 1)
            cells[k] = 1

    visit(2 * n, n, 0)
    return visits


def check_runs(rows, limit):
    # Coefficients of the product of 1 / (1 - x^k), independent of visit enumeration.
    sizes = [1] + [0] * limit
    for k in range(1, limit + 1):
        for n in range(k, limit + 1):
            sizes[n] += sizes[n - k]

    seen = 0
    for n in range(1, limit + 1):
        ascending = list(compositions(n, 1, lambda x: x))
        descending = sorted((parts[::-1] for parts in ascending), reverse=True)
        p = sizes[n]
        check(ascending == sorted(ascending) and len(ascending) == p, f"enumeration at {n}")
        w = sizes[n - 2] if n >= 2 else 0
        t = p - w
        cumulative = sum(sizes[1:n + 1])
        calls = p + sizes[n - 1] if n > 1 else 1
        terminal = [a for a in ascending if len(a) == 1 or 2*a[-2] <= a[-1]]
        other = [a for a in ascending if len(a) > 1 and 2*a[-2] > a[-1]]
        check(len({tuple(a) for a in ascending}) == p and
              all(sum(a) == n and a == sorted(a) and min(a) > 0 for a in ascending),
              f"partition membership and uniqueness at {n}")
        printed = recdesc_printed(n)
        if n <= 5:
            check(printed == descending[::-1], f"printed small RecDesc({n})")
        if n == 6:
            witness = descending[::-1]
            witness[witness.index([3, 1, 1, 1])] = [3, 1, 2, 1]
            check(printed == witness, "RecDesc witness and all ten unaffected visits")

        def compare(name, parts, reads, writes, charged, frequencies, visits):
            row = next(rows)
            check((row['name'], row['n']) == (name, n), f"missing {name}({n})")
            check(row['parts'] == parts and row['visits'] == visits, f"{name}({n}) visits")
            check((row['reads'], row['writes'], row['charged']) == (reads, writes, charged),
                  f"{name}({n}) read/write totals")
            check(row['frequencies'] == frequencies, f"{name}({n}) line frequencies")

        compare('RecAsc', ascending, 0, 2*p-1, 2*p-1, [p], [])
        compare('RecDescPrinted', printed, 0, 2*calls-p, 2*calls-p, [calls], [])
        compare('RecDescRepaired', descending[::-1], 0, 2*calls, 2*calls, [calls], [])
        compare('RuleDesc', descending, cumulative-n, cumulative, cumulative-1,
                [1-n+cumulative-p, cumulative-p], [])
        compare('AccelAsc', ascending, t, 2*p, 2*p-1, [t, t-1, w, t], [other, terminal])
        if n == 1:
            check(next(rows) == {'name': 'AccelDesc', 'n': 1, 'faultSizes': [1, 2, 6]},
                  "missing singleton fault checks")
        else:
            # Each general step spreads full copies of the decreased rightmost non-one,
            # then advances once more if its remainder exceeds one.
            full = extra = 0
            for a in descending[:-1]:
                q = max(i for i, part in enumerate(a) if part > 1)
                if a[q] > 2:
                    copies, rem = divmod(len(a) - q, a[q] - 1)
                    full += copies
                    extra += rem > 1
            compare('AccelDesc', descending, 2*p-w-2, p+w+n-2, p+w-2,
                    [w, full, extra, p-1], [[descending[0]], descending[1:]])
        seen += (5 + (n > 1)) * p
    check(next(rows, None) is None, "unexpected trailing executions")
    print(f"{seen} visits with independent access and line counts through n={limit}.")


def main():
    subprocess.run(["lake", "build", "Thesis"], cwd=LEAN, check=True)
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                             "CheckPartitionAlgorithms.lean"], cwd=LEAN, text=True,
                            capture_output=True, timeout=600)
    check(result.returncode == 0, result.stderr + result.stdout[:1000])
    check_runs(iter(map(json.loads, result.stdout.splitlines())), 25)


if __name__ == "__main__":
    main()
