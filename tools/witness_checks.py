"""Recompute the witness of every critic entry in Python, independently of the Lean library.

The refutation of a claim is a Lean theorem. These checks show that the recorded `witness` values
describe an actual failure of the claim, so an edited witness cannot pass unnoticed.
"""
from check_partition_algorithms import recdesc_printed
from check_rulegen_buffer import compositions
from numeric_items import run_listing
from pilot_snapshot import check

ONE, SAME = (lambda _: 1), (lambda x: x)


def rows(sigma, n, m=1):
    return list(compositions(n, m, sigma)) if n >= m > 0 else []


def count(sigma, n, m=1):
    return len(rows(sigma, n, m))


def terminal(sigma, n, m=1):
    return sum(len(a) == 1 or sigma(a[-2]) + sigma(sigma(a[-2])) <= a[-1] for a in rows(sigma, n, m))


def ascending(n, m):
    return count(SAME, n, m)


def admissible(sigma, parts):
    return all(sigma(x) <= y for x, y in zip(parts, parts[1:]))


def greedy(sigma, n, m):
    return [m, *greedy(sigma, n - m, sigma(m))] if m + sigma(m) <= n else [n]


def rational_quotient(w):
    numerator, denominator = map(int, w["gamma"].split("/"))
    a, b = w["parts"]
    printed = -(-numerator * a // denominator) + (numerator % denominator == 0)
    strict = numerator * a // denominator + 1
    return (printed, strict) == (w["printed_bound"], w["strict_bound"]) and printed <= b < strict \
        and not numerator * a < denominator * b


def gollnitz_gordon(w):
    sigma, x, n = (lambda a: a + 2 + (a % 2 == 0)), w["x"], w["n"]
    return w["composition"] in rows(sigma, n) and w["composition"][0] == x and not x + sigma(x) <= n


def gollnitz_big(w):
    def sigma(x):
        return x + 6 + (x % 6 in (0, 1, 3))
    n = w["n"]
    allowed = [a for a in rows(lambda x: x + 1, n) if all(x % 6 in (2, 4, 5) for x in a)]
    printed = count(sigma, n, 3) - count(sigma, n, 2) + count(sigma, n, 4)
    return (printed, len(allowed)) == (w["printed"], w["count"]) and printed != len(allowed)


def lexicographic(w):
    a, b = w["a"], w["b"]
    first = next(i for i, (x, y) in enumerate(zip(a, b), 1) if x != y)
    return sum(a) == sum(b) and (first, min(len(a), len(b))) == (w["first_difference"], w["minimum_length"]) \
        and not first < min(len(a), len(b))


def nonmonotone_greedy(w):
    def sigma(x):
        return 10 if x == 2 else 1
    n, m = w["n"], w["m"]
    return w["sigma"] == "10 at 2 and 1 elsewhere" and greedy(sigma, n, m) == w["greedy"] \
        and min(rows(sigma, n, m)) == w["minimum"] != w["greedy"]


def unit_tail(n, low, high):
    return sum(ascending(n - x, x) for x in range(low, high + 1))


def floor_sum(n):
    return sum((x + y) // (x + 1) for x, y in (([0] + a)[-2:] for a in rows(SAME, n)))


# The entries with sigma = 1 state it as a string, which `recompute` checks first.
CHECKS = {
    "nirc-diagonal-step": lambda w: (count(ONE, w["n"], w["m"]), count(ONE, w["n"] - w["m"], 1)
                                     + count(ONE, w["n"], w["m"] + 1)) == (w["count"], w["step"])
    and w["count"] != w["step"] and 0 < w["m"] <= w["n"],
    "rational-quotient": rational_quotient,
    "gollnitz-gordon-singleton": gollnitz_gordon,
    "gollnitz-big-signs": gollnitz_big,
    "lexicographic-bound": lexicographic,
    "greedy-without-monotonicity": nonmonotone_greedy,
    "two-part-minimum-index": lambda w: min(rows(ONE, w["m"], w["m"])) == w["minimum"] != w["printed"]
    == [w["m"], w["n"] - w["m"]],
    "terminal-step-at-base": lambda w: (terminal(ONE, w["n"], w["m"]), terminal(ONE, w["n"] - w["m"], 1)
                                        + terminal(ONE, w["n"], w["m"] + 1)) == (w["count"], w["step"])
    and w["count"] != w["step"],
    "half-terminal-at-one": lambda w: (terminal(ONE, w["n"]), count(ONE, w["n"])) == (w["terminal"], w["compositions"])
    and 2 * w["terminal"] != w["compositions"],
    "announced-read-total": lambda w: (run_listing(ONE, w["n"], w["m"], True)[1], terminal(ONE, w["n"], w["m"]))
    == (w["reads"], w["terminal"]) and w["reads"] != w["terminal"],
    "nonterminal-suffix-bound": lambda w: min(rows(ONE, sum(w["suffix"]), w["suffix"][0])) == w["printed_next"]
    != w["next"] == min(a for a in rows(ONE, sum(w["suffix"])) if a > w["suffix"]),
    "floor-direction": lambda w: w["quotient"] == f"{w['n']}/{w['m']}" and w["n"] // w["m"] == w["floor"]
    and w["n"] > w["m"] * w["floor"],
    "unit-tail-range": lambda w: w["n"] // 3 < w["x"] < w["n"]
    and ascending(w["n"] - w["x"], w["x"]) == w["value"] != 1,
    "unit-tail-value": lambda w: unit_tail(w["n"], w["n"] // 3 + 1, w["n"] // 2) == w["sum"]
    != w["printed"] == w["n"] // 2 - w["n"] // 3 - 1,
    "separate-range-join": lambda w: w["m"] <= w["n"] // 2 and unit_tail(w["n"], w["m"], w["n"] // 2) == w["joined"]
    != w["separate"] == unit_tail(w["n"], w["m"], w["n"] // 3) + unit_tail(w["n"], w["n"] // 3 + 1, w["n"] // 2),
    "floor-sum-normalisation": lambda w: (floor_sum(w["n"]), count(SAME, w["n"])) == (w["sum"], w["partitions"])
    and w["sum"] != w["partitions"],
    "rec-desc-stale-leaf": lambda w: (lambda printed, due: next((a, b) for a, b in zip(printed, due) if a != b))(
        recdesc_printed(w["n"]), sorted(a[::-1] for a in rows(SAME, w["n"]))) == (w["visited"], w["due"]),
}
# AccelDesc(1) never halts within any array. A finite run cannot show that, and the refuting theorem states it.
STATED_IN_LEAN = {"accel-desc-singleton"}


def recompute(entry):
    """Return how the witness was confirmed, or None for an entry without one."""
    name, witness = entry["id"], entry.get("witness")
    if witness is None:
        return None
    if name in STATED_IN_LEAN:
        check("refutes" in entry, f"{name}: no theorem states the witness")
        return "stated by the refuting theorem"
    check(name in CHECKS, f"{name}: the witness has no check")
    check(witness.get("sigma", "1") == "1" or name == "greedy-without-monotonicity", f"{name}: unknown sigma")
    try:
        valid = CHECKS[name](witness)
    except (KeyError, TypeError, ValueError, IndexError, StopIteration):
        valid = False
    check(valid, f"{name}: the witness does not refute the claim")
    return "recomputed in Python"
