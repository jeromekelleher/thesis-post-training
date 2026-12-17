"""Export or verify the numeric RL items in datasets/numeric.

Python enumerates the admissible compositions and runs a transcription of each listing to obtain
an answer. Lean evaluates the verified counter or logged run for the same parameters, and proves a
closed theorem about the mathematical quantity, using only the standard axioms.
"""
import argparse
import json
import re
from collections import Counter

from check_rulegen_buffer import compositions
from derived_library import (BULK_TIMEOUT, check_pins, committed_inputs, library, output_problems, pin, pinned_file,
                             publish)
from pilot_snapshot import ROOT, check
from split_registry import CHAPTERS, check_exposure, family_splits, library_families, split_of
from validate_datasets import check_proof, records

DATA = ROOT / "datasets/numeric"
MODULES = ["Thesis.Algorithms.AccelGenCost"]
OUTPUT, MANIFEST = DATA / "items.jsonl", DATA / "manifest.json"
MAX_RESPONSE = 100  # characters, far beyond any answer and below Python's limit for converting digits
# The identity table publishes the counts of its rows. Most rows end here, and `build` checks the longer ones.
TABLE = ROOT / "datasets/identity-table/evaluations.jsonl"
TABLE_LIMIT = 25

# The library enumerates by well-founded recursion on a pair, which the kernel does not unfold. The
# proofs evaluate the same recursion on a step bound instead, after showing that the two agree.
LISTED = """\
def listed (σ : Nat → Nat) : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | steps + 1, n, m =>
    if 0 < m ∧ m < n then
      (listed σ steps (n - m) (σ m)).map (m :: ·) ++ listed σ steps n (m + 1)
    else if 0 < m ∧ m = n then [[n]]
    else []

theorem listed_eq (σ : Nat → Nat) :
    ∀ steps n m, n + (n - m) < steps → listed σ steps n m = IRC.ircs σ n m
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | steps + 1, n, m, h => by
    rw [listed, IRC.ircs]
    by_cases c : 0 < m ∧ m < n
    · rw [ite_eq_left c, dite_eq_left c, listed_eq σ steps (n - m) (σ m) (by omega),
        listed_eq σ steps n (m + 1) (by omega)]
    · rw [ite_eq_right c, dite_eq_right c]
"""


def offset(d):
    return dict(form="offset", d=d)


def indicator(d, modulus, *residues):
    return dict(form="offset_indicator", d=d, modulus=modulus, residues=list(residues))


def multiple(r):
    return dict(form="multiple", r=r)


def rational(numerator, denominator):
    return dict(form="rational_floor", numerator=numerator, denominator=denominator)


# Each restriction belongs to the thesis example or table row which introduces it. Siblings share
# its split, and `exposes` lists the source families of the question which have another one. The
# points are (n, m), and each one carries a single question.
RESTRICTIONS = [
    (offset(0), "example/unrestricted-partitions", [(26, 5), (30, 6), (34, 4)]),
    (offset(1), "example/distinct-parts", [(27, 2), (30, 4), (35, 3)]),
    (offset(2), "example/rogers-ramanujan", [(28, 1), (33, 3), (38, 2)]),
    (offset(3), "def-interpart-restriction", [(29, 7), (36, 2), (41, 4)]),
    (offset(5), "def-interpart-restriction", [(31, 1), (40, 2), (47, 3)]),
    (indicator(0, 2, 0), "tab-enumerative-dualities/even-no-repeat", [(26, 4), (29, 3), (33, 6)]),
    (indicator(0, 2, 1), "tab-enumerative-dualities/odd-no-repeat", [(27, 4), (31, 6), (32, 5)]),
    (indicator(2, 2, 0), "tab-enumerative-dualities/gollnitz-gordon-1", [(28, 2), (34, 1), (39, 1)]),
    (indicator(2, 2, 1), "tab-enumerative-dualities/gollnitz-1", [(30, 1), (35, 2), (37, 3)]),
    (indicator(3, 3, 0), "tab-enumerative-dualities/schur-1", [(32, 1), (37, 2), (43, 5)]),
    (indicator(6, 2, 0), "tab-enumerative-dualities/alladi", [(36, 1), (44, 2), (52, 4)]),
    (indicator(6, 6, 0, 1, 3), "tab-enumerative-dualities/gollnitz-big", [(38, 2), (46, 1), (55, 3)]),
    (multiple(2), "example/multiplicative", [(34, 1), (45, 1), (60, 5)]),
    (multiple(3), "example/multiplicative", [(40, 1), (58, 2), (75, 4)]),
    (multiple(4), "example/multiplicative", [(48, 1), (66, 2), (84, 3)]),
    (rational(4, 3), "example/multiplicative", [(28, 2), (33, 1), (42, 4)]),
    (rational(3, 2), "example/multiplicative", [(31, 1), (37, 2), (46, 5)]),
    (rational(2, 1), "example/multiplicative", [(36, 1), (49, 2), (63, 4)]),
    (rational(7, 3), "example/multiplicative", [(39, 1), (53, 2), (68, 3)]),
    (rational(5, 2), "example/multiplicative", [(41, 2), (54, 1), (72, 5)]),
]


def evaluate(spec, x):
    if spec["form"] == "offset":
        return x + spec["d"]
    if spec["form"] == "offset_indicator":
        return x + spec["d"] + (x % spec["modulus"] in spec["residues"])
    if spec["form"] == "multiple":
        return spec["r"] * x
    check(spec["form"] == "rational_floor", f"unknown restriction {spec}")
    return spec["numerator"] * x // spec["denominator"] + 1


def lean_restriction(spec):
    if spec["form"] == "offset":
        return f"(fun x => x + {spec['d']})"
    if spec["form"] == "offset_indicator":
        cases = " ∨ ".join(f"x % {spec['modulus']} = {r}" for r in spec["residues"])
        return f"(fun x => x + {spec['d']} + (if {cases} then 1 else 0))"
    if spec["form"] == "multiple":
        return f"(fun x => {spec['r']} * x)"
    return f"(fun x => {spec['numerator']} * x / {spec['denominator']} + 1)"


def text_restriction(spec):
    if spec["form"] == "offset":
        return f"σ(x) = x + {spec['d']}" if spec["d"] else "σ(x) = x"
    if spec["form"] == "offset_indicator":
        residues = " or ".join(map(str, spec["residues"]))
        return (f"σ(x) = x + {spec['d']} + [x mod {spec['modulus']} is {residues}], where [P] is 1 when "
                "P holds and 0 otherwise")
    if spec["form"] == "multiple":
        return f"σ(x) = {spec['r']}x"
    return f"σ(x) = ⌊{spec['numerator']}x/{spec['denominator']}⌋ + 1"


def run_listing(sigma, n, m, accelerated):
    """Execute RuleGen or AccelGen. Reads exclude nothing and writes exclude the two seed cells."""
    cells = [None, m - 1, n - m + 1] + [None] * n
    visits, reads, writes, k = [], 0, 0, 2
    while k != 1:
        y, k = cells[k] - 1, k - 1
        x = cells[k] + 1
        reads += 2
        while sigma(x) + (sigma(sigma(x)) if accelerated else 0) <= y:
            cells[k] = x
            writes += 1
            x = sigma(x)
            y -= x
            k += 1
        while accelerated and sigma(x) <= y:
            cells[k], cells[k + 1] = x, y
            writes += 2
            visits.append(cells[1:k + 2])
            x, y = x + 1, y - 1
        cells[k] = x + y
        writes += 1
        visits.append(cells[1:k + 1])
    return visits, reads, writes


def answers(spec, n, m):
    def sigma(x):
        return evaluate(spec, x)
    rows = list(compositions(n, m, sigma))
    result = dict(compositions=len(rows), minimum_parts=len(min(rows)),
                  terminal=sum(len(r) == 1 or sigma(r[-2]) + sigma(sigma(r[-2])) <= r[-1] for r in rows))
    for name, accelerated in (("rulegen", False), ("accelgen", True)):
        visits, reads, writes = run_listing(sigma, n, m, accelerated)
        check(visits == rows, f"{name} transcription visits differ for {spec}, n={n}, m={m}")
        result |= {f"{name}_reads": reads, f"{name}_writes": writes}
    return result


SET = ("Let S be the set of finite sequences of positive integers a_1, ..., a_k with k ≥ 1 and sum {n}, "
       "where a_1 ≥ {m} and a_(j+1) ≥ σ(a_j) for 1 ≤ j < k. Here {sigma}.")
LISTING = ("Run the following listing with n = {n} and m = {m}, where \\interrf is the function {sigma}.\n\n"
           "{listing}\n\n{question}")
READS = "Each assignment whose right side uses an array entry a_j makes one read. How many reads occur?"
WRITES = ("Each assignment to an array entry makes one write. How many writes occur, leaving out the two "
          "assignments to a_1 and a_2 before the main loop?")

# quantity: (source items, question, evaluator, claim, proof). The proofs may use the local facts
# pos and mono, and the enumeration in LISTED. Evaluators return an option so that a fault is never
# mistaken for a number.
EVALUATE = "← listed_eq {s} (2 * {n}) {n} {m} (by decide)]; decide +kernel"
COUNT = "by rw [← IRC.counter_eq_C {s} pos {n} {m} (by decide), ← IRC.length_ircs, " + EVALUATE
TERMINAL = "by rw [Terminal.T_eq_length {s} pos {n} {m} (by decide), Terminal.terminals, " + EVALUATE
HYPOTHESES = "(n := {n}) (m := {m}) {s} pos mono (by decide) (by decide)"
ACCEL = "AccelGen.run {s} {n} {m} (Array.replicate {n} 0)"
QUANTITIES = {
    "compositions": (
        ["def-nirc", "the-nirc"], SET + " How many sequences are in S?",
        "some (IRC.counter {s} {n} {m})", "IRC.C {s} {n} {m} = {v}", COUNT),
    "terminal": (
        ["def-terminal-compositions", "the-ntirc"],
        SET + " How many sequences in S have k = 1 or satisfy σ(a_(k-1)) + σ(σ(a_(k-1))) ≤ a_k?",
        "some (Terminal.terminals {s} {n} {m}).length", "Terminal.T {s} {n} {m} = {v}", TERMINAL),
    "minimum_parts": (
        ["def-lexmin", "the-lexmin"],
        SET + " How many parts does the lexicographically least sequence in S have?",
        "(LexMin.run {s} {n} {m}).map List.length",
        "∃ l, LexMin.IsMinimum {s} {n} {m} l ∧ l.length = {v}",
        "⟨_, LexMin.greedy_minimum {s} pos mono {n} {m} (by decide) (by decide), by decide +kernel⟩"),
    "rulegen_reads": (
        ["alg-rule-gen", "the-trs-alg-rule-gen"], (LISTING, READS),
        "RuleGen.measured {s} {n} {m} {f} (·.count .read)",
        "RuleGen.measured {s} {n} {m} (IRC.C {s} {n} {m} - 1) (·.count .read) = some {v}",
        "by rw [RuleGen.reads_exact " + HYPOTHESES + ", show IRC.C {s} {n} {m} = {c} from "
        + COUNT + "]"),
    "rulegen_writes": (
        ["alg-rule-gen", "the-tws-alg-rule-gen"], (LISTING, WRITES),
        "RuleGen.measured {s} {n} {m} {f} RuleGen.loopWrites",
        "RuleGen.measured {s} {n} {m} (IRC.C {s} {n} {m} - 1) RuleGen.loopWrites = some {v}",
        "by rw [RuleGen.writes_exact " + HYPOTHESES + ", show IRC.C {s} {n} {m} = {c} from "
        + COUNT + "]"),
    "accelgen_reads": (
        ["alg-accel-gen", "the-trs-alg-accel-gen"], (LISTING, READS),
        "(" + ACCEL + ").map (Listing.reads ·.log)",
        "∃ final, " + ACCEL + " = some final ∧ Listing.reads final.log = {v}",
        "by\n  obtain ⟨final, run, reads⟩ := AccelGen.total_reads " + HYPOTHESES + "\n"
        "    (Array.replicate {n} 0) (by simp)\n"
        "  rw [show Terminal.T {s} {n} {m} = {t} from " + TERMINAL + "] at reads\n  exact ⟨final, run, reads⟩"),
    "accelgen_writes": (
        ["alg-accel-gen", "the-tws-alg-accel-gen"], (LISTING, WRITES),
        "(" + ACCEL + ").map (Listing.chargedWrites ·.log)",
        "∃ final, " + ACCEL + " = some final ∧ Listing.chargedWrites final.log = {v}",
        "by\n  obtain ⟨final, run, charged, _⟩ := AccelGen.total_writes " + HYPOTHESES + "\n"
        "    (Array.replicate {n} 0) (by simp)\n"
        "  rw [show IRC.C {s} {n} {m} = {c} from " + COUNT + "] at charged\n  exact ⟨final, run, charged⟩"),
}


def source_text(item, revision):
    lo, hi = item["lines"]
    return "\n".join(pinned_file(revision, item["file"]).split("\n")[lo - 1:hi])


def printed_listing(item, revision):
    """The printed listing without its cross-reference labels, which name lines and not operations."""
    text = re.sub(r"[ \t]*\\label\{[^}]*\}", "", source_text(item, revision))
    return "\n".join(line.rstrip() for line in text.splitlines() if line.strip())


def build(pins):
    chapters = json.loads(CHAPTERS.read_text())
    items, revision = {i["id"]: i for i in chapters["items"]}, chapters["source_revision"]
    splits = family_splits(ignore=DATA)
    rows, names, seen = [], list(QUANTITIES), {}
    table_counts = {(row["family"], n): count for row in records(TABLE)
                    for n, count in enumerate(row["counts"], row["first_n"])}
    library_shows = library_families(pins["formal_revision"], tuple(MODULES))
    for index, (spec, family, points) in enumerate(RESTRICTIONS):
        for position, (n, m) in enumerate(points):
            # Seven questions rotate over the points, so no point reveals a sibling's answer.
            quantity = names[(3 * index + position) % len(names)]
            check(n > TABLE_LIMIT and 1 <= m < n, f"choose an unpublished, nontrivial point: {(spec, n, m)}")
            # RuleAsc is RuleGen at σ(x) = x, and its write total is a pilot result.
            check(spec != offset(0) or not quantity.endswith("_writes"), "item restates a pilot answer")
            table = tuple(evaluate(spec, x) for x in range(1, n + 1)), n, m
            check(table not in seen, f"{spec} and {seen.get(table)} pose the same question")
            seen[table] = spec
            found = answers(spec, n, m)
            check(table_counts.get((family, n)) not in (found["compositions"], found[quantity]),
                  f"the identity table publishes the count behind {(spec, n, m)}")
            sources, question, evaluator, claim, proof = QUANTITIES[quantity]
            names_ = dict(n=n, m=m, sigma=text_restriction(spec))
            if isinstance(question, tuple):
                names_ |= dict(listing=printed_listing(items[sources[0]], revision), question=question[1])
                question = question[0]
            lean = dict(s=lean_restriction(spec), n=n, m=m, v=found[quantity], c=found["compositions"],
                        t=found["terminal"], f=found["compositions"] - 1)
            split = split_of(family, splits, str(spec))
            # The scorer alone imports the library. That must not reveal a held-out family either.
            scorer_exposes = check_exposure(split, library_shows, splits, f"numeric verifier for {family}")
            tag = "-".join(str(v) if not isinstance(v, list) else "".join(map(str, v)) for v in spec.values())
            rows.append(dict(
                id=f"numeric/{tag}/{n}-{m}/{quantity}", kind="numeric", family=family,
                split=split, exposure="public-development",
                exposes=check_exposure(split, sources, splits, f"numeric item for {family}"),
                source_revision=revision, formal_revision=pins["formal_revision"],
                sources=[dict(id=i, path=items[i]["file"], lines=items[i]["lines"]) for i in [family, *sources]],
                restriction=spec, n=n, m=m, quantity=quantity,
                prompt=question.format(**names_) + " Answer with one integer.", answer=found[quantity],
                verifier=dict(imports=MODULES, exposes=scorer_exposes, open="Thesis", evaluate=evaluator.format(**lean),
                              restriction=lean["s"], claim=claim.format(**lean), proof=proof.format(**lean))))
    check(all(row["answer"] > 1 for row in rows), "an item has a degenerate answer")
    return rows


def local_facts(verifier):
    """The facts about the restriction which the proof uses. Lean reports unused ones and unused tactics."""
    s, cases = verifier["restriction"], "split <;> split <;> " if "if " in verifier["restriction"] else ""
    facts = [("pos", f"∀ x, 0 < x → 0 < {s} x", "intro x hx; dsimp only; omega"),
             ("mono", f"∀ a b, 0 < a → a ≤ b → {s} a ≤ {s} b", f"intro a b ha hab; dsimp only; {cases}omega")]
    return [f"  have {name} : {claim} := (by {proof})" for name, claim, proof in facts
            if re.search(rf"\b{name}\b", verifier["proof"]) is not None]


def lean_source(rows):
    """One module with a closed theorem and an evaluation per item."""
    lines = [*(f"import {module}" for module in MODULES), "", "open Thesis", "", LISTED]
    for index, row in enumerate(rows):
        v = row["verifier"]
        lines += [f"theorem item_{index} : {v['claim']} :=",
                  *local_facts(v),
                  "  " + v["proof"].replace("\n", "\n  "),
                  f"#eval IO.println (reprStr ({index}, ({v['evaluate']} : Option Nat)))", ""]
    return "\n".join(lines)


def verify(rows):
    """Check the theorems, their axioms and the evaluated answers against the active library."""
    output = check_proof(lean_source(rows), *(f"item_{i}" for i in range(len(rows))), timeout=BULK_TIMEOUT)
    evaluated = dict(re.findall(r"^\((\d+), (.*)\)$", output, re.M))
    for index, row in enumerate(rows):
        check(evaluated.get(str(index)) == f"some {row['answer']}",
              f"{row['id']}: Lean evaluated {evaluated.get(str(index))}, recorded {row['answer']}")


def reward(row, response):
    """Score a response which consists of one decimal integer."""
    text = response.strip()
    if len(text) > MAX_RESPONSE or re.fullmatch(r"\d+", text, re.ASCII) is None:
        return 0.0
    return float(int(text) == row["answer"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true", help="regenerate the items after verifying them in Lean")
    args = parser.parse_args()
    if args.export:
        revision = committed_inputs()
        pins = pin(MODULES) | dict(inputs_revision=revision)
    else:
        check(MANIFEST.is_file(), f"missing {MANIFEST.relative_to(ROOT)}; export the items first")
        pins = json.loads(MANIFEST.read_text())
        check_pins(pins, MODULES)
    rows, problems = build(pins), []
    if not args.export:
        problems = output_problems(MANIFEST, pins, [OUTPUT])
        if OUTPUT.is_file() and records(OUTPUT) != rows:
            problems.append("items differ from independent enumeration; export them again")
        for problem in problems:
            print(f"FAILED {problem}", flush=True)
    with library(pins):
        verify(rows)
    check(not problems, f"the Lean checks passed, but {len(problems)} file checks failed: {problems}")
    if args.export:
        check(committed_inputs() == revision, "the inputs changed during the export")
        publish(MANIFEST, pins, {OUTPUT: "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows)})
    kinds = Counter(row["quantity"] for row in rows)
    print(f"{len(rows)} numeric items matched enumeration, Lean evaluation and a checked theorem: {dict(kinds)}")


if __name__ == "__main__":
    main()
