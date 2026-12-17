"""Curated links behind the derived critic, augmentation and program records.

Each entry names a chapter-index item, thesis lines and Lean declarations which are already proved.
`derived_records.py` copies the source text and statements from the named files, so this catalogue
holds only the judgement of what belongs together. An entry cites an author decision only by a path
into a batch ledger. `review_status.decision` decides whether that text is a decision, and all other
entries stay pending.
"""

P = "Thesis.PartitionTheory."
A = "Thesis.PartitionAlgorithms."

# `refutes` is a library theorem. `statement` and `proof` supply a check stated here instead.
# `repair` names the faithful declaration, and `bounded` marks a repair with only finite evidence.
CRITICS = [
    dict(id="nirc-diagonal-step", family="the-nirc", lines=[1001, 1009], flaw="boundary",
         claim="The two-term step C(n,m) = C(n−m,σ(m)) + C(n,m+1) holds for every positive m ≤ n, including m = n.",
         witness=dict(sigma="1", n=1, m=1, step=0, count=1), modules=["Thesis.IRC.Counting"],
         statement="theorem nirc_diagonal_step_false :\n"
                   "    ¬ ∀ σ : Nat → Nat, (∀ x, 0 < x → 0 < σ x) → ∀ n m, 0 < m → m ≤ n →\n"
                   "      Thesis.IRC.C σ n m = Thesis.IRC.C σ (n - m) (σ m) + Thesis.IRC.C σ n (m + 1)",
         proof="by\n  intro h\n  have bad := h (fun _ => 1) (by simp) 1 1 (by decide) (by decide)\n"
               "  rw [Thesis.IRC.C_diagonal _ 1 (by decide), Thesis.IRC.C_above _ (1 - 1) 1 (by decide),\n"
               "    Thesis.IRC.C_above _ 1 (1 + 1) (by decide)] at bad\n  omega",
         repair="Thesis.IRC.C_two_term",
         decision=("inventory/counting.json", ["targets", "the-nirc", "boundary_decision"])),
    dict(id="rational-quotient", family="example/multiplicative", lines=[764, 769], flaw="formula",
         claim="For every real γ ≥ 1, σ(x) = ⌈γx⌉ + [γ is an integer] admits exactly the compositions with γ·a_j < a_(j+1).",
         witness=dict(gamma="3/2", parts=[2, 3], printed_bound=3, strict_bound=4), modules=["Thesis.IRC.Basic"],
         statement="theorem rational_quotient_false :\n"
                   "    Thesis.IsIRC (fun x => (3 * x + 1) / 2) 5 [2, 3] ∧ ¬ 3 * 2 < 2 * 3 ∧\n"
                   "      ¬ Thesis.IsIRC (fun x => 3 * x / 2 + 1) 5 [2, 3]",
         proof="by simp [Thesis.IsIRC, Thesis.Adjacent]",
         reading="Use σ(x) = ⌊γx⌋ + 1. At γ = 3/2 the printed ceiling is (3x+1)/2 in natural division."),
    dict(id="gollnitz-gordon-singleton", family="example/gollnitz-gordon", lines=[652, 656], flaw="missing case",
         claim="For σ(x) = x + 2 + [x even], x is a feasible initial part of n exactly when 2x + 2 + [x even] ≤ n.",
         witness=dict(n=13, x=13, composition=[13]), modules=["Thesis.IRC.Basic"],
         statement="theorem gollnitz_gordon_singleton_false :\n"
                   "    Thesis.Feasible (fun x => x + 2 + (if x % 2 = 0 then 1 else 0)) 13 13 ∧\n"
                   "      ¬ 2 * 13 + 2 + (if 13 % 2 = 0 then 1 else 0) ≤ 13",
         proof="⟨(Thesis.feasible_general _ (by decide)).mpr (Or.inr rfl), by decide⟩",
         repair="Thesis.feasible_general"),
    dict(id="gollnitz-big-signs", family="tab-enumerative-dualities/gollnitz-big", lines=[1198, 1201], flaw="formula",
         claim="The table row counts C(n,3) − C(n,2) + C(n,4) for its restriction.",
         witness=dict(n=2, printed=-1, count=1), modules=["Thesis.IRC.IdentityTable"],
         statement="theorem gollnitz_big_signs_false :\n    Thesis.IdentityTable.printedGollnitzBig 2 = -1 ∧\n"
                   "      Thesis.IdentityTable.rhs .gollnitzBig 2 = 1",
         proof="⟨Thesis.IdentityTable.printed_witnesses.2.2.1, Thesis.IdentityTable.printed_witnesses.2.2.2⟩",
         repair="Thesis.IdentityTable.lhs", bounded="datasets/identity-table/evaluations.jsonl"),
    dict(id="lexicographic-bound", family="def-lexicographic-order", lines=[81, 88], flaw="definition",
         claim="The first differing index t of two compositions of n satisfies t < min(k, l).",
         witness=dict(a=[1, 1, 2], b=[1, 3], first_difference=2, minimum_length=2),
         modules=["Thesis.Generation.LexSucc"],
         statement="theorem lexicographic_bound_false :\n"
                   "    Thesis.IsIRC (fun _ => 1) 4 [1, 1, 2] ∧ Thesis.IsIRC (fun _ => 1) 4 [1, 3] ∧\n"
                   "      [1, 1, 2] < [1, 3] ∧\n"
                   "      ¬ ∃ t, 1 ≤ t ∧ t < min 3 2 ∧ [1, 1, 2].getD (t - 1) 0 < [1, 3].getD (t - 1) 0",
         proof="by\n  refine ⟨by simp [Thesis.IsIRC, Thesis.Adjacent], by simp [Thesis.IsIRC, Thesis.Adjacent],\n"
               "    by decide, ?_⟩\n  rintro ⟨t, low, high, differs⟩\n"
               "  obtain rfl : t = 1 := by omega\n  simp at differs",
         repair="Thesis.LexSucc.lt_iff_first_difference",
         decision=("inventory/lexmin.json", ["author_review", "order_convention"])),
    dict(id="greedy-without-monotonicity", family="the-lexmin", lines=[697, 705], flaw="near miss: dropped hypothesis",
         claim="The greedy recurrence gives the least composition for every positive restriction.",
         witness=dict(sigma="10 at 2 and 1 elsewhere", n=4, m=2, greedy=[4], minimum=[3, 1]),
         modules=["Thesis.Algorithms.LexMin"],
         statement="theorem greedy_without_monotonicity_false :\n"
                   "    ¬ ∀ σ : Nat → Nat, (∀ x, 0 < x → 0 < σ x) → ∀ n m, 0 < m → m ≤ n →\n"
                   "      Thesis.LexMin.IsMinimum σ n m (Thesis.LexMin.greedy σ n m)",
         proof="by\n  intro h\n"
               "  have least := (h (fun x => if x = 2 then 10 else 1) (by intro x _; split <;> omega)\n"
               "    4 2 (by decide) (by decide)).2 [3, 1]\n"
               "    (by simp [Thesis.IRC.Bounded, Thesis.IsIRC, Thesis.Adjacent])\n"
               "  simp [Thesis.LexMin.greedy] at least\n  exact absurd least (by decide)",
         repair="Thesis.LexMin.greedy_minimum"),
    dict(id="two-part-minimum-index", family="lem-nonterminal-lexmin-two-parts", lines=[1337, 1342], flaw="index",
         claim="Under the hypotheses of the lemma, M(m,m) = ⟨m, n−m⟩.",
         witness=dict(sigma="1", n=2, m=1, minimum=[1], printed=[1, 1]), modules=["Thesis.Generation.Terminal"],
         refutes="Thesis.Terminal.lexmin_two_parts_printed_false", repair="Thesis.Terminal.lexmin_two_parts"),
    dict(id="terminal-step-at-base", family="the-ntirc", lines=[1438, 1445], flaw="boundary",
         claim="The recursive case of the terminal recurrence may be applied where the base case holds.",
         witness=dict(sigma="1", n=2, m=1, count=1, step=2), modules=["Thesis.Generation.Terminal"],
         refutes="Thesis.Terminal.T_step_fails_at_base", repair="Thesis.Terminal.T_recurrence"),
    dict(id="half-terminal-at-one", family="def-terminal-compositions", lines=[1470, 1473], flaw="boundary",
         claim="Exactly half of the unrestricted compositions of every positive n are terminal.",
         witness=dict(sigma="1", n=1, terminal=1, compositions=1), modules=["Thesis.Algorithms.AccelGenCost"],
         refutes="Thesis.AccelGen.half_terminal_fails_at_one", repair="Thesis.AccelGen.half_terminal"),
    dict(id="announced-read-total", family="the-trs-alg-accel-gen", lines=[1485, 1488], flaw="constant factor",
         claim="AccelGen(n,m) makes exactly T(n,m) reads.",
         witness=dict(sigma="1", n=1, m=1, reads=2, terminal=1), modules=["Thesis.Algorithms.AccelGenCost"],
         refutes="Thesis.AccelGen.announced_reads_false", repair="Thesis.AccelGen.total_reads"),
    dict(id="nonterminal-suffix-bound", family="alg-accel-gen", lines=[1688, 1693], flaw="index",
         claim="The suffix which follows a_(k−1), a_k is M(a_(k−1)+a_k, a_(k−1)).",
         witness=dict(sigma="1", suffix=[1, 1], printed_next=[1, 1], next=[2]),
         modules=["Thesis.Algorithms.AccelGenCost"],
         refutes="Thesis.AccelGen.printed_suffix_is_input", repair="Thesis.Terminal.nonterminal_lexsucc"),
    dict(id="floor-direction", family="lem-mx-leq-n-implies-x-leq-n-over-m", lines=[1996, 1999], flaw="proof step",
         claim="n/m ≤ ⌊n/m⌋ for positive m and n.", witness=dict(n=1, m=2, quotient="1/2", floor=0),
         modules=["Thesis.PartitionTheory.Floor"],
         refutes=P + "printed_floor_step_false", repair=P + "floor_step"),
    dict(id="unit-tail-range", family="lem-ascending-tail-ones", lines=[2109, 2111], flaw="proof step",
         claim="A(n−x, x) = 1 whenever ⌊n/3⌋ < x < n.", witness=dict(n=3, x=2, value=0),
         modules=["Thesis.PartitionTheory.Terminal"],
         refutes=P + "printed_one_range_false", repair=P + "AFrom_sub_eq_one"),
    dict(id="unit-tail-value", family="lem-ascending-tail-ones", lines=[2129, 2134], flaw="proof step",
         claim="The left-hand sum of the lemma equals ⌊n/2⌋ − ⌊n/3⌋ − 1.", witness=dict(n=4, sum=1, printed=0),
         modules=["Thesis.PartitionTheory.Terminal"],
         refutes=P + "printed_tail_value_false", repair=P + "tail_left"),
    dict(id="separate-range-join", family="the-ntac", lines=[2196, 2208], flaw="proof step",
         claim="The sums over m..⌊n/3⌋ and ⌊n/3⌋+1..⌊n/2⌋ join to a sum over m..⌊n/2⌋ for every m ≤ ⌊n/2⌋.",
         witness=dict(n=8, m=4, separate=2, joined=1), modules=["Thesis.PartitionTheory.Terminal"],
         refutes=P + "separate_join_false", repair=P + "ntac"),
    dict(id="floor-sum-normalisation", family="the-ak-pn", lines=[1331, 1335], flaw="prose reading",
         claim="The sum of ⌊(a_(k−1)+a_k)/(a_(k−1)+1)⌋ over ascending compositions of n equals p(n).",
         witness=dict(n=2, sum=3, partitions=2), modules=["Thesis.PartitionTheory.PeripheralSum"],
         refutes=P + "prose_sum_false", repair=P + "ak_pn_simplified"),
    dict(id="accel-desc-singleton", family="alg-accel-desc", lines=[2586, 2590], flaw="domain",
         claim="AccelDesc halts for every n ≥ 1.",
         witness=dict(n=1, run="the spread loop leaves every finite array"),
         modules=["Thesis.PartitionAlgorithms.AccelDesc"],
         refutes="Thesis.AccelDesc.run_one", repair="Thesis.AccelDesc.correct"),
    dict(id="rec-desc-stale-leaf", family="alg-rec-desc", lines=[454, 471], flaw="listing",
         claim="The printed RecDesc listing visits only descending compositions.",
         witness=dict(n=6, visited=[3, 1, 2, 1], due=[3, 1, 1, 1]), modules=["Thesis.PartitionAlgorithms.RecDesc"],
         refutes="Thesis.RecDesc.printed_visits_wrong", repair="Thesis.RecDesc.repaired_correct"),
    # Wording and index corrections without a formal claim. The author's decision is the evidence.
    dict(id="penultimate-witness-index", family="lem-a_k-1-can-be-increased", lines=[606, 609], flaw="annotation",
         claim="The witness composition ends with the part a_(k−1) + a_(k+1).",
         repair="Thesis.LexSucc.penultimate_increase", modules=["Thesis.Generation.LexSucc"],
         decision=("inventory/lexsucc.json", ["author_review", "witness_correction"])),
    dict(id="invocation-cost-wording", family="the-rec-gen-cat", lines=[507, 509], flaw="annotation",
         claim="The cost of each invocation of RecGen is constant.",
         repair="Thesis.RecGen.constant_amortised", modules=["Thesis.Algorithms.RecGenCost"],
         decision=("inventory/recgen-cost.json", ["author_review", "invocation_cost"])),
]

AUGMENTATIONS = [
    dict(id="feasible-without-positivity", family="the-feasible-initial-parts", relation="generalization",
         note="The feasibility criterion holds for a restriction which may take the value zero. The reviewed theorem follows.",
         modules=["Thesis.IRC.Basic"], declarations=["Thesis.feasible_general", "Thesis.feasible_initial_parts"],
         statement="theorem feasible_from_general (σ : Nat → Nat) (_hσ : ∀ x, 0 < x → 0 < σ x)\n"
                   "    {n x : Nat} (_hn : 0 < n) (hx : 0 < x) :\n"
                   "    Thesis.Feasible σ n x ↔ x + σ x ≤ n ∨ x = n",
         proof="Thesis.feasible_general σ hx"),
    dict(id="partition-two-term", family="the-nirc", relation="specialization",
         note="At σ(x) = x the two-term recurrence counts partitions with smallest part at least m.",
         modules=["Thesis.PartitionAlgorithms.Enumeration"], declarations=["Thesis.IRC.C_two_term", A + "C_id"],
         statement="theorem partition_two_term {n m : Nat} (hm : 0 < m) (hmn : m < n) :\n"
                   "    Thesis.IRC.C id n m = Thesis.IRC.C id (n - m) m + Thesis.IRC.C id n (m + 1)",
         proof="Thesis.IRC.C_two_term id (fun _ h => h) n m hm hmn"),
    dict(id="unrestricted-half-terminal", family="the-ntirc", relation="specialization",
         note="At σ(x) = 1 the terminal recurrence gives exactly half of the compositions when m < n.",
         modules=["Thesis.Algorithms.AccelGenCost"],
         declarations=["Thesis.Terminal.T_step", "Thesis.AccelGen.half_terminal"]),
    dict(id="distinct-twelve", family="def-terminal-compositions", relation="worked instance",
         note="The thesis figure for partitions of 12 into distinct parts has 5 terminal and 10 nonterminal members.",
         modules=["Thesis.Generation.Terminal"],
         declarations=["Thesis.Terminal.mem_terminals_iff", "Thesis.Terminal.distinct_twelve_counts"]),
    dict(id="floor-sum-five", family="the-ak-pn", relation="worked instance",
         note="The seven floors in the figure for n = 5, with p(5) = 7.",
         modules=["Thesis.PartitionTheory.PeripheralSum"],
         declarations=[P + "ak_pn_simplified", P + "illustration_five"]),
    dict(id="rec-asc-from-rec-gen", family="alg-rec-asc", relation="specialization",
         note="RecAsc and RecGen at σ(x) = x have the same visits and invocation count.",
         modules=["Thesis.PartitionAlgorithms.RecAsc"],
         declarations=["Thesis.RecGen.exact_counts", "Thesis.RecAsc.agrees_with_recGen"]),
    dict(id="accel-asc-from-accel-gen", family="alg-accel-asc", relation="specialization",
         note="AccelAsc caches y between iterations. It has the visits and charged writes of AccelGen at σ(x) = x and half of its reads.",
         modules=["Thesis.PartitionAlgorithms.AccelAsc"],
         declarations=["Thesis.AccelGen.total_reads", "Thesis.AccelAsc.comparison"]),
    dict(id="ones-two-proofs", family="total-ones", relation="alternative proof",
         note="One proof adds a part 1 to each partition of n. The other counts occurrences along the descending enumeration.",
         modules=["Thesis.PartitionTheory.Growth", "Thesis.PartitionAlgorithms.Enumeration"],
         declarations=[P + "total_ones_printed", A + "ones_in_partitions"]),
    dict(id="nonterminal-count-two-proofs", family="cor-nnac", relation="alternative proof",
         note="One proof follows the thesis sums over ⌊n/3⌋ and ⌊n/2⌋. The other uses the Chapter 4 recurrence at σ(x) = x.",
         modules=["Thesis.PartitionTheory.Terminal", "Thesis.PartitionAlgorithms.Enumeration"],
         declarations=[P + "cor_nnac", A + "N_id"]),
]


def visits(call, order=1):
    """Describe a logged run. `expected_run` in derived_records.py interprets the order."""
    return dict(call=f"({call}).map (Listing.outputs ·.log)", order=order)


ACCEL = "(Array.replicate 7 9)"
PROGRAMS = [
    dict(family="alg-tabulate", modules=["Thesis.Algorithms.TabulateCost"], namespace="Thesis.Tabulate",
         implementation=["fill", "tabulate"], correctness=["tabulate_correct", "cell_outside"],
         cost=["exact_cost", "quadratic_bound"], domain="positive σ, every N",
         run=dict(call="(Tabulate.tabulate id 7).map fun t => t.toList.map fun row => row.toList.reverse", order=0)),
    dict(family="alg-rec-gen", modules=["Thesis.Algorithms.RecGenCost"], namespace="Thesis.RecGen",
         implementation=["program", "runArray", "visits", "trace"], correctness=["correct"],
         cost=["exact_counts", "constant_amortised"], domain="positive nondecreasing σ, 1 ≤ m ≤ n",
         run=dict(call="RecGen.visits id 7 1", order=1)),
    dict(family="alg-lexmin", modules=["Thesis.Algorithms.LexMin"], namespace="Thesis.LexMin",
         implementation=["loop", "run"], correctness=["correct"], cost=[],
         domain="positive nondecreasing σ, 1 ≤ m ≤ n", run=dict(call="(LexMin.run id 7 2).map ([·])", order=2)),
    dict(family="alg-rule-gen", modules=["Thesis.Algorithms.RuleGenCost"], namespace="Thesis.RuleGen",
         implementation=["seed", "fill", "advance", "trace", "visits", "logRun"], correctness=["correct"],
         cost=["reads_exact", "writes_exact"], domain="positive nondecreasing σ, 1 ≤ m ≤ n",
         run=dict(call="RuleGen.visits id 7 1", order=1)),
    dict(family="alg-lexmin'", modules=["Thesis.Algorithms.LexMinPrime"], namespace="Thesis.LexMinPrime",
         implementation=["descend", "listing", "run"], correctness=["correct", "return_line"], cost=["run_exact"],
         domain="positive nondecreasing σ, 1 ≤ m ≤ n",
         run=dict(call=f"(LexMinPrime.run id 7 2 {ACCEL}).map ([·.1.2])", order=2)),
    dict(family="alg-accel-gen", modules=["Thesis.Algorithms.AccelGenCost"], namespace="Thesis.AccelGen",
         implementation=["descend", "slide", "mainLoop", "listing", "run"], correctness=["correct"],
         cost=["total_reads", "total_writes"], domain="positive nondecreasing σ, 1 ≤ m ≤ n",
         run=visits(f"AccelGen.run id 7 1 {ACCEL}")),
    dict(family="alg-rec-asc", modules=["Thesis.PartitionAlgorithms.RecAsc"], namespace="Thesis.RecAsc",
         implementation=["recAsc", "whileLoop", "run"], correctness=["correct"],
         cost=["total_invocations", "constant_amortised"], domain="1 ≤ m ≤ n",
         run=visits(f"RecAsc.run 7 1 {ACCEL}")),
    dict(family="alg-rec-desc", modules=["Thesis.PartitionAlgorithms.RecDesc"], namespace="Thesis.RecDesc",
         implementation=["recDesc", "forLoop", "run"], correctness=["repaired_correct", "printed_visits_wrong"],
         cost=["total_invocations", "constant_amortised"], domain="n > 1",
         reading="Restore d_k ← 1 in both branches. The argument restoreLeaf = false gives the printed listing.",
         run=visits("RecDesc.run true 2 14 7 (#[9] ++ Array.replicate 7 1)", 3)),
    dict(family="alg-rule-desc", modules=["Thesis.PartitionAlgorithms.RuleDesc"], namespace="Thesis.RuleDesc",
         implementation=["scan", "fill", "mainLoop", "listing", "run"], correctness=["correct"],
         cost=["total_reads", "total_writes"], domain="n ≥ 1",
         reading="Both scan reads use index k. The printed listing has d_q, and q is never assigned.",
         run=visits(f"RuleDesc.run 7 {ACCEL}", -1)),
    dict(family="alg-accel-asc", modules=["Thesis.PartitionAlgorithms.AccelAsc"], namespace="Thesis.AccelAsc",
         implementation=["descend", "slide", "mainLoop", "listing", "run"], correctness=["correct"],
         cost=["total_reads", "total_writes"], domain="n ≥ 1", run=visits(f"AccelAsc.run 7 {ACCEL}")),
    dict(family="alg-accel-desc", modules=["Thesis.PartitionAlgorithms.AccelDesc"], namespace="Thesis.AccelDesc",
         implementation=["fillOnes", "spread", "finish", "step", "mainLoop", "listing", "run"],
         correctness=["correct"], cost=["total_reads", "total_writes"],
         domain="n ≥ 2. The printed requirement n ≥ 1 is refuted at n = 1.",
         run=visits(f"AccelDesc.run 7 {ACCEL}", -1)),
]
PILOT_PROGRAMS = {"alg-rule-asc": "published as ruleasc.program in the pilot split"}

# The evidence row behind each ledger's `fresh_attempt`, as (path, line, digest of the line). The
# ledger itself names only the target and prompt. No other row can inherit the recorded outcome.
BLIND_ATTEMPTS = {
    "lexmin": ("datasets/lexmin/evidence/authoring.jsonl", 1,
        "61221857bce44011dbf8adf276f9c75a0e75bff8d65cda635f957173b5f74cee"),
    "recgen-cost": ("datasets/recgen-cost/evidence/authoring.jsonl", 1,
        "00e0749e7f146dd4ade61d0be8013145261e015eb1eb2813d9564e025d2b2ca7"),
    "tabulate": ("datasets/tabulate/evidence/authoring.jsonl", 1,
        "478ddc464befcad1b9cb8daa21194825e180e3c12ae573f7bba45e1b3ff3b918"),
}
