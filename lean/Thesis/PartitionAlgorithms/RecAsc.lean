module

public import Thesis.Algorithms.RecGenCost
public import Thesis.PartitionAlgorithms.Enumeration
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# RecAsc (Chapter 5)

Source: `thesis/gap/gap.tex`.

| Source | Lines | Declarations |
|---|---|---|
| `alg-rec-asc` | 285–299 | `recAsc`, `whileLoop`, `run` |
| correctness | 252–263 | `run_exact`, `correct` |
| `the-ti-alg-rec-asc` | 336–346 | `total_invocations` |
| `cor-ai-alg-rec-asc` | 361–368 | `average_invocations` |
| `cor-alg-rec-asc-cat` | 378–387 | `constant_amortised` |
| exact line frequencies | 285–299 | `Frequencies`, `run_exact` |
| derivation from RecGen | 245–250 | `agrees_with_recGen` |

Listing line numbers: 1 `x ← m`, 2 while `2x ≤ n`, 3 `a_k ← x`, 4 RecAsc(n - x, x, k + 1),
5 `x ← x + 1`, 6 end while, 7 `a_k ← n`, 8 visit `a_1 … a_k`.

Line 1 is the first statement of the body and lies outside the loop, so it runs exactly once in
every invocation. The number of invocations is therefore the frequency of line 1 in the log.

Cost model. The log has one entry for every cell write, loop test, local assignment and visit.
The arithmetic (2x, n - x, x + 1, k + 1) and the passing of arguments are not logged. A bounded
number of these steps accompanies each logged entry, so they change the totals by at most a
constant factor. A visit is one entry, whatever the length of the composition: printing all the
parts is not covered.

Errata.

* Lines 322–325 and 382–386 take the cost of one invocation, without its recursive calls, to be
  constant. The outermost invocation RecAsc(n, 1, 1) runs its loop ⌊n/2⌋ times, so this is
  false. Each iteration makes one recursive call, and charging the iteration to that call gives
  a bounded cost per invocation. `constant_amortised` counts the whole log and needs neither
  the assumption nor the charging argument.
* Line 342 says that RecAsc(n, m, 1) visits all p(n) compositions. This needs m = 1. For
  example, RecAsc(4, 2, 1) visits only 22 and 4, while p(4) = 5 (`first_part_matters`).
-/

namespace Thesis.RecAsc

open Thesis.IRC Thesis.Listing Thesis.PartitionAlgorithms

mutual

/-- One invocation of the listing. -/
def recAsc (n m k : Nat) : Machine Unit := do
  let x ← assign 1 m
  whileLoop n x k
partial_fixpoint

/-- Lines 2–8 of an invocation whose local variable holds x. -/
def whileLoop (n x k : Nat) : Machine Unit := do
  if ← test 2 (2 * x ≤ n) then
    writeCell 3 k x
    recAsc (← minus n x) x (k + 1)
    let x ← assign 5 (x + 1)
    whileLoop n x k
  else
    writeCell 7 k n
    let _ ← output 8 k
partial_fixpoint

end

/-- Run RecAsc(n, m, 1) on an array with arbitrary initial contents. -/
def run (n m : Nat) (cells : Array Nat) : Option Memory :=
  (recAsc n m 1 ⟨cells, []⟩).map (·.2)

/-- Relations between the line frequencies from line 2 to the end of an invocation,
including all the invocations below it. -/
structure LoopCounts (ops : List Op) : Prop where
  calls : freq ops 1 + 1 = (outputs ops).length
  body : freq ops 3 = freq ops 1 ∧ freq ops 5 = freq ops 1
  guard : freq ops 2 = freq ops 1 + (outputs ops).length
  final : freq ops 7 = (outputs ops).length ∧ freq ops 8 = (outputs ops).length
  stops : ops.countP (· = .test 2 false) = (outputs ops).length
  reads : reads ops = 0
  writes : writes ops = freq ops 3 + freq ops 7
  total : ops.length = 4 * freq ops 1 + 3 * (outputs ops).length

theorem loop_run (n x : Nat) (front spare : List Nat) (log : List Op) (hx : 0 < x) (hxn : x ≤ n)
    (hroom : n ≤ spare.length) :
    ∃ spare' ops, whileLoop n x (front.length + 1) ⟨(front ++ spare).toArray, log⟩ =
        some ((), ⟨(front ++ spare').toArray, ops.reverse ++ log⟩) ∧
      spare'.length = spare.length ∧ outputs ops = (ircs id n x).map (front ++ ·) ∧
      LoopCounts ops := by
  obtain ⟨c, spare, rfl⟩ : ∃ c rest, spare = c :: rest :=
    List.exists_cons_of_length_pos (by omega)
  simp only [List.length_cons] at hroom
  by_cases h : 2 * x ≤ n
  · obtain ⟨s1, o1, r1, l1, v1, c1⟩ := loop_run (n - x) x (front ++ [x]) spare
      (.assign 1 :: .write 3 (front.length + 1) x :: .test 2 true :: log) hx (by omega) (by omega)
    obtain ⟨s2, o2, r2, l2, v2, c2⟩ := loop_run n (x + 1) front (x :: s1)
      (.assign 5 :: (o1.reverse ++ .assign 1 :: .write 3 (front.length + 1) x ::
        .test 2 true :: log)) (by omega) (by omega) (by simp; omega)
    refine ⟨s2, .test 2 true :: .write 3 (front.length + 1) x :: .assign 1 ::
      (o1 ++ .assign 5 :: o2), ?_, by simp at l2 ⊢; omega, ?_, ?_⟩
    · simp at r1 r2
      rw [whileLoop]
      simp [h, write_at, minus_run (show x ≤ n by omega), recAsc, r1, r2]
    · rw [RecGen.recgen_ircs_branch id n x ⟨hx, by omega⟩, List.map_append, ← v2, List.map_map]
      have e : (front ++ ·) ∘ (x :: ·) = ((front ++ [x]) ++ · : List Nat → List Nat) := by
        funext p; simp
      rw [e]
      simp only [id, ← v1]
      simp [outputs]
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := c1
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := c2
      simp only [outputs] at a1 a3 a4 a5 a8 b1 b3 b4 b5 b8
      constructor <;> simp [Op.line, Op.isRead, Op.isWrite, outputs] <;> omega
  · refine ⟨n :: spare, [.test 2 false, .write 7 (front.length + 1) n,
      .output 8 (front ++ [n])], ?_, by simp, ?_, ?_⟩
    · have out := output_at 8 (front ++ [n]) spare
      simp at out
      rw [whileLoop]
      simp [h, write_at, out]
    · rw [IRC.ircs_eq_singleton id id_mono n x hx hxn (by simp only [id]; omega)]
      simp [outputs]
    · constructor <;> simp [Op.line, Op.isRead, Op.isWrite, outputs]
termination_by (n, n - x)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-- The frequency of every executed line, the read and write totals and the length of the log,
for a run which visits c compositions. The equations avoid truncated subtraction. Line 4 is the
recursive call, which is counted by line 1 of the invocation it starts. Line 6 ends the loop
and executes nothing. -/
structure Frequencies (c : Nat) (log : List Op) : Prop where
  invocations : freq log 1 = c
  loopTest : freq log 2 + 1 = 2 * c
  failedTest : log.countP (· = .test 2 false) = c
  loopBody : freq log 3 + 1 = c ∧ freq log 5 + 1 = c
  final : freq log 7 = c ∧ freq log 8 = c
  reads : reads log = 0
  writes : writes log + 1 = 2 * c
  total : log.length + 3 = 7 * c

/-- RecAsc(n, m, 1) halts on any array with at least n cells and visits the ordered enumeration
of the ascending compositions of n with first part at least m. The frequencies are exact: there
is one invocation, one failed loop test and one execution of lines 7 and 8 for every visit. -/
theorem run_exact {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (cells : Array Nat)
    (hsize : n ≤ cells.size) :
    ∃ final, run n m cells = some final ∧ outputs final.log = ircs id n m ∧
      final.cells.size = cells.size ∧ Frequencies (C id n m) final.log := by
  obtain ⟨l⟩ := cells
  obtain ⟨spare, ops, eq, len, vis, cnt⟩ :=
    loop_run n m [] l [.assign 1] hm hmn (by simpa using hsize)
  have vis : outputs ops = ircs id n m := by simpa using vis
  have count : (outputs ops).length = C id n m := by
    rw [vis, length_ircs, counter_eq_C id id_pos n m hm]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := cnt
  refine ⟨⟨spare.toArray, (.assign 1 :: ops).reverse⟩, ?_, ?_, by simpa using len, ?_⟩
  · simp at eq
    simp [run, recAsc, eq]
  · rw [← vis]; simp [Memory.log, outputs]
  · rw [Memory.log, List.reverse_reverse]
    constructor <;> simp [Op.line, Op.isRead, Op.isWrite] <;> omega

/-- Lines 252–257. The run visits each ascending composition of n with first part at least m
once, in lexicographic order. -/
theorem correct {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (cells : Array Nat)
    (hsize : n ≤ cells.size) :
    ∃ final, run n m cells = some final ∧
      (∀ p, p ∈ outputs final.log ↔ Bounded id n m p) ∧
      (outputs final.log).Pairwise (List.Lex (· < ·)) ∧ (outputs final.log).Nodup := by
  obtain ⟨final, eq, vis, _⟩ := run_exact hm hmn cells hsize
  refine ⟨final, eq, ?_⟩
  rw [vis]
  exact ⟨mem_ircs_iff id id_pos n m hm, ircs_pairwise_lex id id_pos n m hm,
    ircs_nodup id id_pos n m hm⟩

section
variable {n : Nat} (hn : 0 < n) (cells : Array Nat) (hsize : n ≤ cells.size)
include hn hsize

/-- `the-ti-alg-rec-asc`, lines 336–346. -/
theorem total_invocations :
    ∃ final, run n 1 cells = some final ∧ freq final.log 1 = partitionCount n := by
  obtain ⟨final, eq, _, _, f⟩ := run_exact (m := 1) (by omega) hn cells hsize
  exact ⟨final, eq, f.invocations.trans (C_id hn)⟩

/-- `cor-ai-alg-rec-asc`, lines 361–368. -/
theorem average_invocations :
    ∃ final, run n 1 cells = some final ∧
      (freq final.log 1 : ℚ) / partitionCount n = 1 := by
  obtain ⟨final, eq, f⟩ := total_invocations hn cells hsize
  have := partitionCount_pos n
  exact ⟨final, eq, by rw [f]; exact div_self (Nat.cast_ne_zero.mpr this.ne')⟩

/-- `cor-alg-rec-asc-cat`, lines 378–387. The whole run logs exactly 7p(n) - 3 operations:
cell writes, tests, local assignments and visits. The equation is additive, so no subtraction
is truncated. The cost is therefore at most 7 operations for each composition visited. -/
theorem constant_amortised :
    ∃ final, run n 1 cells = some final ∧ final.log.length + 3 = 7 * partitionCount n ∧
      (outputs final.log).length = partitionCount n ∧
      final.log.length ≤ 7 * (outputs final.log).length := by
  obtain ⟨final, eq, vis, _, f⟩ := run_exact (m := 1) (by omega) hn cells hsize
  have count : (outputs final.log).length = partitionCount n := by
    rw [vis, length_ircs, counter_eq_C id id_pos n 1 (by omega), C_id hn]
  have total := f.total
  rw [C_id hn] at total
  exact ⟨final, eq, total, count, by omega⟩

end

/-- Lines 245–250. RecAsc visits the same sequence as RecGen with σ(x) = x and makes the same
number of invocations. -/
theorem agrees_with_recGen {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (cells : Array Nat)
    (hsize : n ≤ cells.size) :
    ∃ final log, run n m cells = some final ∧ RecGen.trace id n m = some log ∧
      outputs final.log = RecGen.visitRows log ∧ freq final.log 1 = log.count .enter := by
  obtain ⟨final, eq, vis, _, f⟩ := run_exact hm hmn cells hsize
  obtain ⟨log, tr, rows, calls, _⟩ := RecGen.exact_counts id id_pos id_mono hm hmn
  exact ⟨final, log, eq, tr, vis.trans rows.symm, f.invocations.trans calls.symm⟩

/-- Erratum witness for line 342. The invocation RecAsc(4, 2, 1) visits two of the five
ascending compositions of 4, so the proof of `the-ti-alg-rec-asc` needs m = 1. -/
theorem first_part_matters (cells : Array Nat) (hsize : 4 ≤ cells.size) :
    ∃ final, run 4 2 cells = some final ∧ outputs final.log = [[2, 2], [4]] ∧
      freq final.log 1 = 2 ∧ partitionCount (4 : Nat) = 5 := by
  obtain ⟨final, eq, vis, _, f⟩ := run_exact (n := 4) (m := 2) (by omega) (by omega) cells hsize
  have visits : ircs id 4 2 = [[2, 2], [4]] := by
    rw [RecGen.recgen_ircs_branch id 4 2 (by simp)]
    change (ircs id 2 2).map (2 :: ·) ++ ircs id 4 3 = _
    rw [IRC.ircs_eq_singleton id id_mono 2 2 (by omega) (by omega) (by simp),
      IRC.ircs_eq_singleton id id_mono 4 3 (by omega) (by omega) (by simp)]
    rfl
  refine ⟨final, eq, vis.trans visits, ?_, ?_⟩
  · rw [f.invocations, ← counter_eq_C id id_pos 4 2 (by omega), ← length_ircs, visits]
    rfl
  · rw [← P_self 4]
    simp [P, descs]

end Thesis.RecAsc
