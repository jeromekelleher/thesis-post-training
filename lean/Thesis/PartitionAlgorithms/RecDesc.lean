module

public import Thesis.PartitionAlgorithms.Enumeration
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# RecDesc, Ruskey's algorithm (Chapter 5)

Source: `thesis/gap/gap.tex`.

| Source | Lines | Declarations |
|---|---|---|
| `def-descending-composition-functions` | 147–154 | `firstExactly`, `ndcf` |
| `alg-rec-desc` | 454–471 | `recDesc`, `forLoop`, `run` |
| altered visit for all partitions | 486–495 | the argument `first = 2`, with n = 2n, m = n |
| `eqn-ndcf` | 553–557 | `ndcf_recurrence`, `ndcf_boundary` |
| `eqn-tip-alg-rec-desc` | 563–572 | `invocations`, `invocations_recurrence`, `run_invocations` |
| `lem-ti-alg-rec-desc-ndcf` | 583–678 | `invocations_eq_ndcf` |
| `the-ti-alg-rec-desc` | 691–709 | `total_invocations`, `total_invocations_one` |
| `cor-alg-rec-desc-cat` | 747–758 | `average_invocations`, `constant_amortised` |
| visits | 428–431, 490–495 | `repaired_exact`, `repaired_correct`, `printed_visits_wrong` |

Listing line numbers: 1 `d_k ← m`, 2 if `n = m` or `m = 1`, 3 visit `d_1 … d_{k+n-m}`, 4 else,
5 for `x ← 1` to `min(m, n - m)`, 6 RecDesc(n - m, x, k + 1), 7 end for, 8 `d_k ← 1`, 9 end if.

Line 1 is the first statement of the body, so it runs exactly once in every invocation, and the
number of invocations is the frequency of line 1 in the log.

Errata and gaps.

* The listing restores `d_k ← 1` only in the else branch. A call which visits on line 3 leaves
  m in `d_k`, so the requirement `d_j = 1` for j > k on line 459 fails for later calls. For
  n = 6 the run started by RecDesc(12, 6, 1) visits 3 1 2 1 where 3 1 1 1 is due
  (`printed_visits_wrong`). States 6 and 7 of the figure on lines 497–505 already show a stale
  2, which is harmless for n = 4. Moving line 8 after line 9, so that both branches restore the
  cell, repairs the listing (`repaired_correct`). The argument `restoreLeaf` selects the
  variant: `false` is the printed listing.
* Control flow never depends on the array. All results about invocations therefore hold for the
  printed listing as well as for the repaired one.
* Lines 642–649 replace 2 by ndcf(n - m, 1) + ndcf(n - m - 1, 1). When m = n - 1 the second
  term is ndcf(0, 1), which counts no composition, so the step fails. If ndcf(0, 1) is read as
  1, following line 553, then equation `eqn-awkward-hoor` fails at m = n - 1 instead
  (`ndcf_zero_one`). The lemma itself is true, with a separate argument for that case.
* Line 753 prints 1 + p(n)/p(n - 1). The quotient should be p(n - 1)/p(n), as on line 777.
-/

namespace Thesis.RecDesc

open Thesis.Listing Thesis.PartitionAlgorithms

/-- Hand `d_first … d_len` to the consumer. With `first = 1` this is the printed visit, and
with `first = 2` the altered visit of lines 493–495. -/
def outputFrom (line first len : Nat) : Machine (List Nat) := fun s =>
  if len ≤ s.cells.size then
    let parts := (s.cells.toList.take len).drop (first - 1)
    some (parts, ⟨s.cells, .output line parts :: s.newest⟩)
  else none

mutual

/-- One invocation of the listing. With `restoreLeaf = false` this is the printed listing. With
`restoreLeaf = true` line 8 is also executed after the visit on line 3. -/
def recDesc (restoreLeaf : Bool) (first n m k : Nat) : Machine Unit := do
  writeCell 1 k m
  if ← test 2 (n = m ∨ m = 1) then
    let _ ← outputFrom 3 first (k + (← minus n m))
    if restoreLeaf then writeCell 8 k 1
  else
    let rest ← minus n m
    forLoop restoreLeaf first rest (min m rest) 1 k
    writeCell 8 k 1
partial_fixpoint

/-- The loop on lines 5–7 with counter x and limit hi, where rest is n - m. The header on
line 5 is logged once for every comparison of x with the limit. -/
def forLoop (restoreLeaf : Bool) (first rest hi x k : Nat) : Machine Unit := do
  if ← test 5 (x ≤ hi) then
    recDesc restoreLeaf first rest x (k + 1)
    forLoop restoreLeaf first rest hi (x + 1) k
  else return ()
partial_fixpoint

end

/-- Run RecDesc(n, m, 1) on the given array. -/
def run (restoreLeaf : Bool) (first n m : Nat) (cells : Array Nat) : Option Memory :=
  (recDesc restoreLeaf first n m 1 ⟨cells, []⟩).map (·.2)

/-! ## The two recurrences -/

/-- The descending compositions of n with first part exactly m, lines 149–152. -/
def firstExactly (n m : Nat) : Set (List Nat) := {l | IsDescending n l ∧ l.head? = some m}

/-- The number of descending compositions of n with first part exactly m, lines 152–153. -/
noncomputable def ndcf (n m : Nat) : Nat := (firstExactly n m).ncard

theorem mem_firstExactly {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (l : List Nat) :
    l ∈ (descs (n - m) m).map (m :: ·) ↔ l ∈ firstExactly n m := by
  simp only [List.mem_map, mem_descs, firstExactly, Set.mem_ofPred_eq, IsDescending]
  constructor
  · rintro ⟨t, ⟨⟨s, d, p⟩, b⟩, rfl⟩
    exact ⟨⟨by simp; omega, List.pairwise_cons.mpr ⟨b, d⟩, by simpa using ⟨hm, p⟩⟩, rfl⟩
  · rintro ⟨⟨s, d, p⟩, h⟩
    cases l with
    | nil => simp at h
    | cons a t =>
      obtain rfl : a = m := by simpa using h
      obtain ⟨b, d⟩ := List.pairwise_cons.mp d
      exact ⟨t, ⟨⟨by simp at s; omega, d, fun x hx => p x (by simp [hx])⟩, b⟩, rfl⟩

/-- Removing the first part, as on lines 699–707. -/
theorem ndcf_eq {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) : ndcf n m = P (n - m) m := by
  have nodup : ((descs (n - m) m).map (m :: ·)).Nodup :=
    (descs_nodup _ _).map fun a b h => by simpa using h
  have e : firstExactly n m = (((descs (n - m) m).map (m :: ·)).toFinset : Set (List Nat)) := by
    ext l
    rw [← mem_firstExactly hm hmn l]
    simp
  rw [ndcf, e, Set.ncard_coe_finset, List.toFinset_card_of_nodup nodup, List.length_map, P]

theorem ndcf_above {n m : Nat} (h : n < m) : ndcf n m = 0 := by
  have e : firstExactly n m = ∅ := by
    ext l
    simp only [firstExactly, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨s, _⟩, hh⟩
    cases l with
    | nil => simp at hh
    | cons a t => simp at hh s; omega
  rw [ndcf, e, Set.ncard_empty]

theorem P_sum {k : Nat} (hk : 0 < k) (h : Nat) :
    P k h = ∑ x ∈ Finset.Icc 1 (min h k), P (k - x) x := by
  induction h with
  | zero => simp [P, descs_bound_zero hk]
  | succ h ih =>
    by_cases hh : h + 1 ≤ k
    · rw [P_step (by omega) hh, show min (h + 1) k = h + 1 by omega,
        Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, ih, show min h k = h by omega]
      omega
    · rw [P_above (n := k) (m := h + 1) (by omega), ← P_above (n := k) (m := h) (by omega), ih,
        show min (h + 1) k = min h k by omega]

/-- `eqn-ndcf`, lines 555–557. -/
theorem ndcf_recurrence {n m : Nat} (hm : 0 < m) (hmn : m < n) :
    ndcf n m = ∑ x ∈ Finset.Icc 1 (min m (n - m)), ndcf (n - m) x := by
  rw [ndcf_eq hm (by omega), P_sum (by omega)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.mem_Icc.mp hx
  rw [ndcf_eq (by omega) (by omega)]

/-- The boundary values on line 553, for positive n. -/
theorem ndcf_boundary {n : Nat} (hn : 0 < n) : ndcf n n = 1 ∧ ndcf n 1 = 1 := by
  rw [ndcf_eq hn (Nat.le_refl n), ndcf_eq (by omega) (by omega), P_one]
  simp

/-- No composition of 0 has first part 1. The proof on lines 642–649 needs this value to be 1
when m = n - 1. -/
theorem ndcf_zero_one : ndcf 0 1 = 0 := ndcf_above (by omega)

/-- `eqn-tip-alg-rec-desc`, lines 566–572. Outside 1 ≤ m ≤ n the value has no meaning. -/
def invocations (n m : Nat) : Nat :=
  if _h : 1 < m ∧ m < n then
    1 + ∑ x ∈ (Finset.Icc 1 (min m (n - m))).attach, invocations (n - m) x.1
  else 1
termination_by n

theorem invocations_boundary {n m : Nat} (h : n = m ∨ m = 1) : invocations n m = 1 := by
  rw [invocations]; simp; omega

theorem invocations_recurrence {n m : Nat} (hm : 1 < m) (hmn : m < n) :
    invocations n m = 1 + ∑ x ∈ Finset.Icc 1 (min m (n - m)), invocations (n - m) x := by
  conv_lhs => rw [invocations]
  simp only [hm, hmn, and_self, ↓reduceDIte]
  rw [Finset.sum_attach (Finset.Icc 1 (min m (n - m))) (fun x => invocations (n - m) x)]

/-- The counting core of `lem-ti-alg-rec-desc-ndcf`: the first clause is the lemma, and the
second is its sum over the first part. -/
theorem invocations_core (k : Nat) :
    (∀ x, 1 < x → x ≤ k →
      invocations k x = P (k - x) x + if x + 1 ≤ k then P (k - 1 - x) x else 0) ∧
    (0 < k → ∀ h, 1 ≤ h → h ≤ k →
      ∑ x ∈ Finset.Icc 1 h, invocations k x + 1 = P k h + P (k - 1) h) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have first : ∀ x, 1 < x → x ≤ k →
        invocations k x = P (k - x) x + if x + 1 ≤ k then P (k - 1 - x) x else 0 := by
      intro x hx hxk
      by_cases e : x = k
      · subst e
        rw [invocations_boundary (Or.inl rfl)]
        simp
      · have s := (ih (k - x) (by omega)).2 (by omega) (min x (k - x)) (by omega) (by omega)
        rw [invocations_recurrence hx (by omega), ite_eq_left (by omega), Nat.add_comm 1, s,
          show k - 1 - x = k - x - 1 by omega]
        by_cases hm : x ≤ k - x
        · rw [Nat.min_eq_left hm]
        · rw [Nat.min_eq_right (by omega), P_above (n := k - x) (m := x) (by omega),
            P_above (n := k - x - 1) (m := x) (by omega),
            P_above (n := k - x - 1) (m := k - x) (by omega)]
    refine ⟨first, ?_⟩
    intro hk h h1
    induction h, h1 using Nat.le_induction with
    | base => intro _; simp [invocations_boundary, P_one]
    | succ h h1 ihh =>
      intro hhk
      have i := ihh (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), first (h + 1) (by omega) hhk,
        P_step (n := k) (m := h + 1) (by omega) hhk, Nat.add_sub_cancel]
      by_cases e : h + 1 + 1 ≤ k
      · rw [ite_eq_left e, P_step (n := k - 1) (m := h + 1) (by omega) (by omega), Nat.add_sub_cancel]
        omega
      · rw [ite_eq_right e, P_above (n := k - 1) (m := h + 1) (by omega),
          ← P_above (n := k - 1) (m := h) (by omega)]
        omega

/-- `lem-ti-alg-rec-desc-ndcf`, lines 583–678. -/
theorem invocations_eq_ndcf {n m : Nat} (hm : 1 < m) (hmn : m ≤ n) :
    invocations n m = ndcf n m + ndcf (n - 1) m := by
  rw [(invocations_core n).1 m hm hmn, ndcf_eq (by omega) hmn]
  split
  · rw [ndcf_eq (by omega) (by omega)]
  · rw [ndcf_above (by omega)]

/-! ## Execution of either variant on an arbitrary array -/

theorem writeCell_ok {line i v : Nat} {s : Memory} (h1 : 0 < i) (h2 : i ≤ s.cells.size) :
    writeCell line i v s =
      some ((), ⟨s.cells.set (i - 1) v (by omega), .write line i v :: s.newest⟩) := by
  simp [writeCell, h2, Nat.succ_le_iff.mpr h1]

/-- The log of an execution: c invocations and v visits. The last relation bounds the number
of all executed operations. -/
structure CallCounts (c v slack : Nat) (ops : List Op) : Prop where
  calls : freq ops 1 = c
  visits : freq ops 3 = v
  emitted : (outputs ops).length = v
  total : ops.length + slack ≤ 5 * c + 1

theorem Icc_eq_Ico (h : Nat) : Finset.Icc 1 h = Finset.Ico 1 (h + 1) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

/-- The invocation satisfies `eqn-tip-alg-rec-desc`, whatever the array holds. It faults only if
the array is too short for the visited composition. -/
theorem calls_run (b : Bool) (first n : Nat) : ∀ (m k : Nat) (s : Memory), 0 < m → m ≤ n → 0 < k →
    k + (n - m) ≤ s.cells.size →
    ∃ s' ops, recDesc b first n m k s = some ((), s') ∧ s'.cells.size = s.cells.size ∧
      s'.newest = ops.reverse ++ s.newest ∧
      CallCounts (invocations n m) (P (n - m) m) 2 ops := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m k s hm hmn hk hroom
    by_cases leaf : n = m ∨ m = 1
    · have one : P (n - m) m = 1 := by
        rcases leaf with rfl | rfl
        · simp
        · exact P_one _
      rw [invocations_boundary leaf, one, recDesc]
      have hk' : k ≤ s.cells.size := by omega
      let a := s.cells.set (k - 1) m (by omega)
      let parts := (a.toList.take (k + (n - m))).drop (first - 1)
      have ha : a.size = s.cells.size := by simp [a]
      have out : outputFrom 3 first (k + (n - m)) ⟨a, .test 2 true :: .write 1 k m :: s.newest⟩ =
          some (parts, ⟨a, .output 3 parts :: .test 2 true :: .write 1 k m :: s.newest⟩) := by
        simp [outputFrom, ha, hroom, parts]
      simp only [bind_run, writeCell_ok hk hk', Option.bind_some, test_run, leaf, decide_true,
        ↓reduceIte, minus_run hmn]
      rw [show outputFrom 3 first (k + (n - m)) ⟨s.cells.set (k - 1) m (by omega), _⟩ = _ from out]
      cases b
      · refine ⟨⟨a, .output 3 parts :: .test 2 true :: .write 1 k m :: s.newest⟩,
          [.write 1 k m, .test 2 true, .output 3 parts], rfl, ha, by simp, ?_⟩
        constructor <;> simp [Op.line, outputs]
      · refine ⟨⟨a.set (k - 1) 1 (by omega), .write 8 k 1 :: .output 3 parts :: .test 2 true ::
          .write 1 k m :: s.newest⟩, [.write 1 k m, .test 2 true, .output 3 parts, .write 8 k 1],
          writeCell_ok hk (by simpa [ha] using hk'), by simp [ha], by simp, ?_⟩
        constructor <;> simp [Op.line, outputs]
    · have hm1 : 1 < m := by omega
      have hlt : m < n := by omega
      -- the loop, from counter x up to the limit
      have loop : ∀ (j x : Nat) (s : Memory), x + j = min m (n - m) + 1 → 0 < x →
          k + (n - m) ≤ s.cells.size →
          ∃ s' ops, forLoop b first (n - m) (min m (n - m)) x k s = some ((), s') ∧
            s'.cells.size = s.cells.size ∧ s'.newest = ops.reverse ++ s.newest ∧
            CallCounts (∑ y ∈ Finset.Ico x (min m (n - m) + 1), invocations (n - m) y)
              (∑ y ∈ Finset.Ico x (min m (n - m) + 1), P (n - m - y) y) 0 ops := by
        intro j
        induction j with
        | zero =>
          intro x s hj hx hroom
          obtain rfl : x = min m (n - m) + 1 := by omega
          refine ⟨⟨s.cells, .test 5 false :: s.newest⟩, [.test 5 false], ?_, rfl, rfl, ?_⟩
          · rw [forLoop]; simp
          · constructor <;> simp [Op.line, outputs]
        | succ j ihj =>
          intro x s hj hx hroom
          have hle : x ≤ min m (n - m) := by omega
          obtain ⟨s1, o1, r1, z1, l1, c1⟩ := ih (n - m) (by omega) x (k + 1)
            ⟨s.cells, .test 5 true :: s.newest⟩ hx (by omega) (by omega) (by simp; omega)
          obtain ⟨s2, o2, r2, z2, l2, c2⟩ := ihj (x + 1) s1 (by omega) (by omega)
            (by rw [z1]; exact hroom)
          refine ⟨s2, .test 5 true :: (o1 ++ o2), ?_, z2.trans z1, by simp [l2, l1], ?_⟩
          · rw [forLoop]
            simp only [bind_run, test_run, hle, decide_true, Option.bind_some, ↓reduceIte, r1, r2]
          · have split (f : Nat → Nat) :=
              Finset.sum_eq_sum_Ico_succ_bot (show x < min m (n - m) + 1 by omega) f
            rw [split (fun y => invocations (n - m) y), split (fun y => P (n - m - y) y)]
            obtain ⟨a1, a2, a3, a4⟩ := c1
            obtain ⟨b1, b2, b3, b4⟩ := c2
            simp only [outputs] at a3 b3
            constructor
            · simp [Op.line, a1, b1]
            · simp [Op.line, a2, b2]
            · simp [outputs, a3, b3]
            · simp only [List.length_cons, List.length_append]; omega
      obtain ⟨s2, o2, r2, z2, l2, c2⟩ := loop (min m (n - m)) 1
        ⟨s.cells.set (k - 1) m (by omega), .test 2 false :: .write 1 k m :: s.newest⟩
        (by omega) (by omega) (by simpa using hroom)
      simp only [Array.size_set] at z2
      refine ⟨⟨s2.cells.set (k - 1) 1 (by omega), .write 8 k 1 :: s2.newest⟩,
        .write 1 k m :: .test 2 false :: (o2 ++ [.write 8 k 1]), ?_, ?_, ?_, ?_⟩
      · rw [recDesc]
        simp only [bind_run, writeCell_ok hk (show k ≤ s.cells.size by omega), Option.bind_some,
          test_run, leaf, decide_false, Bool.false_eq_true, ↓reduceIte, minus_run hmn, r2]
        exact writeCell_ok hk (by omega)
      · simp [z2]
      · simp [l2]
      · rw [invocations_recurrence hm1 hlt, P_sum (show 0 < n - m by omega), Icc_eq_Ico]
        obtain ⟨b1, b2, b3, b4⟩ := c2
        simp only [outputs] at b3
        constructor
        · simp [Op.line, b1]; omega
        · simp [Op.line, b2]
        · simp [outputs, b3]
        · simp only [List.length_cons, List.length_append, List.length_nil]; omega

/-- RecDesc(n, m, 1) executes exactly `invocations n m` invocations and one visit for each
descending composition of n with first part m. This holds for both variants, for both forms of
the visit, and for an array with any contents. -/
theorem run_invocations (b : Bool) (first : Nat) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n)
    (cells : Array Nat) (hsize : 1 + (n - m) ≤ cells.size) :
    ∃ final, run b first n m cells = some final ∧ freq final.log 1 = invocations n m ∧
      (outputs final.log).length = ndcf n m ∧
      final.log.length + 1 ≤ 5 * freq final.log 1 := by
  obtain ⟨s, ops, eq, _, l, c⟩ := calls_run b first n m 1 ⟨cells, []⟩ hm hmn (by omega) hsize
  have l : s.newest = ops.reverse := by simpa using l
  refine ⟨s, by simp [run, eq], ?_, ?_, ?_⟩
  · simpa [Memory.log, l] using c.calls
  · rw [ndcf_eq hm hmn]; simpa [Memory.log, l] using c.emitted
  · have := c.total
    have := c.calls
    simp only [Memory.log, l, List.reverse_reverse]
    omega

/-! ## Generating all partitions of n with RecDesc(2n, n, 1) -/

theorem ndcf_double {n : Nat} (hn : 0 < n) : ndcf (2 * n) n = partitionCount n := by
  rw [ndcf_eq hn (by omega), show 2 * n - n = n by omega, P_self]

theorem ndcf_double_pred {n : Nat} (hn : 0 < n) :
    ndcf (2 * n - 1) n = partitionCount ((n : Int) - 1) := by
  rw [ndcf_eq hn (by omega), show 2 * n - 1 - n = n - 1 by omega, P_of_le (by omega),
    show ((n - 1 : Nat) : Int) = (n : Int) - 1 by omega]

section
variable (b : Bool) (first : Nat) {n : Nat} (cells : Array Nat) (hsize : n + 1 ≤ cells.size)
include hsize

/-- `the-ti-alg-rec-desc`, lines 691–709. With `b = false` this is the printed listing. The
second count says that line 3 is reached p(n) times. -/
theorem total_invocations (hn : 1 < n) :
    ∃ final, run b first (2 * n) n cells = some final ∧
      freq final.log 1 = partitionCount n + partitionCount ((n : Int) - 1) ∧
      (outputs final.log).length = partitionCount n ∧
      final.log.length + 1 ≤ 5 * freq final.log 1 := by
  obtain ⟨final, eq, c, v, t⟩ := run_invocations b first (n := 2 * n) (m := n) (by omega)
    (by omega) cells (by omega)
  refine ⟨final, eq, ?_, v.trans (ndcf_double (by omega)), t⟩
  rw [c, invocations_eq_ndcf hn (by omega), ndcf_double (by omega), ndcf_double_pred (by omega)]

/-- Lines 713–718: for n = 1 there is one invocation, while p(1) + p(0) = 2. -/
theorem total_invocations_one (h : n = 1) :
    ∃ final, run b first 2 1 cells = some final ∧ freq final.log 1 = 1 := by
  obtain ⟨final, eq, c, _⟩ := run_invocations b first (n := 2) (m := 1) (by omega) (by omega)
    cells (by omega)
  exact ⟨final, eq, by rw [c, invocations_boundary (Or.inr rfl)]⟩

/-- `cor-alg-rec-desc-cat`, lines 747–758, with the quotient on line 753 corrected. -/
theorem average_invocations (hn : 1 < n) :
    ∃ final, run b first (2 * n) n cells = some final ∧
      (freq final.log 1 : ℚ) / partitionCount n =
        1 + (partitionCount ((n : Int) - 1) : ℚ) / partitionCount n ∧
      (freq final.log 1 : ℚ) / partitionCount n < 2 := by
  obtain ⟨final, eq, c, _⟩ := total_invocations b first cells hsize hn
  have pos : (0 : ℚ) < partitionCount n := Nat.cast_pos.mpr (partitionCount_pos n)
  have lt : (partitionCount ((n : Int) - 1) : ℚ) < partitionCount n :=
    Nat.cast_lt.mpr (partitionCount_pred_lt hn)
  refine ⟨final, eq, ?_, ?_⟩
  · rw [c, Nat.cast_add, add_div, div_self pos.ne']
  · rw [c, Nat.cast_add, div_lt_iff₀ pos]; linarith

/-- The whole run executes fewer than 10p(n) operations: array accesses, tests and visits. This
does not assume that one invocation takes constant time. -/
theorem constant_amortised (hn : 1 < n) :
    ∃ final, run b first (2 * n) n cells = some final ∧
      final.log.length < 10 * partitionCount n := by
  obtain ⟨final, eq, c, _, t⟩ := total_invocations b first cells hsize hn
  have := partitionCount_pred_lt hn
  exact ⟨final, eq, by omega⟩

end

/-! ## The repaired listing visits the right compositions -/

theorem outputFrom_at (line first : Nat) (live spare : List Nat) (log : List Op) :
    outputFrom line first live.length ⟨(live ++ spare).toArray, log⟩ =
      some (live.drop (first - 1),
        ⟨(live ++ spare).toArray, .output line (live.drop (first - 1)) :: log⟩) := by
  simp [outputFrom]

/-- If the cells after `d_k` hold 1, the repaired invocation visits every descending composition
of n with first part m behind `front`, in lexicographic order. On return the array is as before
and `d_k` is 1, which re-establishes the requirement for the next call. -/
theorem repaired_run (first n : Nat) : ∀ (m : Nat) (front spare : List Nat) (c r : Nat)
    (log : List Op), 0 < m → m ≤ n → n - m ≤ r →
    ∃ ops, recDesc true first n m (front.length + 1)
        ⟨(front ++ c :: (List.replicate r 1 ++ spare)).toArray, log⟩ =
      some ((), ⟨(front ++ 1 :: (List.replicate r 1 ++ spare)).toArray, ops.reverse ++ log⟩) ∧
      outputs ops =
        (descs (n - m) m).reverse.map (fun l => (front ++ m :: l).drop (first - 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m front spare c r log hm hmn hr
    by_cases leaf : n = m ∨ m = 1
    · have one : descs (n - m) m = [List.replicate (n - m) 1] := by
        rcases leaf with rfl | rfl
        · simp
        · exact descs_one _
      obtain ⟨u, rfl⟩ : ∃ u, r = (n - m) + u := ⟨r - (n - m), by omega⟩
      have out := outputFrom_at 3 first (front ++ m :: List.replicate (n - m) 1)
        (List.replicate u 1 ++ spare) (.test 2 true :: .write 1 (front.length + 1) m :: log)
      have cells : (front ++ m :: List.replicate (n - m) 1) ++ (List.replicate u 1 ++ spare) =
          front ++ m :: (List.replicate (n - m + u) 1 ++ spare) := by
        rw [List.replicate_add, List.append_assoc (List.replicate (n - m) 1)]
        simp
      rw [cells, show (front ++ m :: List.replicate (n - m) 1).length =
        front.length + 1 + (n - m) by simp; omega] at out
      refine ⟨[.write 1 (front.length + 1) m, .test 2 true,
        .output 3 ((front ++ m :: List.replicate (n - m) 1).drop (first - 1)),
        .write 8 (front.length + 1) 1], ?_, ?_⟩
      · rw [recDesc]
        simp only [bind_run, write_at, Option.bind_some, test_run, leaf, decide_true, ↓reduceIte,
          minus_run hmn, out]
        rfl
      · simp [one, outputs]
    · have hlt : m < n := by omega
      obtain ⟨r, rfl⟩ : ∃ u, r = u + 1 := ⟨r - 1, by omega⟩
      -- the loop, from counter x up to the limit, completes the visits for the bound x - 1
      have loop : ∀ (j x : Nat) (log : List Op), x + j = min m (n - m) + 1 → 0 < x →
          ∃ ops, forLoop true first (n - m) (min m (n - m)) x (front.length + 1)
              ⟨(front ++ m :: 1 :: (List.replicate r 1 ++ spare)).toArray, log⟩ =
            some ((), ⟨(front ++ m :: 1 :: (List.replicate r 1 ++ spare)).toArray,
              ops.reverse ++ log⟩) ∧
            (descs (n - m) (x - 1)).reverse.map (fun l => (front ++ m :: l).drop (first - 1)) ++
              outputs ops =
            (descs (n - m) (min m (n - m))).reverse.map
              (fun l => (front ++ m :: l).drop (first - 1)) := by
        intro j
        induction j with
        | zero =>
          intro x log hj hx
          obtain rfl : x = min m (n - m) + 1 := by omega
          refine ⟨[.test 5 false], ?_, ?_⟩
          · rw [forLoop]; simp
          · simp [outputs]
        | succ j ihj =>
          intro x log hj hx
          have hle : x ≤ min m (n - m) := by omega
          obtain ⟨o1, r1, v1⟩ := ih (n - m) (by omega) x (front ++ [m]) spare 1 r
            (.test 5 true :: log) hx (by omega) (by omega)
          obtain ⟨o2, r2, v2⟩ := ihj (x + 1) (o1.reverse ++ .test 5 true :: log) (by omega)
            (by omega)
          refine ⟨.test 5 true :: (o1 ++ o2), ?_, ?_⟩
          · simp only [List.length_append, List.length_singleton, List.append_assoc,
              List.singleton_append] at r1
            rw [forLoop]
            simp only [bind_run, test_run, hle, decide_true, Option.bind_some, ↓reduceIte, r1, r2]
            simp
          · rw [← v2, Nat.add_sub_cancel, descs_step (n := n - m) (m := x) hx (by omega),
              List.reverse_append, List.map_append, ← List.map_reverse, List.map_map]
            have e : outputs (.test 5 true :: (o1 ++ o2)) = outputs o1 ++ outputs o2 := by
              simp [outputs]
            rw [e, v1, List.append_assoc]
            congr 2
            refine List.map_congr_left fun l _ => ?_
            simp
      obtain ⟨o, eq, vis⟩ := loop (min m (n - m)) 1 (.test 2 false ::
        .write 1 (front.length + 1) m :: log) (by omega) (by omega)
      refine ⟨.write 1 (front.length + 1) m :: .test 2 false ::
        (o ++ [.write 8 (front.length + 1) 1]), ?_, ?_⟩
      · rw [recDesc]
        simp only [bind_run, write_at, Option.bind_some, test_run, leaf, decide_false,
          Bool.false_eq_true, ↓reduceIte, minus_run hmn, List.replicate_succ, List.cons_append, eq]
        simp
      · have bound : descs (n - m) (min m (n - m)) = descs (n - m) m := by
          by_cases h : m ≤ n - m
          · rw [Nat.min_eq_left h]
          · rw [Nat.min_eq_right (by omega), descs_above (n := n - m) (m := m) (by omega)]
        rw [bound, Nat.sub_self, descs_bound_zero (by omega)] at vis
        rw [← vis]
        simp [outputs]

/-- Lines 428–431 for the repaired listing. RecDesc(n, m, 1), started with 1 in every cell after
the first, visits the descending compositions of n with first part exactly m, each once, in
lexicographic order. -/
theorem repaired_exact {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (c r : Nat) (hr : n - m ≤ r)
    (spare : List Nat) :
    ∃ final, run true 1 n m (c :: (List.replicate r 1 ++ spare)).toArray = some final ∧
      (∀ p, p ∈ outputs final.log ↔ p ∈ firstExactly n m) ∧
      (outputs final.log).Pairwise (List.Lex (· < ·)) ∧ (outputs final.log).Nodup := by
  obtain ⟨ops, eq, vis⟩ := repaired_run 1 n m [] spare c r [] hm hmn hr
  simp only [List.length_nil, List.nil_append, Nat.zero_add, List.append_nil] at eq
  have vis : outputs ops = ((descs (n - m) m).map (m :: ·)).reverse := by
    rw [vis, ← List.map_reverse]; simp
  have lex : (outputs ops).Pairwise (List.Lex (· < ·)) := by
    rw [vis, List.pairwise_reverse, List.pairwise_map]
    exact (descs_pairwise _ _).imp fun h => List.Lex.cons h
  refine ⟨_, by rw [run, eq]; rfl, ?_⟩
  simp only [Memory.log, List.reverse_reverse]
  refine ⟨fun p => ?_, lex, lex.imp fun {a b} h => ne_of_lt (show a < b from h)⟩
  rw [vis, List.mem_reverse, mem_firstExactly hm hmn]

/-- Lines 486–495 for the repaired listing. RecDesc(2n, n, 1) with the altered visit visits all
descending compositions of n, each once, in lexicographic order, with p(n) + p(n - 1)
invocations. The array needs n + 1 cells, the last n of which hold 1. -/
theorem repaired_correct {n : Nat} (hn : 1 < n) (c : Nat) (spare : List Nat) :
    ∃ final, run true 2 (2 * n) n (c :: (List.replicate n 1 ++ spare)).toArray = some final ∧
      outputs final.log = (descs n n).reverse ∧
      (∀ p, p ∈ outputs final.log ↔ IsDescending n p) ∧
      (outputs final.log).Pairwise (List.Lex (· < ·)) ∧ (outputs final.log).Nodup ∧
      freq final.log 1 = partitionCount n + partitionCount ((n : Int) - 1) := by
  obtain ⟨final, eq', calls, _⟩ := total_invocations true 2
    (c :: (List.replicate n 1 ++ spare)).toArray (n := n) (by simp) hn
  obtain ⟨ops, eq, vis⟩ := repaired_run 2 (2 * n) n [] spare c n [] (by omega) (by omega)
    (by omega)
  simp only [List.length_nil, List.nil_append, Nat.zero_add, List.append_nil] at eq
  have out : outputs final.log = (descs n n).reverse := by
    rw [run, eq] at eq'
    obtain rfl := Option.some.inj eq'
    simp only [Memory.log, List.reverse_reverse, vis, show 2 * n - n = n by omega]
    simp
  refine ⟨final, eq', out, ?_⟩
  rw [out]
  have lex : (descs n n).reverse.Pairwise (List.Lex (· < ·)) :=
    List.pairwise_reverse.mpr (descs_pairwise n n)
  exact ⟨fun p => by rw [List.mem_reverse, isDescending_iff_mem], lex,
    lex.imp fun {a b} h => ne_of_lt (show a < b from h), calls⟩

/-! ## The printed listing visits a wrong composition -/

section
variable (first n m k : Nat) (cells : List Nat) (log : List Op)

theorem write_list (line v : Nat) (hk : 0 < k) (hs : k ≤ cells.length) :
    writeCell line k v ⟨cells.toArray, log⟩ =
      some ((), ⟨(cells.set (k - 1) v).toArray, .write line k v :: log⟩) := by
  rw [writeCell_ok hk (by simpa using hs)]
  simp

theorem printed_leaf (h : n = m ∨ m = 1) (hmn : m ≤ n) (hk : 0 < k)
    (hs : k + (n - m) ≤ cells.length) :
    recDesc false first n m k ⟨cells.toArray, log⟩ =
      some ((), ⟨(cells.set (k - 1) m).toArray,
        .output 3 (((cells.set (k - 1) m).take (k + (n - m))).drop (first - 1)) ::
          .test 2 true :: .write 1 k m :: log⟩) := by
  rw [recDesc]
  simp [h, write_list k cells log 1 m hk (by omega), minus_run hmn, outputFrom, hs]

theorem printed_node (h : ¬(n = m ∨ m = 1)) (hmn : m ≤ n) (hk : 0 < k) (hs : k ≤ cells.length) :
    recDesc false first n m k ⟨cells.toArray, log⟩ =
      (forLoop false first (n - m) (min m (n - m)) 1 k ⟨(cells.set (k - 1) m).toArray,
        .test 2 false :: .write 1 k m :: log⟩).bind fun p => writeCell 8 k 1 p.2 := by
  rw [recDesc]
  simp only [bind_run, write_list k cells log 1 m hk hs, Option.bind_some, test_run, h,
    decide_false, Bool.false_eq_true, ↓reduceIte, minus_run hmn]

theorem printed_next (rest hi x : Nat) (s : Memory) (h : x ≤ hi) :
    forLoop false first rest hi x k s = (recDesc false first rest x (k + 1)
      ⟨s.cells, .test 5 true :: s.newest⟩).bind fun p =>
        forLoop false first rest hi (x + 1) k p.2 := by
  rw [forLoop]
  simp only [bind_run, test_run, h, decide_true, Option.bind_some, ↓reduceIte]

theorem printed_done (rest hi x : Nat) (s : Memory) (h : ¬ x ≤ hi) :
    forLoop false first rest hi x k s = some ((), ⟨s.cells, .test 5 false :: s.newest⟩) := by
  rw [forLoop]
  simp [h]

end

/-- The eleven visits of the printed listing for n = 6. -/
theorem printed_visits_six :
    (run false 2 (2 * 6) 6 (Array.replicate 7 1)).map (fun s => outputs s.log) =
      some [[1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1], [2, 2, 1, 1], [2, 2, 2], [3, 1, 2, 1],
        [3, 2, 1], [3, 3], [4, 1, 1], [4, 2], [5, 1], [6]] := by
  have e : Array.replicate 7 1 = [1, 1, 1, 1, 1, 1, 1].toArray := rfl
  rw [run, e]
  simp [printed_leaf, printed_node, write_list, printed_next, printed_done, Memory.log, outputs]

/-- Erratum witness for the listing on lines 454–471. Started as the thesis prescribes, with 1
in every cell, the printed listing does not generate the partitions of 6. Its fifth visit is
3 1 2 1, which is neither descending nor a composition of 6, and 3 1 1 1 is never visited. -/
theorem printed_visits_wrong :
    ∃ final, run false 2 (2 * 6) 6 (Array.replicate 7 1) = some final ∧
      [3, 1, 2, 1] ∈ outputs final.log ∧ ¬ IsDescending 6 [3, 1, 2, 1] ∧
      [3, 1, 1, 1] ∉ outputs final.log ∧ IsDescending 6 [3, 1, 1, 1] := by
  obtain ⟨final, eq, vis⟩ := Option.map_eq_some_iff.mp printed_visits_six
  refine ⟨final, eq, ?_⟩
  rw [vis]
  simp [IsDescending]

end Thesis.RecDesc
