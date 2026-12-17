module

public import Thesis.PartitionTheory.Descending

@[expose] public section

/-!
# The number of ones and the growth of p

Source: `thesis/gap/gap.tex`, lines 1544–1550 (the total number of ones, quoted from
Honsberger) and lines 754–755 (p(n) > p(n-1) for n > 1). Both follow from the injection
which adds a part 1 to a partition of n.

| Source | Declarations |
|---|---|
| number of 1s in all partitions of n | `total_ones`, `total_ones_printed` |
| over ascending and descending compositions | `ascending_ones`, `descending_ones` |
| 1s outside the composition 1⋯1 | `ones_before_last` |
| p(n-1) < p(n) for n > 1 | `partitionCount_lt`, `partitionCount_lt_iff` |

The strict inequality fails at n = 1, where p(0) = p(1) = 1. With p(n) = 0 for n < 0 it
also holds at n = 0, so its exact integer domain is n = 0 or n > 1.
-/

namespace Thesis.PartitionTheory

open Thesis.IRC

/-! ## Adding a part 1 -/

/-- Add one part equal to 1. -/
def addOne {n : Nat} (p : Nat.Partition n) : Nat.Partition (n + 1) where
  parts := 1 ::ₘ p.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | h
    · exact Nat.one_pos
    · exact p.parts_pos h
  parts_sum := by rw [Multiset.sum_cons, p.parts_sum, Nat.add_comm]

theorem addOne_injective (n : Nat) : Function.Injective (addOne (n := n)) := by
  intro p q h
  apply Nat.Partition.ext
  have e : 1 ::ₘ p.parts = 1 ::ₘ q.parts := congrArg Nat.Partition.parts h
  exact (Multiset.cons_inj_right 1).mp e

/-- The partitions reached by `addOne` are exactly those with a part 1. -/
theorem mem_range_addOne {n : Nat} (p : Nat.Partition (n + 1)) :
    p ∈ Set.range (addOne (n := n)) ↔ 1 ∈ p.parts := by
  constructor
  · rintro ⟨q, rfl⟩
    exact Multiset.mem_cons_self 1 q.parts
  · intro h
    have e := Multiset.cons_erase h
    refine ⟨⟨p.parts.erase 1, fun hi => p.parts_pos (Multiset.mem_of_mem_erase hi), ?_⟩,
      Nat.Partition.ext e⟩
    have s := congrArg Multiset.sum e
    rw [Multiset.sum_cons, p.parts_sum] at s
    omega

/-! ## The total number of ones -/

theorem total_ones_succ (n : Nat) :
    ∑ p : Nat.Partition (n + 1), p.parts.count 1 =
      ∑ p : Nat.Partition n, p.parts.count 1 + partitionCount n := by
  have h := Fintype.sum_of_injective (addOne (n := n)) (addOne_injective n)
    (fun p => p.parts.count 1 + 1) (fun p => p.parts.count 1)
    (fun p hp => Multiset.count_eq_zero.mpr fun h => hp ((mem_range_addOne p).mpr h))
    (fun p => (Multiset.count_cons_self 1 p.parts).symm)
  rw [← h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one]
  rfl

/-- The number of ones in all partitions of n is p(0) + ⋯ + p(n-1), for every n ≥ 0. -/
theorem total_ones (n : Nat) :
    ∑ p : Nat.Partition n, p.parts.count 1 = ∑ j ∈ Finset.range n, partitionCount j := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun p _ => Multiset.count_eq_zero.mpr fun h => ?_
    have := Multiset.le_sum_of_mem h
    rw [p.parts_sum] at this
    omega
  | succ n ih => rw [total_ones_succ, ih, Finset.sum_range_succ]

private theorem sum_range_printed {n : Nat} (hn : 0 < n) (f : Nat → Nat) :
    ∑ j ∈ Finset.range n, f j = f 0 + ∑ x ∈ Finset.Icc 1 (n - 1), f x := by
  have e : Finset.Icc 1 (n - 1) = Finset.Ico (0 + 1) n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [e, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]

/-- Lines 1546–1549: the total is 1 + p(1) + ⋯ + p(n-1) for positive n. -/
theorem total_ones_printed {n : Nat} (hn : 0 < n) :
    ∑ p : Nat.Partition n, p.parts.count 1 =
      1 + ∑ x ∈ Finset.Icc 1 (n - 1), partitionCount x := by
  rw [total_ones, sum_range_printed hn fun j => partitionCount j]
  exact congrArg (· + _) A_zero.2

/-- The same total over ascending compositions. -/
theorem ascending_ones {n : Nat} (hn : 0 < n) :
    ∑ l ∈ ascendingFinset n 1, l.count 1 = 1 + ∑ x ∈ Finset.Icc 1 (n - 1), partitionCount x := by
  rw [← total_ones_printed hn, ← sum_ascending_parts hn fun s => s.count 1]
  exact Finset.sum_congr rfl fun l _ => (Multiset.coe_count 1 l).symm

/-- The same total over descending compositions. -/
theorem descending_ones {n : Nat} (hn : 0 < n) :
    ∑ l ∈ descendingFinset n, l.count 1 = 1 + ∑ x ∈ Finset.Icc 1 (n - 1), partitionCount x := by
  rw [sum_descending, ← ascending_ones hn]
  exact Finset.sum_congr rfl fun l _ => List.count_reverse

theorem isDescending_replicate_one {n : Nat} (hn : 0 < n) :
    IsDescending n (List.replicate n 1) := by
  refine ⟨⟨?_, by simp, ?_⟩, ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro x hx
    have := List.eq_of_mem_replicate hx
    omega
  · exact List.pairwise_replicate.mpr (Or.inr (Nat.le_refl 1))

/-- Lines 1544–1550: removing the all-ones composition from the descending set removes n ones. -/
theorem ones_before_last {n : Nat} (hn : 0 < n) :
    ((∑ l ∈ descendingFinset n \ {List.replicate n 1}, l.count 1 : Nat) : Int) =
      1 - n + (∑ x ∈ Finset.Icc 1 (n - 1), partitionCount x : Nat) := by
  have mem := mem_descendingFinset.mpr (isDescending_replicate_one hn)
  have split := Finset.add_sum_erase (descendingFinset n) (fun l => l.count 1) mem
  rw [descending_ones hn] at split
  simp only [List.count_replicate_self] at split
  rw [Finset.sdiff_singleton_eq_erase]
  omega

/-! ## Growth of p -/

private theorem card_le (n : Nat) : partitionCount n ≤ partitionCount (n + 1 : Nat) :=
  Fintype.card_le_of_injective (addOne (n := n)) (addOne_injective n)

/-- For n ≥ 1 the partition of n + 1 into a single part has no part 1. -/
private theorem card_lt {n : Nat} (hn : 0 < n) :
    partitionCount n < partitionCount (n + 1 : Nat) := by
  refine Fintype.card_lt_of_injective_of_notMem (addOne (n := n)) (addOne_injective n)
    (b := ⟨{n + 1}, fun h => by rw [Multiset.mem_singleton.mp h]; omega,
      Multiset.sum_singleton _⟩) ?_
  rw [mem_range_addOne]
  intro h
  have := Multiset.mem_singleton.mp h
  omega

private theorem count_one : partitionCount 1 = 1 := by
  rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, ← C_id_eq_partitionCount (by decide),
    C_diagonal id 1 (by decide)]

/-- Lines 754–755, for all n > 1. -/
theorem partitionCount_lt {n : Nat} (hn : 1 < n) :
    partitionCount ((n : Int) - 1) < partitionCount n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [show ((k + 1 : Nat) : Int) - 1 = k by omega]
  exact card_lt (by omega)

/-- The inequality over the integers, with p zero on negative arguments. -/
theorem partitionCount_lt_iff (n : Int) :
    partitionCount (n - 1) < partitionCount n ↔ n = 0 ∨ 1 < n := by
  match n with
  | .negSucc k =>
    refine iff_of_false ?_ (by omega)
    exact Nat.not_lt_zero _
  | .ofNat 0 =>
    refine iff_of_true ?_ (Or.inl rfl)
    exact A_zero.2 ▸ Nat.one_pos
  | .ofNat 1 =>
    refine iff_of_false ?_ (by simp)
    change ¬ partitionCount 0 < partitionCount 1
    rw [count_one, A_zero.2]
    decide
  | .ofNat (k + 2) =>
    refine iff_of_true (partitionCount_lt (n := k + 2) (by omega)) (Or.inr ?_)
    change (1 : Int) < ((k + 2 : Nat) : Int)
    omega

/-- p is nondecreasing on all integers. -/
theorem partitionCount_le_succ (n : Int) : partitionCount n ≤ partitionCount (n + 1) := by
  match n with
  | .negSucc k => exact Nat.zero_le _
  | .ofNat k => exact card_le k

theorem partitionCount_strict {a b : Nat} (ha : 0 < a) (hab : a < b) :
    partitionCount a < partitionCount b := by
  induction b, hab using Nat.le_induction with
  | base => exact card_lt ha
  | succ b hb ih => exact ih.trans (card_lt (by omega))

end Thesis.PartitionTheory
