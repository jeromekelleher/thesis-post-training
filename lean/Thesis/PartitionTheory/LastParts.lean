module

public import Thesis.PartitionTheory.Terminal

@[expose] public section

/-!
# The largest and second largest parts

Source: `thesis/gap/gap.tex`, lines 1318–1335 and 2239–2249. For an ascending composition,
`last` and `penult` are a_k and a_{k-1}. A singleton has `penult` zero, which is the
convention obtained in the thesis by prefixing 0 to every composition (lines 1318–1329).

`cor_nnac_partitions` is the conventional form of `cor-nnac` (lines 2241–2245): the
partitions of n with 2x > y, for largest part y and second largest part x, are counted by
p(n-2). It is stated for Mathlib's partitions.
-/

namespace Thesis.PartitionTheory

open Thesis.IRC

/-- The last part a_k. -/
def last (l : List Nat) : Nat := l.reverse.getD 0 0

/-- The second last part a_{k-1}, or 0 for a singleton. -/
def penult (l : List Nat) : Nat := l.reverse.getD 1 0

theorem last_append_pair (front : List Nat) (a z : Nat) : last (front ++ [a, z]) = z := by
  simp [last]

theorem penult_append_pair (front : List Nat) (a z : Nat) : penult (front ++ [a, z]) = a := by
  simp [penult]

theorem last_singleton (z : Nat) : last [z] = z := rfl

theorem penult_singleton (z : Nat) : penult [z] = 0 := rfl

/-- The two parts are the printed entries a_{k-1} and a_k whenever k ≥ 2. -/
theorem last_two_eq {l : List Nat} (h : 2 ≤ l.length) :
    penult l = l[l.length - 2] ∧ last l = l[l.length - 1] := by
  obtain ⟨front, a, z, rfl⟩ := Terminal.exists_last_pair h
  rw [penult_append_pair, last_append_pair]
  simp

/-- A nonempty list is a singleton or ends in a pair. -/
theorem singleton_or_pair {l : List Nat} (h : l ≠ []) :
    (∃ z, l = [z]) ∨ ∃ front a z, l = front ++ [a, z] := by
  by_cases h2 : 2 ≤ l.length
  · exact Or.inr (Terminal.exists_last_pair h2)
  · have := List.length_pos_iff.mpr h
    exact Or.inl (List.length_eq_one_iff.mp (by omega))

/-- Prefixing 0 does not change the last two parts in this convention. -/
theorem last_two_zero_cons {l : List Nat} (h : l ≠ []) :
    penult (0 :: l) = penult l ∧ last (0 :: l) = last l := by
  rcases singleton_or_pair h with ⟨z, rfl⟩ | ⟨front, a, z, rfl⟩
  · exact ⟨rfl, rfl⟩
  · rw [← List.cons_append]
    simp only [penult_append_pair, last_append_pair, and_self]

theorem isNonterminal_iff_lt {l : List Nat} (h : l ≠ []) :
    IsNonterminal l ↔ last l < 2 * penult l := by
  rcases singleton_or_pair h with ⟨z, rfl⟩ | ⟨front, a, z, rfl⟩
  · simp [IsNonterminal, penult_singleton]
  · rw [isNonterminal_iff, Terminal.isNonterminal_append_pair, penult_append_pair,
      last_append_pair, Nat.two_mul]
    rfl

/-! ## Partitions -/

/-- The largest part of a partition, or 0 if there are no parts. -/
def largest {n : Nat} (p : Nat.Partition n) : Nat := (p.parts.sort (· ≥ ·)).getD 0 0

/-- The second largest part with multiplicity, or 0 if there are fewer than two parts. -/
def secondLargest {n : Nat} (p : Nat.Partition n) : Nat := (p.parts.sort (· ≥ ·)).getD 1 0

/-- The two definitions say what their names state when there are at least two parts. -/
theorem largest_second_spec {n : Nat} (p : Nat.Partition n) (h : 2 ≤ p.parts.card) :
    ∃ rest : Multiset Nat, p.parts = largest p ::ₘ secondLargest p ::ₘ rest ∧
      secondLargest p ≤ largest p ∧ ∀ x ∈ rest, x ≤ secondLargest p := by
  have e := Multiset.sort_eq p.parts (· ≥ ·)
  have o := Multiset.pairwise_sort p.parts (· ≥ ·)
  have len : (p.parts.sort (· ≥ ·)).length = p.parts.card := Multiset.length_sort ..
  unfold largest secondLargest
  match hs : p.parts.sort (· ≥ ·) with
  | [] => simp [hs] at len; omega
  | [_] => simp [hs] at len; omega
  | y :: x :: rest =>
    rw [hs] at e o
    refine ⟨rest, e.symm, (List.pairwise_cons.mp o).1 x (by simp), ?_⟩
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp o).2).1

/-- With one part, which is then n, the second largest part is 0. -/
theorem largest_second_indiscrete {n : Nat} (p : Nat.Partition n) (h : p.parts = {n}) :
    largest p = n ∧ secondLargest p = 0 := by
  simp [largest, secondLargest, h]

theorem sort_ge_eq_reverse (s : Multiset Nat) : s.sort (· ≥ ·) = (s.sort (· ≤ ·)).reverse := by
  have o : (s.sort (· ≤ ·)).reverse.Pairwise (· ≥ ·) :=
    List.pairwise_reverse.mpr (Multiset.pairwise_sort s (· ≤ ·))
  have e : ((s.sort (· ≤ ·)).reverse : Multiset Nat) = s := by
    rw [Multiset.coe_reverse, Multiset.sort_eq]
  rw [← sort_coe_of_descending o, e]

theorem largest_eq_last {n : Nat} (p : Nat.Partition n) :
    largest p = last (p.parts.sort (· ≤ ·)) := by
  rw [largest, sort_ge_eq_reverse, last]

theorem secondLargest_eq_penult {n : Nat} (p : Nat.Partition n) :
    secondLargest p = penult (p.parts.sort (· ≤ ·)) := by
  rw [secondLargest, sort_ge_eq_reverse, penult]

/-- Sums over compositions of a function of the last two parts, taken over partitions. -/
theorem sum_last_two {M : Type*} [AddCommMonoid M] {n : Nat} (hn : 0 < n) (f : Nat → Nat → M) :
    ∑ l ∈ ascendingFinset n 1, f (penult l) (last l) =
      ∑ p : Nat.Partition n, f (secondLargest p) (largest p) := by
  rw [sum_ascending hn fun l => f (penult l) (last l)]
  exact Finset.sum_congr rfl fun p _ => by rw [secondLargest_eq_penult, largest_eq_last]

/-- Lines 2241–2245. The partitions of n whose largest part is less than twice the second
largest part are equinumerous with the partitions of n - 2. -/
theorem cor_nnac_partitions {n : Nat} (hn : 0 < n) :
    (Finset.univ.filter fun p : Nat.Partition n => largest p < 2 * secondLargest p).card =
      partitionCount ((n : Int) - 2) := by
  have e : nonterminalFrom n 1 =
      ((ascendingFinset n 1).filter fun l => last l < 2 * penult l : Set (List Nat)) := by
    ext l
    rw [Finset.mem_coe, Finset.mem_filter, mem_ascendingFinset (by decide)]
    exact and_congr_right fun h => isNonterminal_iff_lt h.1.1.1
  rw [← cor_nnac hn, NFrom, e, Set.ncard_coe_finset, Finset.card_filter, Finset.card_filter,
    sum_last_two hn fun x y => if y < 2 * x then 1 else 0]

end Thesis.PartitionTheory
