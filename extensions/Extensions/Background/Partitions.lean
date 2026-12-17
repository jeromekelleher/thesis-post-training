module

public import Extensions.Background.Compositions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Ascending compositions and partitions

Copied from the thesis library at commit c2d415c, keeping only what the extensions use. The
statements and proofs are unchanged. The root namespace is `Extensions` in place of `Thesis`.
-/

/-! ### From `lean/Thesis/Partitions.lean` -/

namespace Extensions

/-- The thesis extends the partition function by zero below zero. -/
def partitionCount : Int → Nat
  | .ofNat n => Fintype.card (Nat.Partition n)
  | .negSucc _ => 0

end Extensions

/-! ### From `lean/Thesis/PartitionTheory/Basic.lean` -/

namespace Extensions.PartitionTheory

open Extensions.IRC

/-- `def-ascending-composition`: positive parts with total n and a_1 ≤ ⋯ ≤ a_k. -/
def IsAscending (n : Nat) (l : List Nat) : Prop := IsComposition n l ∧ l.Pairwise (· ≤ ·)

/-- All ascending compositions of n. -/
def ascendingSet (n : Nat) : Set (List Nat) := {l | IsAscending n l}

/-- Ascending compositions of n whose first part is at least m. -/
def ascendingFrom (n m : Nat) : Set (List Nat) := {l | IsAscending n l ∧ m ≤ l.headD 0}

/-- A(n) -/
noncomputable def A (n : Nat) : Nat := (ascendingSet n).ncard

/-- A(n, m) -/
noncomputable def AFrom (n m : Nat) : Nat := (ascendingFrom n m).ncard

theorem adjacent_id_iff (l : List Nat) : Adjacent id l ↔ l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [Adjacent]
  | cons a t ih =>
    cases t with
    | nil => simp [Adjacent]
    | cons b bs =>
      change (a ≤ b ∧ Adjacent id (b :: bs)) ↔ _
      rw [ih, List.pairwise_cons (a := a)]
      constructor
      · rintro ⟨hab, h⟩
        refine ⟨fun x hx => ?_, h⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hab
        · exact hab.trans ((List.pairwise_cons.mp h).1 x hx)
      · exact fun h => ⟨h.1 b (by simp), h.2⟩

/-- Ascending compositions are the compositions restricted by the identity function. -/
theorem isAscending_iff_isIRC (n : Nat) (l : List Nat) : IsAscending n l ↔ IsIRC id n l := by
  rw [isIRC_iff_composition, adjacent_id_iff, IsAscending]

theorem mem_ascendingFrom_iff (n m : Nat) (l : List Nat) :
    l ∈ ascendingFrom n m ↔ Bounded id n m l := by
  change (IsAscending n l ∧ m ≤ l.headD 0) ↔ _
  rw [isAscending_iff_isIRC, Bounded]

/-- A(n, 1) and A(n) range over the same set, since every part is positive. -/
theorem ascendingFrom_one (n : Nat) : ascendingFrom n 1 = ascendingSet n := by
  ext l
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  cases l with
  | nil => exact (h.1.1 rfl).elim
  | cons x t => exact h.1.2.2 x (by simp)

theorem AFrom_one (n : Nat) : AFrom n 1 = A n := by rw [AFrom, ascendingFrom_one, A]

/-- The ascending compositions with first part at least m, from the Chapter 3 enumeration. -/
def ascendingFinset (n m : Nat) : Finset (List Nat) := (ircs id n m).toFinset

theorem mem_ascendingFinset {n m : Nat} (hm : 0 < m) {l : List Nat} :
    l ∈ ascendingFinset n m ↔ l ∈ ascendingFrom n m := by
  rw [ascendingFinset, List.mem_toFinset, mem_ircs_iff id (fun _ h => h) n m hm,
    mem_ascendingFrom_iff]

theorem mem_ascendingFinset_one {n : Nat} {l : List Nat} :
    l ∈ ascendingFinset n 1 ↔ IsAscending n l := by
  rw [mem_ascendingFinset (by decide), ascendingFrom_one]
  rfl

theorem coe_ascendingFinset {n m : Nat} (hm : 0 < m) :
    (ascendingFinset n m : Set (List Nat)) = ascendingFrom n m := by
  ext l
  exact mem_ascendingFinset hm

/-- The count is the Chapter 3 counting function at σ = id. -/
theorem AFrom_eq_C (n : Nat) {m : Nat} (hm : 0 < m) : AFrom n m = C id n m := by
  rw [AFrom, ← coe_ascendingFinset hm, Set.ncard_coe_finset]
  rfl

/-- Forget the order of the parts. -/
def toPartition {n : Nat} {l : List Nat} (h : IsComposition n l) : Nat.Partition n :=
  ⟨l, fun hx => h.2.2 _ hx, by simpa using h.2.1⟩

/-- Writing the parts of a partition of positive n in order gives a composition. -/
theorem isComposition_of_coe {n : Nat} (hn : 0 < n) (p : Nat.Partition n) {l : List Nat}
    (h : (l : Multiset Nat) = p.parts) : IsComposition n l := by
  have hs : l.sum = n := by rw [← Multiset.sum_coe, h, p.parts_sum]
  refine ⟨?_, hs, fun x hx => p.parts_pos (h ▸ hx)⟩
  rintro rfl
  simp at hs
  omega

theorem isAscending_sort {n : Nat} (hn : 0 < n) (p : Nat.Partition n) :
    IsAscending n (p.parts.sort (· ≤ ·)) :=
  ⟨isComposition_of_coe hn p (Multiset.sort_eq ..), Multiset.pairwise_sort ..⟩

/-- Sorting recovers an ascending list from its multiset of parts. -/
theorem sort_coe_of_ascending {l : List Nat} (h : l.Pairwise (· ≤ ·)) :
    (l : Multiset Nat).sort (· ≤ ·) = l := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ h

theorem sort_coe_of_descending {l : List Nat} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset Nat).sort (· ≥ ·) = l := by
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ h

/-- Ascending compositions of positive n correspond to Mathlib's partitions of n. The
forward map keeps the parts and forgets their order. -/
def ascendingEquiv (n : Nat) (hn : 0 < n) : ascendingSet n ≃ Nat.Partition n where
  toFun l := toPartition l.property.1
  invFun p := ⟨p.parts.sort (· ≤ ·), isAscending_sort hn p⟩
  left_inv l := Subtype.ext (sort_coe_of_ascending l.property.2)
  right_inv _ := Nat.Partition.ext (Multiset.sort_eq ..)

/-- A(n) = p(n) for positive n. -/
theorem A_eq_partitionCount {n : Nat} (hn : 0 < n) : A n = partitionCount n := by
  change _ = Fintype.card (Nat.Partition n)
  rw [A, ← Nat.card_coe_set_eq, Nat.card_congr (ascendingEquiv n hn), Nat.card_eq_fintype_card]

theorem AFrom_one_eq_partitionCount {n : Nat} (hn : 0 < n) : AFrom n 1 = partitionCount n := by
  rw [AFrom_one, A_eq_partitionCount hn]

theorem C_id_eq_partitionCount {n : Nat} (hn : 0 < n) : C id n 1 = partitionCount n := by
  rw [← AFrom_eq_C n (by decide), AFrom_one_eq_partitionCount hn]

/-- Sum a function of the ascending form over partitions or over compositions. -/
theorem sum_ascending {M : Type*} [AddCommMonoid M] {n : Nat} (hn : 0 < n) (f : List Nat → M) :
    ∑ l ∈ ascendingFinset n 1, f l = ∑ p : Nat.Partition n, f (p.parts.sort (· ≤ ·)) := by
  symm
  refine Finset.sum_bij (fun p _ => p.parts.sort (· ≤ ·)) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun p _ => mem_ascendingFinset_one.mpr (isAscending_sort hn p)
  · intro p _ q _ h
    apply Nat.Partition.ext
    rw [← Multiset.sort_eq p.parts (· ≤ ·), ← Multiset.sort_eq q.parts (· ≤ ·), h]
  · intro l hl
    have h := mem_ascendingFinset_one.mp hl
    exact ⟨toPartition h.1, Finset.mem_univ _, sort_coe_of_ascending h.2⟩

/-- `eqn-sac-5-example`, in the printed order. -/
theorem ascending_five : ircs id 5 1 =
    [[1, 1, 1, 1, 1], [1, 1, 1, 2], [1, 1, 3], [1, 2, 2], [1, 4], [2, 3], [5]] := by
  simp [ircs]

end Extensions.PartitionTheory

/-! ### From `lean/Thesis/PartitionTheory/LastParts.lean` -/

namespace Extensions.PartitionTheory

open Extensions.IRC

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

/-- A nonempty list is a singleton or ends in a pair. -/
theorem singleton_or_pair {l : List Nat} (h : l ≠ []) :
    (∃ z, l = [z]) ∨ ∃ front a z, l = front ++ [a, z] := by
  by_cases h2 : 2 ≤ l.length
  · exact Or.inr (Terminal.exists_last_pair h2)
  · have := List.length_pos_iff.mpr h
    exact Or.inl (List.length_eq_one_iff.mp (by omega))

/-- The largest part of a partition, or 0 if there are no parts. -/
def largest {n : Nat} (p : Nat.Partition n) : Nat := (p.parts.sort (· ≥ ·)).getD 0 0

/-- The second largest part with multiplicity, or 0 if there are fewer than two parts. -/
def secondLargest {n : Nat} (p : Nat.Partition n) : Nat := (p.parts.sort (· ≥ ·)).getD 1 0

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

end Extensions.PartitionTheory
