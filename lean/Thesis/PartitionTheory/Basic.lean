module

public import Thesis.IRC.Counting
public import Thesis.IRC.Feasibility
public import Thesis.Partitions
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Ascending and descending compositions (Chapter 5, preliminaries)

Source: `thesis/gap/gap.tex`, lines 86–216. Sets are specified by the printed order
conditions. The restriction `id` of Chapter 3 enters only through proved equivalences.

| Source | Declarations |
|---|---|
| `def-ascending-composition` | `IsAscending` |
| `def-ascending-composition-functions` | `ascendingSet`, `ascendingFrom`, `A`, `AFrom` |
| `def-descending-composition` | `IsDescending` |
| `def-descending-composition-functions` | `descendingSet`, `descendingFirst`, `D`, `DFirst` |
| the interpart restriction σ(x) = x | `isAscending_iff_isIRC`, `mem_ascendingFrom_iff` |
| one-to-one correspondences | `reverseEquiv`, `ascendingEquiv`, `descendingEquiv` |
| unique ordered forms | `existsUnique_ascending`, `existsUnique_descending` |
| p(n) = A(n) = D(n) | `A_eq_partitionCount`, `D_eq_partitionCount` |

A composition is nonempty, so the sets at n = 0 are empty although p(0) = 1. The
equalities with p are therefore stated for positive n, as in the thesis.
-/

namespace Thesis.PartitionTheory

open Thesis.IRC

/-! ## Definitions -/

/-- `def-ascending-composition`: positive parts with total n and a_1 ≤ ⋯ ≤ a_k. -/
def IsAscending (n : Nat) (l : List Nat) : Prop := IsComposition n l ∧ l.Pairwise (· ≤ ·)

/-- `def-descending-composition`: positive parts with total n and d_1 ≥ ⋯ ≥ d_k. -/
def IsDescending (n : Nat) (l : List Nat) : Prop := IsComposition n l ∧ l.Pairwise (· ≥ ·)

/-- All ascending compositions of n. -/
def ascendingSet (n : Nat) : Set (List Nat) := {l | IsAscending n l}

/-- Ascending compositions of n whose first part is at least m. -/
def ascendingFrom (n m : Nat) : Set (List Nat) := {l | IsAscending n l ∧ m ≤ l.headD 0}

/-- All descending compositions of n. -/
def descendingSet (n : Nat) : Set (List Nat) := {l | IsDescending n l}

/-- Descending compositions of n whose first part is exactly m. -/
def descendingFirst (n m : Nat) : Set (List Nat) := {l | IsDescending n l ∧ l.head? = some m}

/-- A(n) -/
noncomputable def A (n : Nat) : Nat := (ascendingSet n).ncard

/-- A(n, m) -/
noncomputable def AFrom (n m : Nat) : Nat := (ascendingFrom n m).ncard

/-- D(n) -/
noncomputable def D (n : Nat) : Nat := (descendingSet n).ncard

/-- D(n, m), with first part exactly m. The thesis definition prints |D(n, m)| as a
function of n alone; its uses have both arguments. -/
noncomputable def DFirst (n m : Nat) : Nat := (descendingFirst n m).ncard

/-! ## The restriction σ(x) = x -/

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

theorem pos_of_composition {n : Nat} {l : List Nat} (h : IsComposition n l) : 0 < n := by
  cases l with
  | nil => exact (h.1 rfl).elim
  | cons x t =>
    have hx := h.2.2 x (by simp)
    have hs := h.2.1
    rw [List.sum_cons] at hs
    omega

/-! ## Finite enumerations -/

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

theorem ascendingFrom_finite (n : Nat) {m : Nat} (hm : 0 < m) : (ascendingFrom n m).Finite :=
  coe_ascendingFinset (n := n) hm ▸ (ascendingFinset n m).finite_toSet

/-- The count is the Chapter 3 counting function at σ = id. -/
theorem AFrom_eq_C (n : Nat) {m : Nat} (hm : 0 < m) : AFrom n m = C id n m := by
  rw [AFrom, ← coe_ascendingFinset hm, Set.ncard_coe_finset]
  rfl

/-- The enumeration lists every ascending composition once, in lexicographic order. -/
theorem ascending_enumeration (n : Nat) :
    (ircs id n 1).Pairwise (List.Lex (· < ·)) ∧ ∀ l, l ∈ ircs id n 1 ↔ IsAscending n l :=
  ⟨ircs_pairwise_lex id (fun _ h => h) n 1 (by decide), fun l => by
    rw [← mem_ascendingFinset_one, ascendingFinset, List.mem_toFinset]⟩

/-! ## Ascending and descending order -/

theorem isComposition_reverse (n : Nat) (l : List Nat) :
    IsComposition n l.reverse ↔ IsComposition n l := by
  simp [IsComposition]

theorem isDescending_reverse (n : Nat) (l : List Nat) :
    IsDescending n l.reverse ↔ IsAscending n l := by
  rw [IsDescending, IsAscending, isComposition_reverse, List.pairwise_reverse]

theorem isAscending_reverse (n : Nat) (l : List Nat) :
    IsAscending n l.reverse ↔ IsDescending n l := by
  rw [← isDescending_reverse, List.reverse_reverse]

/-- Reversal is a one-to-one correspondence between the two sets. -/
def reverseEquiv (n : Nat) : ascendingSet n ≃ descendingSet n where
  toFun l := ⟨l.val.reverse, (isDescending_reverse n l.val).mpr l.property⟩
  invFun l := ⟨l.val.reverse, (isAscending_reverse n l.val).mpr l.property⟩
  left_inv l := Subtype.ext (List.reverse_reverse l.val)
  right_inv l := Subtype.ext (List.reverse_reverse l.val)

theorem A_eq_D (n : Nat) : A n = D n := Set.ncard_congr' (reverseEquiv n)

/-! ## Partitions -/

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

theorem isDescending_sort {n : Nat} (hn : 0 < n) (p : Nat.Partition n) :
    IsDescending n (p.parts.sort (· ≥ ·)) :=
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

/-- Descending compositions of positive n correspond to the same partitions. -/
def descendingEquiv (n : Nat) (hn : 0 < n) : descendingSet n ≃ Nat.Partition n where
  toFun l := toPartition l.property.1
  invFun p := ⟨p.parts.sort (· ≥ ·), isDescending_sort hn p⟩
  left_inv l := Subtype.ext (sort_coe_of_descending l.property.2)
  right_inv _ := Nat.Partition.ext (Multiset.sort_eq ..)

/-- The three correspondences agree. -/
theorem descendingEquiv_reverse (n : Nat) (hn : 0 < n) (l : ascendingSet n) :
    descendingEquiv n hn (reverseEquiv n l) = ascendingEquiv n hn l :=
  Nat.Partition.ext (Multiset.coe_reverse l.val)

/-- "There is a unique way of writing any unordered collection in ascending order." -/
theorem existsUnique_ascending {n : Nat} (hn : 0 < n) (p : Nat.Partition n) :
    ∃! l : List Nat, IsAscending n l ∧ (l : Multiset Nat) = p.parts := by
  refine ⟨_, ⟨isAscending_sort hn p, Multiset.sort_eq ..⟩, ?_⟩
  rintro l ⟨h, e⟩
  rw [← e, sort_coe_of_ascending h.2]

/-- The descending form is unique as well. -/
theorem existsUnique_descending {n : Nat} (hn : 0 < n) (p : Nat.Partition n) :
    ∃! l : List Nat, IsDescending n l ∧ (l : Multiset Nat) = p.parts := by
  refine ⟨_, ⟨isDescending_sort hn p, Multiset.sort_eq ..⟩, ?_⟩
  rintro l ⟨h, e⟩
  rw [← e, sort_coe_of_descending h.2]

/-- A(n) = p(n) for positive n. -/
theorem A_eq_partitionCount {n : Nat} (hn : 0 < n) : A n = partitionCount n := by
  change _ = Fintype.card (Nat.Partition n)
  rw [A, ← Nat.card_coe_set_eq, Nat.card_congr (ascendingEquiv n hn), Nat.card_eq_fintype_card]

/-- D(n) = p(n) for positive n. -/
theorem D_eq_partitionCount {n : Nat} (hn : 0 < n) : D n = partitionCount n := by
  rw [← A_eq_D, A_eq_partitionCount hn]

theorem AFrom_one_eq_partitionCount {n : Nat} (hn : 0 < n) : AFrom n 1 = partitionCount n := by
  rw [AFrom_one, A_eq_partitionCount hn]

theorem C_id_eq_partitionCount {n : Nat} (hn : 0 < n) : C id n 1 = partitionCount n := by
  rw [← AFrom_eq_C n (by decide), AFrom_one_eq_partitionCount hn]

/-- There is no composition of zero, so positivity cannot be dropped above. -/
theorem A_zero : A 0 = 0 ∧ partitionCount 0 = 1 := by
  refine ⟨?_, by simp [partitionCount]⟩
  have : ascendingSet 0 = ∅ := Set.eq_empty_of_forall_notMem fun l h =>
    absurd (pos_of_composition h.1) (by decide)
  rw [A, this, Set.ncard_empty]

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

/-- Sums of functions of the multiset of parts need no choice of order. -/
theorem sum_ascending_parts {M : Type*} [AddCommMonoid M] {n : Nat} (hn : 0 < n)
    (f : Multiset Nat → M) :
    ∑ l ∈ ascendingFinset n 1, f l = ∑ p : Nat.Partition n, f p.parts := by
  rw [sum_ascending hn fun l => f l]
  exact Finset.sum_congr rfl fun p _ => by rw [Multiset.sort_eq]

/-! ## Printed examples -/

/-- `eqn-sac-5-example`, in the printed order. -/
theorem ascending_five : ircs id 5 1 =
    [[1, 1, 1, 1, 1], [1, 1, 1, 2], [1, 1, 3], [1, 2, 2], [1, 4], [2, 3], [5]] := by
  simp [ircs]

end Thesis.PartitionTheory
