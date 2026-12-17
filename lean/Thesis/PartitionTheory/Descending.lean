module

public import Thesis.PartitionTheory.Basic

@[expose] public section

/-!
# Counting descending compositions by their first part

Source: `thesis/gap/gap.tex`, lines 147–184 and 546–557.

| Source | Declarations |
|---|---|
| D(n) = ∑_{m=1}^{n} D(n, m), line 184 | `D_eq_sum` |
| D(n, n) = D(n, 1) = 1 | `DFirst_self`, `DFirst_one` |
| `eqn-ndcf` | `DFirst_recurrence` |
| D(n, m) = 0 for m > n | `DFirst_above` |
| D(2n, n) = p(n), D(2n-1, n) = p(n-1), lines 698–708 | `DFirst_add` |
-/

namespace Thesis.PartitionTheory

open Thesis.IRC

/-- The descending compositions of n, by reversing the ascending enumeration. -/
def descendingFinset (n : Nat) : Finset (List Nat) :=
  (ascendingFinset n 1).image List.reverse

theorem mem_descendingFinset {n : Nat} {l : List Nat} :
    l ∈ descendingFinset n ↔ IsDescending n l := by
  rw [descendingFinset, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (isDescending_reverse n t).mpr (mem_ascendingFinset_one.mp ht)
  · exact fun h => ⟨l.reverse, mem_ascendingFinset_one.mpr ((isAscending_reverse n l).mpr h),
      List.reverse_reverse l⟩

theorem sum_descending {M : Type*} [AddCommMonoid M] (n : Nat) (f : List Nat → M) :
    ∑ l ∈ descendingFinset n, f l = ∑ l ∈ ascendingFinset n 1, f l.reverse :=
  Finset.sum_image fun _ _ _ _ h => List.reverse_injective h

theorem D_eq_card (n : Nat) : D n = (descendingFinset n).card := by
  rw [D, ← Set.ncard_coe_finset]
  congr 1
  ext l
  exact mem_descendingFinset.symm

/-- The compositions counted by D(n, m) as a filtered finite set. -/
theorem DFirst_eq_card (n m : Nat) :
    DFirst n m = ((descendingFinset n).filter fun l => l.head? = some m).card := by
  rw [DFirst, ← Set.ncard_coe_finset]
  congr 1
  ext l
  rw [Finset.mem_coe, Finset.mem_filter, mem_descendingFinset]
  rfl

private theorem head_iff {l : List Nat} (h : l ≠ []) (m : Nat) :
    l.headD 0 = m ↔ l.head? = some m := by
  cases l with
  | nil => exact (h rfl).elim
  | cons x t => simp

private theorem head_range {n : Nat} {l : List Nat} (h : IsDescending n l) :
    1 ≤ l.headD 0 ∧ l.headD 0 ≤ n := by
  refine ⟨?_, h.1.2.1 ▸ headD_le_sum l⟩
  cases l with
  | nil => exact (h.1.1 rfl).elim
  | cons x t => exact h.1.2.2 x (by simp)

/-- Group a finite set of descending compositions by the first part. -/
private theorem card_by_head (n k : Nat) (s : Finset (List Nat))
    (hs : ∀ l, l ∈ s ↔ IsDescending n l ∧ l.headD 0 ≤ k) :
    s.card = ∑ x ∈ Finset.Icc 1 (min k n), DFirst n x := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun l => l.headD 0) (t := Finset.Icc 1 (min k n))]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [DFirst_eq_card]
    congr 1
    ext l
    rw [Finset.mem_filter, Finset.mem_filter, hs, mem_descendingFinset]
    have hxk := Finset.mem_Icc.mp hx
    constructor
    · exact fun h => ⟨h.1.1, (head_iff h.1.1.1.1 x).mp h.2⟩
    · intro h
      have e := (head_iff h.1.1.1 x).mpr h.2
      exact ⟨⟨h.1, by omega⟩, e⟩
  · intro l hl
    have h := (hs l).mp hl
    have r := head_range h.1
    have bounds : 1 ≤ l.headD 0 ∧ l.headD 0 ≤ min k n := by omega
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr bounds)

/-- Line 184: every descending composition has a first part between 1 and n. -/
theorem D_eq_sum (n : Nat) : D n = ∑ m ∈ Finset.Icc 1 n, DFirst n m := by
  have h := card_by_head n n (descendingFinset n) fun l => by
    rw [mem_descendingFinset]
    exact ⟨fun h => ⟨h, (head_range h).2⟩, And.left⟩
  rw [D_eq_card, h, Nat.min_self]

/-- Prefixing m to a descending composition of n keeps the order exactly when its first
part is at most m. -/
theorem isDescending_cons {n m : Nat} (hm : 0 < m) {t : List Nat} (ht : t ≠ []) :
    IsDescending (n + m) (m :: t) ↔ IsDescending n t ∧ t.headD 0 ≤ m := by
  cases t with
  | nil => exact (ht rfl).elim
  | cons x xs =>
    simp only [IsDescending, IsComposition, List.sum_cons, List.forall_mem_cons,
      List.pairwise_cons, List.headD_cons, ne_eq, List.cons_ne_nil, not_false_eq_true, true_and]
    constructor
    · rintro ⟨⟨hs, _, hx, hxs⟩, ⟨hmx, _⟩, ho, hp⟩
      exact ⟨⟨⟨by omega, hx, hxs⟩, ho, hp⟩, hmx⟩
    · rintro ⟨⟨⟨hs, hx, hxs⟩, ho, hp⟩, hmx⟩
      exact ⟨⟨by omega, hm, hx, hxs⟩, ⟨hmx, fun y hy => (ho y hy).trans hmx⟩, ho, hp⟩

/-- Removing the first part. The remaining total n is positive. -/
theorem DFirst_eq_tail_card {n m : Nat} (hn : 0 < n) (hm : 0 < m) :
    DFirst (n + m) m = ((descendingFinset n).filter fun t => t.headD 0 ≤ m).card := by
  rw [DFirst_eq_card, ← Finset.card_image_of_injective
    ((descendingFinset n).filter fun t => t.headD 0 ≤ m) (List.cons_injective (a := m))]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_image, mem_descendingFinset]
  constructor
  · rintro ⟨hl, hh⟩
    cases l with
    | nil => simp at hh
    | cons x t =>
      obtain rfl : x = m := by simpa using hh
      have ht : t ≠ [] := by
        rintro rfl
        have := hl.1.2.1
        simp at this
        omega
      exact ⟨t, (isDescending_cons hm ht).mp hl, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(isDescending_cons hm ht.1.1.1).mpr ht, rfl⟩

/-- `eqn-ndcf` for 0 < m < n. The boundary values are `DFirst_self` and `DFirst_one`. -/
theorem DFirst_recurrence {n m : Nat} (hm : 0 < m) (hmn : m < n) :
    DFirst n m = ∑ x ∈ Finset.Icc 1 (min m (n - m)), DFirst (n - m) x := by
  have h := DFirst_eq_tail_card (n := n - m) (by omega) hm
  rw [Nat.sub_add_cancel hmn.le] at h
  rw [h]
  exact card_by_head (n - m) m _ fun l => by rw [Finset.mem_filter, mem_descendingFinset]

theorem DFirst_above {n m : Nat} (h : n < m) : DFirst n m = 0 := by
  rw [DFirst_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro l hl hh
  have hd := mem_descendingFinset.mp hl
  have := (head_range hd).2
  have := (head_iff hd.1.1 m).mpr hh
  omega

theorem DFirst_self {n : Nat} (hn : 0 < n) : DFirst n n = 1 := by
  have e : descendingFirst n n = {[n]} := by
    ext l
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hh⟩
      cases l with
      | nil => simp at hh
      | cons x t =>
        obtain rfl : x = n := by simpa using hh
        cases t with
        | nil => rfl
        | cons y ys =>
          have hs := h.1.2.1
          have hy := h.1.2.2 y (by simp)
          simp only [List.sum_cons] at hs
          omega
    · rintro rfl
      exact ⟨⟨⟨by simp, by simp, by simpa using hn⟩, by simp⟩, rfl⟩
  rw [DFirst, e, Set.ncard_singleton]

theorem DFirst_one {n : Nat} (hn : 0 < n) : DFirst n 1 = 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      exact DFirst_self (by decide)
    · rw [DFirst_recurrence (by decide) (by omega), Nat.add_sub_cancel,
        Nat.min_eq_left (by omega), Finset.Icc_self, Finset.sum_singleton, ih (by omega)]

/-- Lines 698–708, for every positive total n up to the fixed first part m. The thesis uses
m = n for D(2n, n) = p(n), and total n - 1 for D(2n - 1, n) = p(n - 1). -/
theorem DFirst_add {n m : Nat} (hn : 0 < n) (hnm : n ≤ m) :
    DFirst (n + m) m = partitionCount n := by
  rw [DFirst_eq_tail_card hn (by omega), Finset.filter_true_of_mem, ← D_eq_card,
    D_eq_partitionCount hn]
  intro l hl
  exact (head_range (mem_descendingFinset.mp hl)).2.trans hnm

end Thesis.PartitionTheory
