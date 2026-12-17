module

public import Thesis.IRC.Enumeration
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace Thesis.IRC

/-- Definition 3.1, including the positive-total convention. -/
def IsComposition (n : Nat) (l : List Nat) : Prop :=
  l ≠ [] ∧ l.sum = n ∧ ∀ x ∈ l, 0 < x

def IsKComposition (n k : Nat) (l : List Nat) := IsComposition n l ∧ l.length = k

theorem isIRC_iff_composition (σ : Nat → Nat) (n : Nat) (l : List Nat) :
    IsIRC σ n l ↔ IsComposition n l ∧ Adjacent σ l := by
  simp only [IsComposition, IsIRC]
  tauto

/-- The strict upper bound excludes the feasible singleton. -/
theorem feasible_forward (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    {n x : Nat} (hx : 0 < x) (hxn : x < n) (h : Feasible σ n x) : x + σ x ≤ n :=
  ((feasible_initial_parts σ hpos (by omega) hx).mp h).resolve_right (by omega)

theorem feasible_backward (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    {n x : Nat} (hx : 0 < x) (h : x + σ x ≤ n) : Feasible σ n x :=
  (feasible_initial_parts σ hpos (by omega) hx).mpr (Or.inl h)

/-- A strictly increasing integer baseline can absorb the loss of one
Iverson unit even when the predicate changes from true to false. -/
theorem conditional_nondecreasing (f : Nat → Nat) (P : Nat → Prop) [DecidablePred P]
    (hf : ∀ x y, 0 < x → x < y → f x < f y) {x y : Nat} (hx : 0 < x) (hxy : x ≤ y) :
    f x + (if P x then 1 else 0) ≤ f y + (if P y then 1 else 0) := by
  rcases hxy.eq_or_lt with rfl | lt
  · rfl
  · have h := hf x y hx lt
    split <;> split <;> omega

theorem contiguity (σ : Nat → Nat) (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n x y : Nat} (hx : 0 < x) (hxy : x < y) (h : n < x + σ x) : n < y + σ y := by
  have := hmono x y hx hxy.le
  omega

/-- Set equality in the thesis's corollary, expressed as its membership iff. -/
theorem only_singleton (σ : Nat → Nat) (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (stop : n < m + σ m) (l : List Nat) :
    Bounded σ n m l ↔ l = [n] := by
  constructor
  · rintro ⟨⟨hne, sum, _, adj⟩, head⟩
    cases l with
    | nil => contradiction
    | cons x t =>
      cases t with
      | nil => simpa using sum
      | cons y ys =>
        change m ≤ x at head
        have := hmono m x hm head
        have := adj.1
        simp only [List.sum_cons] at sum
        omega
  · rintro rfl
    exact ⟨(bounded_singleton σ (by omega : 0 < n)).1, hmn⟩

/-- `def-generate`. The trace contains one visit for each member and zero for
each nonmember. The definition applies to an arbitrary enumeration order. -/
def Generates (accepted : List Nat → Prop) (visits : List (List Nat)) : Prop :=
  visits.Nodup ∧ ∀ l, l ∈ visits ↔ accepted l

theorem generates_iff_counts (accepted : List Nat → Prop) [DecidablePred accepted]
    (visits : List (List Nat)) : Generates accepted visits ↔
      ∀ l, visits.count l = if accepted l then 1 else 0 := by
  constructor
  · rintro ⟨nd, mem⟩ l
    by_cases h : accepted l
    · simpa [h] using List.count_eq_one_of_mem nd ((mem l).mpr h)
    · simp [h, List.count_eq_zero.mpr (fun hl => h ((mem l).mp hl))]
  · intro counts
    constructor
    · apply List.nodup_iff_count_le_one.mpr
      intro l
      rw [counts]
      split <;> decide
    · intro l
      rw [← List.count_pos_iff, counts]
      split <;> simp_all

/-- Specialize the generation criterion to the reference enumeration, including
the thesis's unbounded first part when m = 1. -/
theorem ircs_generate (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) : Generates (Bounded σ n m) (ircs σ n m) :=
  ⟨ircs_nodup σ hpos n m hm, mem_ircs_iff σ hpos n m hm⟩

theorem ircs_generate_all (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (n : Nat) :
    Generates (IsIRC σ n) (ircs σ n 1) := by
  obtain ⟨nd, mem⟩ := ircs_generate σ hpos n 1 (by decide)
  refine ⟨nd, fun l => (mem l).trans ⟨And.left, fun h => ⟨h, ?_⟩⟩⟩
  cases l with
  | nil => exact (h.1 rfl).elim
  | cons x t => exact h.2.2.1 x (by simp)

end Thesis.IRC
