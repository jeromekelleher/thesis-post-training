module

public import Thesis.IRC.Enumeration

@[expose] public section

/-!
# Single steps of the enumeration

These lemmas unfold `ircs` once. They concern the enumeration alone, so the generators and
LexMin can share them without importing each other. `Thesis.RecGen` keeps its earlier names
for the same statements.
-/

namespace Thesis.IRC

/-- Below the total, split the enumeration by whether the first part equals m. -/
theorem ircs_eq_append (σ : Nat → Nat) (n m : Nat) (h : 0 < m ∧ m < n) :
    ircs σ n m =
      (ircs σ (n - m) (σ m)).map (m :: ·) ++ ircs σ n (m + 1) := by
  rw [ircs]
  simp [h.1, h.2]

/-- No composition of n has a first part above n. -/
theorem ircs_eq_nil (σ : Nat → Nat) (n m : Nat) (h : n < m) :
    ircs σ n m = [] := by
  rw [ircs]
  simp [show ¬(0 < m ∧ m < n) by omega, show ¬(0 < m ∧ m = n) by omega]

/-- For a nondecreasing restriction, only [n] remains once m cannot be followed by σ(m). -/
theorem ircs_eq_singleton (σ : Nat → Nat)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n)
    (h : ¬(0 < m ∧ m < n ∧ m + σ m ≤ n)) :
    ircs σ n m = [[n]] := by
  by_cases hlt : m < n
  · have hs : n - m < σ m := by omega
    have hstep : σ m ≤ σ (m + 1) := hmono m (m + 1) hm (by omega)
    have ih : ircs σ n (m + 1) = [[n]] :=
      ircs_eq_singleton σ hmono n (m + 1) (by omega) (by omega) (by omega)
    rw [ircs_eq_append σ n m ⟨hm, hlt⟩]
    simp [ircs_eq_nil σ (n - m) (σ m) hs, ih]
  · have heq : m = n := by omega
    subst n
    rw [ircs]
    simp [hm]
termination_by n - m

end Thesis.IRC
