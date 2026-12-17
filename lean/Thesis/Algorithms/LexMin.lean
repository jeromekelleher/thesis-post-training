module

public import Thesis.IRC.EnumerationSteps

@[expose] public section

namespace Thesis.LexMin

open Thesis.IRC

/-- The lexicographic minimum uses the first differing part, including the final
position of the shorter composition (the corrected order in thesis erratum 4). -/
def IsMinimum (σ : Nat → Nat) (n m : Nat) (l : List Nat) : Prop :=
  Bounded σ n m l ∧ ∀ r, Bounded σ n m r → l = r ∨ List.Lex (· < ·) l r

/-- Two least elements of the same set agree. -/
theorem isMinimum_unique {σ : Nat → Nat} {n m : Nat} {a b : List Nat}
    (ha : IsMinimum σ n m a) (hb : IsMinimum σ n m b) : a = b := by
  rcases ha.2 b hb.1 with eq | lt
  · exact eq
  rcases hb.2 a ha.1 with eq | gt
  · exact eq.symm
  exact absurd (List.lt_trans (α := Nat) lt gt) (List.lt_irrefl a)

/-- The Chapter 4 recurrence. The positivity check makes the recursion total on Nat. -/
def greedy (σ : Nat → Nat) (n m : Nat) : List Nat :=
  if _h : 0 < m ∧ m + σ m ≤ n then
    m :: greedy σ (n - m) (σ m)
  else [n]
termination_by n
decreasing_by omega

theorem greedy_first (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n) :
    ∃ rest, ircs σ n m = greedy σ n m :: rest := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    by_cases hc : 0 < m ∧ m < n ∧ m + σ m ≤ n
    · obtain ⟨h0, h1, h2⟩ := hc
      have hs := hpos m h0
      obtain ⟨rest, hr⟩ := ih (n - m) (by omega) (σ m) hs (by omega)
      refine ⟨rest.map (m :: ·) ++ ircs σ n (m+1), ?_⟩
      have this : 0 < m ∧ m + σ m ≤ n := ⟨h0, h2⟩
      have hg : greedy σ n m = m :: greedy σ (n - m) (σ m) := by
        conv_lhs => rw [greedy]
        rw [dite_eq_left this]
      rw [ircs_eq_append σ n m ⟨h0, h1⟩, hg, hr]
      simp
    · have this : ¬(0 < m ∧ m + σ m ≤ n) := by
        intro ⟨a, b⟩
        have := hpos m a
        exact hc ⟨a, by omega, b⟩
      have hg : greedy σ n m = [n] := by
        conv_lhs => rw [greedy]
        rw [dite_eq_right this]
      rw [ircs_eq_singleton σ hmono n m hm hmn hc, hg]
      exact ⟨[], rfl⟩

/-- The sorted enumeration gives a reference minimum even when σ decreases. -/
def minimum? (σ : Nat → Nat) (n m : Nat) : Option (List Nat) := (ircs σ n m).head?

private theorem first_isMinimum (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    {n m : Nat} (hm : 0 < m) {l : List Nat} {rest : List (List Nat)}
    (hr : ircs σ n m = l :: rest) : IsMinimum σ n m l := by
  have sorted := ircs_pairwise_lex σ hpos n m hm
  rw [hr] at sorted
  refine ⟨(mem_ircs_iff σ hpos n m hm _).mp (by rw [hr]; exact List.mem_cons_self), ?_⟩
  intro r hb
  have member := (mem_ircs_iff σ hpos n m hm r).mpr hb
  rw [hr, List.mem_cons] at member
  exact member.elim (fun h => Or.inl h.symm) (fun h => Or.inr ((List.pairwise_cons.mp sorted).1 r h))

/-- The minimum exists on the definition's full domain of positive restrictions. -/
theorem minimum_exists (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n) :
    ∃ l, minimum? σ n m = some l ∧ IsMinimum σ n m l := by
  have single : Bounded σ n m [n] := ⟨(bounded_singleton σ (show 0 < n by omega)).1, hmn⟩
  have mem := (mem_ircs_iff σ hpos n m hm [n]).mpr single
  cases hr : ircs σ n m with
  | nil => simp [hr] at mem
  | cons l rest => exact ⟨l, by simp [minimum?, hr], first_isMinimum σ hpos hm hr⟩

/-- The greedy recurrence satisfies the mathematical minimum specification. -/
theorem greedy_minimum (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n) : IsMinimum σ n m (greedy σ n m) := by
  obtain ⟨rest, hr⟩ := greedy_first σ hpos hmono n m hm hmn
  exact first_isMinimum σ hpos hm hr

/-- Any composition satisfying the minimum specification equals the recurrence value. -/
theorem greedy_unique (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n) {l : List Nat} (hl : IsMinimum σ n m l) :
    l = greedy σ n m :=
  isMinimum_unique hl (greedy_minimum σ hpos hmono n m hm hmn)

/-- The live array prefix ends just before the listing's cursor k.
A push writes the next cell. The subtraction uses the newly assigned x = σ(old x).
Fuel bounds the number of writes, including the last write of x+y. -/
def loop (σ : Nat → Nat) : Nat → Nat → Nat → Array Nat → Option (Array Nat)
  | 0, _, _, _ => none
  | fuel + 1, x, y, buf =>
    if σ x ≤ y then
      let next := σ x
      loop σ fuel next (y - next) (buf.push x)
    else some (buf.push (x + y))

def run (σ : Nat → Nat) (n m : Nat) : Option (List Nat) :=
  if 0 < m ∧ m ≤ n then (loop σ n m (n - m) #[]).map Array.toList else none

/-- Enough fuel suffices from any live array prefix. The loop appends precisely
the value of the recurrence on the remaining total x+y. -/
theorem loop_refines (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (fuel x y : Nat) (buf : Array Nat) (hx : 0 < x) (hf : x + y ≤ fuel) :
    (loop σ fuel x y buf).map Array.toList =
      some (buf.toList ++ greedy σ (x + y) x) := by
  induction fuel generalizing x y buf with
  | zero => omega
  | succ fuel ih =>
    rw [greedy]
    by_cases h : σ x ≤ y
    · have hg : 0 < x ∧ x + σ x ≤ x + y := ⟨hx, by omega⟩
      have step := ih (σ x) (y - σ x) (buf.push x) (hpos x hx) (by omega)
      simp only [loop, ite_eq_left h, dite_eq_left hg]
      simpa [show σ x + (y - σ x) = y by omega, List.append_assoc] using step
    · simp [loop, h]

/-- The iterative listing terminates and returns the recurrence value. -/
theorem run_eq_greedy (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n) : run σ n m = some (greedy σ n m) := by
  have total : m + (n - m) = n := by omega
  simpa [run, hm, hmn, total] using loop_refines σ hpos n m (n - m) #[] hm (by omega)

/-- The listing computes the same value as the independently specified minimum. -/
theorem run_eq_minimum (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n) : run σ n m = minimum? σ n m := by
  obtain ⟨rest, hr⟩ := greedy_first σ hpos hmono n m hm hmn
  rw [run_eq_greedy σ hpos n m hm hmn, minimum?, hr]
  rfl

/-- For positive, nondecreasing restrictions the listing returns the lexicographically
least admissible composition with initial part at least m. -/
theorem correct (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n) :
    ∃ l, run σ n m = some l ∧ IsMinimum σ n m l :=
  ⟨_, run_eq_greedy σ hpos n m hm hmn, greedy_minimum σ hpos hmono n m hm hmn⟩

end Thesis.LexMin
