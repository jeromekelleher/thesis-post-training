module

public import Thesis.IRC.Counting

@[expose] public section

/-!
# The floor lemmas of Chapter 5

Source: `thesis/gap/gap.tex`, lines 1985–2000 and 2080–2099. Division on `Nat` is the
floor of the quotient, and on `Int` it is the floor for a positive divisor.

Erratum (lines 1996–1997). The proof of `lem-mx-leq-n-implies-x-leq-n-over-m` uses
n/m ≤ ⌊n/m⌋. This fails at n = 1, m = 2 (`printed_floor_step_false`). The step needs the
opposite inequality, `floor_step`. The lemma itself is correct.
-/

namespace Thesis.PartitionTheory

/-- `lem-mx-leq-n-implies-x-leq-n-over-m`. Only positivity of m is used. -/
theorem mul_le_iff_le_div {m : Nat} (hm : 0 < m) (x n : Nat) : m * x ≤ n ↔ x ≤ n / m := by
  rw [Nat.le_div_iff_mul_le hm, Nat.mul_comm]

/-- The inequality printed in the proof, over the rationals, is false. -/
theorem printed_floor_step_false :
    ¬ ∀ m n : Nat, 0 < m → 0 < n → (n : Rat) / m ≤ ((n / m : Nat) : Rat) := by
  intro h
  have bad : ((1 : Nat) : Rat) / (2 : Nat) ≤ ((0 : Nat) : Rat) := h 2 1 (by decide) (by decide)
  grind

/-- The inequality which the proof needs, ⌊n/m⌋ ≤ n/m, multiplied by m. -/
theorem floor_step (m n : Nat) : m * (n / m) ≤ n := Nat.mul_div_le n m

/-- `lem-x-leq-floor-n--x-m`, with an integer numerator because n - x may be negative. -/
theorem le_floor_sub_iff {m : Nat} (hm : 0 < m) (x n : Nat) :
    (x : Int) ≤ ((n : Int) - x) / m ↔ (x : Int) ≤ (n : Int) / (m + 1) := by
  rw [Int.le_ediv_iff_mul_le (by omega), Int.le_ediv_iff_mul_le (by omega), Int.mul_add]
  omega

/-- The same lemma with truncated subtraction, as used for summation bounds. -/
theorem le_floor_sub_iff_nat {m : Nat} (hm : 0 < m) (x n : Nat) :
    x ≤ (n - x) / m ↔ x ≤ n / (m + 1) := by
  rw [Nat.le_div_iff_mul_le hm, Nat.le_div_iff_mul_le (by omega), Nat.mul_add]
  have := Nat.le_mul_of_pos_right x hm
  omega

end Thesis.PartitionTheory
