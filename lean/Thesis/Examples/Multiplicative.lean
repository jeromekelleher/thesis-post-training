module

public import Thesis.Examples.Additive
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Multiplicative restrictions

Source: `thesis/irc/irc.tex`, lines 730–794 (`example/multiplicative`). The class of
composition is given by the strict inequalities γ a_j < a_{j+1}.

* `strictRatio γ x = ⌊γx⌋ + 1` represents that class for every real γ.
* `printedRatio γ x = ⌈γx⌉ + [⌈γ⌉ = γ]` is `eqn-minimum-real-quotient`. For γ ≥ 0 it
  represents the class exactly when γ is an integer or irrational
  (`printedRatio_represents_iff`). It fails at every other rational γ, for example at 3/2.
* Every constant used by Bousquet-Mélou and Eriksson lies in the valid domain
  (`printedRatio_eriksson`), so the printed example for n = 16 stands.
* `multiple r x = r x` is Hickerson's restriction.
-/

namespace Thesis.Examples

open Thesis.IRC Thesis.PartitionTheory

/-! ## The class and the corrected restriction -/

/-- The condition of the text: γ a_j < a_{j+1} for neighbouring parts. -/
def StrictRatio (γ : ℝ) (l : List Nat) : Prop :=
  ∀ (j : Nat) (h : j + 1 < l.length), γ * l[j] < l[j + 1]

/-- The corrected restriction function σ(x) = ⌊γx⌋ + 1. -/
noncomputable def strictRatio (γ : ℝ) (x : Nat) : Nat := ⌊γ * x⌋₊ + 1

/-- The restriction function printed in `eqn-minimum-real-quotient`. -/
noncomputable def printedRatio (γ : ℝ) (x : Nat) : Nat :=
  ⌈γ * x⌉₊ + (open Classical in if (⌈γ⌉ : ℝ) = γ then 1 else 0)

/-- σ represents the strict ratio γ on positive parts. -/
def Represents (σ : Nat → Nat) (γ : ℝ) : Prop :=
  ∀ a b : Nat, 0 < a → 0 < b → (σ a ≤ b ↔ γ * a < b)

/-- The corrected function represents the strict inequality for every real γ. -/
theorem strictRatio_represents (γ : ℝ) : Represents (strictRatio γ) γ := fun a b _ hb => by
  rw [strictRatio, Nat.succ_le_iff, Nat.floor_lt' (by omega)]

/-- Membership in the class of compositions, for every real γ. -/
theorem strictRatio_iff (γ : ℝ) (n : Nat) (l : List Nat) :
    IsIRC (strictRatio γ) n l ↔ IsComposition n l ∧ StrictRatio γ l := by
  rw [isIRC_iff_getElem]
  refine and_congr_right fun hc => forall₂_congr fun j hj => ?_
  exact strictRatio_represents γ _ _ (hc.2.2 _ (List.getElem_mem _))
    (hc.2.2 _ (List.getElem_mem _))

/-- Any function representing γ gives the same compositions. -/
theorem represents_iff {σ : Nat → Nat} {γ : ℝ} (h : Represents σ γ) (n : Nat) (l : List Nat) :
    IsIRC σ n l ↔ IsComposition n l ∧ StrictRatio γ l := by
  rw [isIRC_iff_getElem]
  refine and_congr_right fun hc => forall₂_congr fun j hj => ?_
  exact h _ _ (hc.2.2 _ (List.getElem_mem _)) (hc.2.2 _ (List.getElem_mem _))

theorem strictRatio_pos (γ : ℝ) (x : Nat) : 0 < strictRatio γ x := Nat.succ_pos _

theorem strictRatio_nondecreasing {γ : ℝ} (hγ : 0 ≤ γ) : Nondecreasing (strictRatio γ) :=
  fun _ _ _ hab => Nat.succ_le_succ
    (Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) hγ))

/-- On the thesis's domain γ ≥ 1 every part is larger than its predecessor. -/
theorem lt_strictRatio {γ : ℝ} (hγ : 1 ≤ γ) (x : Nat) : x < strictRatio γ x :=
  Nat.lt_succ_of_le (Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg x) hγ))

/-- At γ = 1 the strict ratio gives the partitions into distinct parts. -/
theorem strictRatio_one : strictRatio 1 = distinct := by
  funext x
  rw [strictRatio, one_mul, Nat.floor_natCast, distinct]

/-- For γ ≥ 1 the compositions are the partitions into different parts in which the
quotient of any two parts, larger over smaller, exceeds γ. -/
noncomputable def strictRatioEquiv {γ : ℝ} (hγ : 1 ≤ γ) (n : Nat) (hn : 0 < n) :
    {l : List Nat // IsIRC (strictRatio γ) n l} ≃
      {p : Nat.Partition n // p.parts.Nodup ∧
        ∀ a ∈ p.parts, ∀ b ∈ p.parts, a < b → γ * a < b} :=
  (classEquiv _ (fun x _ => (lt_strictRatio hγ x).le) n hn).trans
    (Equiv.subtypeEquivRight fun p => by
      rw [separated_iff_of_lt _ (fun x _ => lt_strictRatio hγ x) fun _ h => p.parts_pos h]
      exact and_congr_right fun _ => forall₂_congr fun a ha => forall₂_congr fun b hb =>
        imp_congr_right fun _ =>
          strictRatio_represents γ a b (p.parts_pos ha) (p.parts_pos hb))

theorem strictRatio_feasible (γ : ℝ) {n x : Nat} (hx : 0 < x) :
    Feasible (strictRatio γ) n x ↔ x + (⌊γ * x⌋₊ + 1) ≤ n ∨ x = n :=
  feasible_general _ hx

/-! ## The exact domain of the printed formula -/

/-- For γ ≥ 0 the two functions agree at x exactly when γ is an integer or γx is not. -/
theorem printedRatio_eq_iff {γ : ℝ} (hγ : 0 ≤ γ) (x : Nat) :
    printedRatio γ x = strictRatio γ x ↔
      (∃ k : Nat, γ = k) ∨ ¬ ∃ m : Nat, γ * x = m := by
  have h0 : 0 ≤ γ * x := mul_nonneg hγ (Nat.cast_nonneg x)
  by_cases hk : ∃ k : Nat, γ = k
  · obtain ⟨k, rfl⟩ := hk
    have hc : ((⌈(k : ℝ)⌉ : ℤ) : ℝ) = k := by rw [Int.ceil_natCast]; simp
    refine ⟨fun _ => Or.inl ⟨k, rfl⟩, fun _ => ?_⟩
    rw [printedRatio, strictRatio, ite_eq_left hc, ← Nat.cast_mul, Nat.ceil_natCast,
      Nat.floor_natCast]
  · have hc : ¬ ((⌈γ⌉ : ℤ) : ℝ) = γ := fun h => hk
      ⟨⌈γ⌉.toNat, by
        have hz : (0 : ℤ) ≤ ⌈γ⌉ := Int.ceil_nonneg hγ
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hz, h]⟩
    rw [printedRatio, strictRatio, ite_eq_right hc, Nat.add_zero]
    constructor
    · intro h
      refine Or.inr ?_
      rintro ⟨m, hm⟩
      rw [hm, Nat.ceil_natCast, Nat.floor_natCast] at h
      omega
    · rintro (h | h)
      · exact (hk h).elim
      · refine le_antisymm (Nat.ceil_le_floor_add_one _) (Nat.succ_le_of_lt ?_)
        refine lt_of_le_of_ne (Nat.floor_le_ceil _) fun he => h ⟨⌊γ * x⌋₊, ?_⟩
        exact le_antisymm (he ▸ Nat.le_ceil _) (Nat.floor_le h0)

/-- The printed formula represents γ exactly when no positive multiple fails. -/
theorem printedRatio_represents_iff_eq {γ : ℝ} (hγ : 0 ≤ γ) :
    Represents (printedRatio γ) γ ↔ ∀ x, 0 < x → printedRatio γ x = strictRatio γ x := by
  constructor
  · intro h x hx
    have hs := strictRatio_represents γ
    have hp : 0 < printedRatio γ x := by
      by_contra h0
      have hz : printedRatio γ x = 0 := by omega
      have hceil : ⌈γ * x⌉₊ = 0 := by unfold printedRatio at hz; omega
      have hcond : ¬ ((⌈γ⌉ : ℤ) : ℝ) = γ := fun hc => by
        rw [printedRatio, ite_eq_left hc] at hz
        omega
      have hx0 : (0 : ℝ) < x := Nat.cast_pos.mpr hx
      have hγ0 : γ = 0 := le_antisymm
        (nonpos_of_mul_nonpos_left (Nat.ceil_eq_zero.mp hceil) hx0) hγ
      exact hcond (by rw [hγ0]; simp)
    apply le_antisymm
    · exact (h x _ hx (strictRatio_pos γ x)).mpr
        ((hs x _ hx (strictRatio_pos γ x)).mp le_rfl)
    · exact (hs x _ hx hp).mpr ((h x _ hx hp).mp le_rfl)
  · intro h a b ha hb
    rw [h a ha]
    exact strictRatio_represents γ a b ha hb

/-- The exact domain of `eqn-minimum-real-quotient` among γ ≥ 0: integers and irrational
numbers. Its failures are the rational numbers which are not integers. -/
theorem printedRatio_represents_iff {γ : ℝ} (hγ : 0 ≤ γ) :
    Represents (printedRatio γ) γ ↔ (∃ k : Nat, γ = k) ∨ Irrational γ := by
  rw [printedRatio_represents_iff_eq hγ]
  constructor
  · intro h
    by_cases hk : ∃ k : Nat, γ = k
    · exact Or.inl hk
    · refine Or.inr ?_
      rintro ⟨q, hq⟩
      have hq0 : 0 ≤ q := by rw [← Rat.cast_nonneg (K := ℝ), hq]; exact hγ
      refine (((printedRatio_eq_iff hγ q.den).mp (h q.den q.pos)).resolve_left hk)
        ⟨q.num.toNat, ?_⟩
      have hn : (q.num.toNat : ℝ) = q.num := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
      rw [hn, ← hq]
      exact_mod_cast Rat.mul_den_eq_num q
  · intro h x hx
    refine (printedRatio_eq_iff hγ x).mpr (h.imp_right fun hi => ?_)
    rintro ⟨m, hm⟩
    exact (hi.mul_natCast (by omega : x ≠ 0)).ne_nat m hm

/-- On its valid domain the printed formula defines the intended compositions. -/
theorem printedRatio_iff {γ : ℝ} (hγ : 0 ≤ γ) (h : (∃ k : Nat, γ = k) ∨ Irrational γ)
    (n : Nat) (l : List Nat) :
    IsIRC (printedRatio γ) n l ↔ IsComposition n l ∧ StrictRatio γ l :=
  represents_iff ((printedRatio_represents_iff hγ).mpr h) n l

/-! ## The witness at γ = 3/2 -/

/-- At γ = 3/2 and x = 2 the printed function returns 3, although 3/2 · 2 < 3 is false.
The corrected function returns 4. -/
theorem three_halves_values :
    printedRatio (3 / 2) 2 = 3 ∧ strictRatio (3 / 2) 2 = 4 := by
  have hc : ¬ ((⌈(3 / 2 : ℝ)⌉ : ℤ) : ℝ) = 3 / 2 := by
    have : ⌈(3 / 2 : ℝ)⌉ = 2 := by rw [Int.ceil_eq_iff]; norm_num
    rw [this]
    norm_num
  have hm : (3 / 2 : ℝ) * (2 : Nat) = (3 : Nat) := by norm_num
  rw [printedRatio, strictRatio, ite_eq_right hc, hm, Nat.ceil_natCast, Nat.floor_natCast]
  exact ⟨rfl, rfl⟩

/-- The composition 2 + 3 of 5 satisfies the printed restriction and violates the strict
ratio. The corrected restriction rejects it. -/
theorem three_halves_witness :
    IsIRC (printedRatio (3 / 2)) 5 [2, 3] ∧ ¬ StrictRatio (3 / 2) [2, 3] ∧
      ¬ IsIRC (strictRatio (3 / 2)) 5 [2, 3] := by
  have hs : ¬ StrictRatio (3 / 2) [2, 3] := fun h => by
    have := h 0 (by decide)
    norm_num at this
  refine ⟨⟨by decide, rfl, by decide, ?_, trivial⟩, hs, fun h => hs ((strictRatio_iff _ 5 _).mp h).2⟩
  exact three_halves_values.1.le

theorem three_halves_not_represented : ¬ Represents (printedRatio (3 / 2)) (3 / 2) := fun h =>
  three_halves_witness.2.1
    ((represents_iff h 5 [2, 3]).mp three_halves_witness.1).2

/-! ## The constants of Bousquet-Mélou and Eriksson -/

/-- γ = (r + √(r² - 4)) / 2 for an integer r ≥ 2. -/
-- On the thesis domain r ≥ 2 the natural subtraction agrees with real subtraction.
noncomputable def eriksson (r : Nat) : ℝ := (r + √((r ^ 2 - 4 : Nat) : ℝ)) / 2

theorem eriksson_two : eriksson 2 = 1 := by
  rw [eriksson]
  norm_num

theorem eriksson_three : eriksson 3 = (3 + √5) / 2 := by
  rw [eriksson]
  norm_num

/-- The square root is irrational for r ≥ 3, since (r - 1)² < r² - 4 < r². -/
theorem eriksson_irrational {r : Nat} (hr : 3 ≤ r) : Irrational (eriksson r) := by
  have hs : ¬ IsSquare (r ^ 2 - 4) := by
    rintro ⟨k, hk⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
    have h1 : k * k = (3 + s) * (3 + s) - 4 := by rw [← hk, pow_two]
    have h2 : (3 + s) * (3 + s) = (2 + s) * (2 + s) + 2 * s + 5 := by ring
    have h3 : 2 + s < k := by
      by_contra hle
      have := Nat.mul_le_mul (Nat.le_of_not_lt hle) (Nat.le_of_not_lt hle)
      omega
    have h4 : k < 3 + s := by
      by_contra hle
      have := Nat.mul_le_mul (Nat.le_of_not_lt hle) (Nat.le_of_not_lt hle)
      omega
    omega
  have h := ((irrational_sqrt_natCast_iff.mpr hs).natCast_add r).div_natCast
    (by decide : (2 : Nat) ≠ 0)
  exact_mod_cast h

theorem one_le_eriksson {r : Nat} (hr : 2 ≤ r) : 1 ≤ eriksson r := by
  have h : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have := Real.sqrt_nonneg ((r ^ 2 - 4 : Nat) : ℝ)
  rw [eriksson]
  linarith

/-- The printed formula is correct for the whole family studied by the cited authors. -/
theorem printedRatio_eriksson {r : Nat} (hr : 2 ≤ r) :
    Represents (printedRatio (eriksson r)) (eriksson r) := by
  refine (printedRatio_represents_iff (zero_le_one.trans (one_le_eriksson hr))).mpr ?_
  rcases hr.eq_or_lt with rfl | hr
  · exact Or.inl ⟨1, by rw [eriksson_two, Nat.cast_one]⟩
  · exact Or.inr (eriksson_irrational hr)

/-! ## The printed example, r = 3 and n = 16 -/

/-- An exact integer evaluation of ⌊x(3 + √5)/2⌋ + 1. -/
def goldenRestriction (x : Nat) : Nat := (3 * x + Nat.sqrt (5 * x ^ 2)) / 2 + 1

theorem strictRatio_golden : strictRatio ((3 + √5) / 2) = goldenRestriction := by
  funext x
  have hs : √5 * (x : ℝ) = √((5 * x ^ 2 : Nat) : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg x)]
  have hm : (3 + √5) / 2 * (x : ℝ) = (√((5 * x ^ 2 : Nat) : ℝ) + (3 * x : Nat)) / (2 : Nat) := by
    rw [← hs]
    push_cast
    ring
  rw [strictRatio, goldenRestriction, hm, Nat.floor_div_natCast,
    Nat.floor_add_natCast (Real.sqrt_nonneg _), Real.nat_floor_real_sqrt_eq_nat_sqrt,
    Nat.add_comm (Nat.sqrt _)]

/-- The printed σ(x) = ⌈x(3 + √5)/2⌉ agrees with the corrected function on positive x. -/
theorem ceil_golden {x : Nat} (hx : 0 < x) :
    ⌈(x : ℝ) * (3 + √5) / 2⌉₊ = goldenRestriction x := by
  have hγ : (0 : ℝ) ≤ (3 + √5) / 2 := by positivity
  have hi : Irrational ((3 + √5) / 2) := eriksson_three ▸ eriksson_irrational (le_refl 3)
  have h := (printedRatio_represents_iff_eq hγ).mp
    ((printedRatio_represents_iff hγ).mpr (Or.inr hi)) x hx
  have hc : ¬ ((⌈(3 + √5) / 2⌉ : ℤ) : ℝ) = (3 + √5) / 2 := fun he => hi.ne_int _ he.symm
  rw [printedRatio, ite_eq_right hc, Nat.add_zero, strictRatio_golden] at h
  rw [← h]
  congr 1
  ring

theorem golden_values : (List.range' 1 15).map goldenRestriction =
    [3, 6, 8, 11, 14, 16, 19, 21, 24, 27, 29, 32, 35, 37, 40] := by
  norm_num [List.range', goldenRestriction]

/-- The compositions of 16 with every quotient greater than (3 + √5)/2. -/
theorem golden_sixteen : ircs (strictRatio ((3 + √5) / 2)) 16 1 =
    [[1, 3, 12], [1, 4, 11], [1, 15], [2, 14], [3, 13], [4, 12], [16]] := by
  have h := golden_values
  simp only [List.range', List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  norm_num at h
  rw [strictRatio_golden]
  simp [ircs, h]

/-- "1, …, 4 and 16 are the feasible initial parts." -/
theorem golden_feasible_sixteen {x : Nat} (hx : 0 < x) :
    Feasible (strictRatio ((3 + √5) / 2)) 16 x ↔ x ≤ 4 ∨ x = 16 := by
  rw [strictRatio_golden, feasible_general _ hx]
  by_cases h : x ≤ 15
  · interval_cases x <;> norm_num [goldenRestriction]
  · have := Nat.succ_pos ((3 * x + Nat.sqrt (5 * x ^ 2)) / 2)
    rw [goldenRestriction]
    omega

/-- The printed computation 6 + ⌈6(3 + √5)/2⌉ = 22. -/
theorem golden_six : 6 + ⌈((6 : Nat) : ℝ) * (3 + √5) / 2⌉₊ = 22 := by
  rw [ceil_golden (by decide)]
  norm_num [goldenRestriction]

/-! ## Hickerson's restriction -/

/-- σ(x) = r x -/
def multiple (r x : Nat) : Nat := r * x

/-- The ratio of consecutive parts is at least the integer r. -/
theorem multiple_iff (r n : Nat) (l : List Nat) :
    IsIRC (multiple r) n l ↔ IsComposition n l ∧
      ∀ (j : Nat) (h : j + 1 < l.length), r * l[j] ≤ l[j + 1] :=
  isIRC_iff_getElem (multiple r) n l

/-- For r ≥ 1 these are the partitions in which, of any two parts, one is at least r times
the other. At r = 1 repeated parts are allowed. -/
def multipleEquiv {r : Nat} (hr : 0 < r) (n : Nat) (hn : 0 < n) :
    {l : List Nat // IsIRC (multiple r) n l} ≃
      {p : Nat.Partition n // p.parts.Pairwise fun a b => r * a ≤ b ∨ r * b ≤ a} :=
  classEquiv (multiple r) (fun x _ => Nat.le_mul_of_pos_left x hr) n hn

theorem multiple_one : multiple 1 = id := funext Nat.one_mul

theorem multiple_feasible (r : Nat) {n x : Nat} (hx : 0 < x) :
    Feasible (multiple r) n x ↔ (r + 1) * x ≤ n ∨ x = n := by
  rw [feasible_general _ hx, multiple, Nat.succ_mul, Nat.add_comm x]

theorem multiple_nondecreasing (r : Nat) : Nondecreasing (multiple r) :=
  fun _ _ _ h => Nat.mul_le_mul_left r h

/-- The partitions of 9 whose consecutive ratios are at least 2. The pair 3 + 6 has ratio
exactly 2 and is included. The thesis prints no list for this example. -/
theorem multiple_two_nine : ircs (multiple 2) 9 1 =
    [[1, 2, 6], [1, 8], [2, 7], [3, 6], [9]] := by
  simp [ircs, multiple]

end Thesis.Examples
