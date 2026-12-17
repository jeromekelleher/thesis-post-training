module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted interpart restricted words on a finite alphabet

Let letter x ∈ {1, …, M} have weight w(x) in a commutative ring. This file counts words
x₁ ⋯ x_k with σ(x_i) ≤ x_{i+1} by weight, and proves two identities for their generating function
G(z) in the number of letters. Here σ takes values in ℕ∞, so that a letter may be forbidden from
having a successor.

With T(x, y) = [σ(x) ≤ y] w(y) and U(x, y) = [y < σ(x)] w(y),

  det(1 - zT) G(z) = det(1 + zU).

For a nondecreasing σ let σ*(y) be the least x with y < σ(x). Then words for σ* are the reversals
of the words that break the rule for σ at every step, and G_σ(z) G_σ*(-z) = 1.

| Statement | Declarations |
|---|---|
| weighted counts, with a lower bound on the first letter | `wsum`, `series` |
| the determinant form | `det_mul_series` |
| σ* and σ** = σ | `dual`, `dual_le_iff`, `dual_dual` |
| the duality | `series_mul_dual` |
| G is a product over the letters with σ(x) ≤ x and those with x < σ(x) | `series_eq_loose_mul_strict` |
-/

namespace Extensions.Words

open Finset Matrix PowerSeries

/-- Nondecreasing on the positive integers. -/
def Mono (σ : ℕ → ℕ∞) : Prop := ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b

section Semiring

variable {A : Type*} [CommSemiring A]

/-- The total weight of the words of k letters in {1, …, M} whose first letter is at least s. -/
noncomputable def wsum (σ : ℕ → ℕ∞) (w : ℕ → A) (M : ℕ) : ℕ → ℕ∞ → A
  | 0, _ => 1
  | k + 1, s => ∑ x ∈ Icc 1 M, if s ≤ x then w x * wsum σ w M k (σ x) else 0

/-- The generating function of `wsum` in the number of letters. -/
noncomputable def series (σ : ℕ → ℕ∞) (w : ℕ → A) (M : ℕ) (s : ℕ∞) : A⟦X⟧ :=
  PowerSeries.mk fun k => wsum σ w M k s

@[simp]
theorem coeff_series (σ : ℕ → ℕ∞) (w : ℕ → A) (M : ℕ) (s : ℕ∞) (k : ℕ) :
    coeff k (series σ w M s) = wsum σ w M k s := coeff_mk _ _

theorem map_wsum {B : Type*} [CommSemiring B] (f : A →+* B) (σ : ℕ → ℕ∞) (w : ℕ → A) (M k : ℕ)
    (s : ℕ∞) : f (wsum σ w M k s) = wsum σ (fun x => f (w x)) M k s := by
  induction k generalizing s with
  | zero => simp [wsum]
  | succ k ih => simp [wsum, map_sum, apply_ite f, ih]

/-- Splitting off the first letter. -/
theorem series_eq (σ : ℕ → ℕ∞) (w : ℕ → A) (M : ℕ) (s : ℕ∞) :
    series σ w M s =
      1 + X * ∑ x ∈ Icc 1 M, if s ≤ x then C (w x) * series σ w M (σ x) else 0 := by
  ext k
  cases k with
  | zero => simp [wsum]
  | succ k =>
    rw [map_add, coeff_succ_X_mul, map_sum, coeff_series, wsum, coeff_one, ite_eq_right (by simp),
      zero_add]
    refine sum_congr rfl fun x _ => ?_
    split <;> simp

/-- The first letter is m, or it is larger. -/
theorem series_step (σ : ℕ → ℕ∞) (w : ℕ → A) {M m : ℕ} (hm : 0 < m) (hmM : m ≤ M) :
    series σ w M m = series σ w M (m + 1 : ℕ) + X * (C (w m) * series σ w M (σ m)) := by
  rw [series_eq σ w M m, series_eq σ w M (m + 1 : ℕ), add_assoc, ← mul_add]
  congr 2
  have hmem : m ∈ Icc 1 M := mem_Icc.mpr ⟨hm, hmM⟩
  rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem]
  simp only [le_refl, ite_true, Nat.cast_le, Nat.succ_le_iff, lt_irrefl, ite_false, zero_add]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  have : m ≤ x ↔ m < x := ⟨fun h => lt_of_le_of_ne h (ne_of_mem_erase hx).symm, le_of_lt⟩
  simp only [this]

/-- No word starts above the alphabet. -/
theorem series_of_lt (σ : ℕ → ℕ∞) (w : ℕ → A) {M : ℕ} {s : ℕ∞} (h : (M : ℕ∞) < s) :
    series σ w M s = 1 := by
  rw [series_eq, sum_eq_zero, mul_zero, add_zero]
  intro x hx
  have hxM : (x : ℕ∞) ≤ M := by exact_mod_cast (mem_Icc.mp hx).2
  exact ite_eq_right (not_le.mpr (hxM.trans_lt h))

end Semiring

section Ring

variable {A : Type*} [CommRing A]

/-- Steps that obey the restriction, weighted by the letter reached. -/
noncomputable def stepT (σ : ℕ → ℕ∞) (w : ℕ → A) (M : ℕ) : Matrix (Icc 1 M) (Icc 1 M) A :=
  Matrix.of fun x y => if σ x ≤ (y : ℕ) then w y else 0

/-- Steps that break the restriction, weighted by the letter reached. -/
noncomputable def stepU (σ : ℕ → ℕ∞) (w : ℕ → A) (M : ℕ) : Matrix (Icc 1 M) (Icc 1 M) A :=
  Matrix.of fun x y => if σ x ≤ (y : ℕ) then 0 else w y

/-- det(1 - zT) -/
noncomputable def detT (σ : ℕ → ℕ∞) (w : ℕ → A) (M : ℕ) : A⟦X⟧ :=
  (1 - (X : A⟦X⟧) • (stepT σ w M).map (C (R := A))).det

/-- det(1 + zU) -/
noncomputable def detU (σ : ℕ → ℕ∞) (w : ℕ → A) (M : ℕ) : A⟦X⟧ :=
  (1 + (X : A⟦X⟧) • (stepU σ w M).map (C (R := A))).det

theorem constantCoeff_det_add {M : ℕ} (N : Matrix (Icc 1 M) (Icc 1 M) A⟦X⟧) :
    constantCoeff (1 + (X : A⟦X⟧) • N).det = 1 := by
  have e : (constantCoeff (R := A)).mapMatrix (1 + (X : A⟦X⟧) • N) = 1 := by
    ext i j
    simp [Matrix.one_apply, apply_ite (constantCoeff (R := A))]
  rw [RingHom.map_det, e, det_one]

theorem isUnit_detU (σ : ℕ → ℕ∞) (w : ℕ → A) (M : ℕ) : IsUnit (detU σ w M) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, detU, constantCoeff_det_add]
  exact isUnit_one

theorem isUnit_detT (σ : ℕ → ℕ∞) (w : ℕ → A) (M : ℕ) : IsUnit (detT σ w M) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, detT, sub_eq_add_neg, ← smul_neg,
    constantCoeff_det_add]
  exact isUnit_one

/-- The determinant form of the generating function. The bound s ≤ 1 allows every first letter. -/
theorem det_mul_series (σ : ℕ → ℕ∞) (w : ℕ → A) (M : ℕ) {s : ℕ∞} (hs : s ≤ 1) :
    detT σ w M * series σ w M s = detU σ w M := by
  set T' := (1 - (X : A⟦X⟧) • (stepT σ w M).map (C (R := A))) with hT'
  have unit : IsUnit T'.det := isUnit_detT σ w M
  let v : Icc 1 M → A⟦X⟧ := fun x => series σ w M (σ x)
  have hv : T' *ᵥ (fun x => X * v x) = fun _ => X := by
    funext x
    have h := series_eq σ w M (σ x)
    have e : ((1 : Matrix (Icc 1 M) (Icc 1 M) A⟦X⟧) *ᵥ fun x => X * v x) x = X * v x := by
      rw [Matrix.one_mulVec]
    rw [hT', Matrix.sub_mulVec, Pi.sub_apply, e, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec,
      dotProduct]
    have sum : ∑ y : Icc 1 M, (stepT σ w M).map (C (R := A)) x y * (X * v y) =
        X * ∑ y ∈ Icc 1 M, if σ x ≤ y then C (w y) * series σ w M (σ y) else 0 := by
      rw [mul_sum, ← sum_coe_sort (Icc 1 M)]
      refine sum_congr rfl fun y _ => ?_
      simp only [stepT, Matrix.map_apply, Matrix.of_apply, v]
      split
      · ring
      · simp
    rw [sum, smul_eq_mul, show v x = _ from h]
    ring
  have inv : T'⁻¹ *ᵥ (fun _ => X) = fun x => X * v x := by
    rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ unit, Matrix.one_mulVec]
  have rank : 1 + (X : A⟦X⟧) • (stepU σ w M).map (C (R := A)) =
      T' + replicateCol Unit (fun _ => (X : A⟦X⟧)) * replicateRow Unit (fun y : Icc 1 M => C (w y)) := by
    ext1 x y
    simp only [hT', stepU, stepT, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, replicateCol_apply, replicateRow_apply,
      univ_unique, sum_singleton, smul_eq_mul]
    split <;> simp
  have scalar : ((1 : Matrix Unit Unit A⟦X⟧) + replicateRow Unit (fun y : Icc 1 M => C (w y)) *
      T'⁻¹ * replicateCol Unit (fun _ => (X : A⟦X⟧))).det = 1 + ∑ y : Icc 1 M, C (w y) * (X * v y) := by
    rw [Matrix.mul_assoc, ← replicateCol_mulVec, inv, det_unique (n := Unit)]
    rfl
  rw [detU, rank, det_add_replicateCol_mul_replicateRow unit, scalar]
  change T'.det * _ = _
  congr 1
  rw [series_eq, mul_sum, ← sum_coe_sort (Icc 1 M)]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  have : s ≤ (y : ℕ) := hs.trans (by exact_mod_cast (mem_Icc.mp y.2).1)
  rw [ite_eq_left this]
  ring

end Ring

/-! ## Duality -/

/-- The least positive x with y < σ(x), or ∞ if there is none. -/
noncomputable def dual (σ : ℕ → ℕ∞) (y : ℕ) : ℕ∞ := ⨅ x : ℕ, ⨅ _ : 0 < x ∧ (y : ℕ∞) < σ x, (x : ℕ∞)

theorem dual_le_iff {σ : ℕ → ℕ∞} (h : Mono σ) {x y : ℕ} (hx : 0 < x) :
    dual σ y ≤ x ↔ (y : ℕ∞) < σ x := by
  refine ⟨fun le => ?_, fun lt => iInf₂_le x ⟨hx, lt⟩⟩
  by_contra hn
  have big : ((x + 1 : ℕ) : ℕ∞) ≤ dual σ y := le_iInf₂ fun x' h' => by
    have : x < x' := lt_of_not_ge fun le' => hn (h'.2.trans_le (h x' x h'.1 le'))
    exact_mod_cast this
  have : x + 1 ≤ x := by exact_mod_cast big.trans le
  omega

theorem one_le_dual (σ : ℕ → ℕ∞) (y : ℕ) : 1 ≤ dual σ y :=
  le_iInf₂ fun _ h => by exact_mod_cast h.1

theorem dual_mono (σ : ℕ → ℕ∞) : Mono (dual σ) := fun a b _ hab =>
  le_iInf₂ fun x h => iInf₂_le x ⟨h.1, lt_of_le_of_lt (by exact_mod_cast hab) h.2⟩

/-- Duality is an involution on nondecreasing restrictions with positive values. -/
theorem dual_dual {σ : ℕ → ℕ∞} (h : Mono σ) {x : ℕ} (hx : 0 < x) (pos : 1 ≤ σ x) :
    dual (dual σ) x = σ x := by
  refine eq_of_forall_ge_iff fun c => ?_
  induction c using ENat.recTopCoe with
  | top => simp
  | coe y =>
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · have := one_le_dual (dual σ) x
      simp only [Nat.cast_zero, nonpos_iff_eq_zero]
      constructor <;> intro h <;> simp [h] at *
    · rw [dual_le_iff (dual_mono σ) hy, ← not_le, dual_le_iff h hx, not_lt]

/-- Partitions are dual to partitions into distinct parts. -/
theorem dual_id (y : ℕ) : dual (fun x => (x : ℕ∞)) y = (y + 1 : ℕ) :=
  le_antisymm (iInf₂_le (y + 1) ⟨Nat.succ_pos y, Nat.cast_lt.mpr (Nat.lt_succ_self y)⟩)
    (le_iInf₂ fun _ h => Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp h.2)))

/-- All compositions are dual to single parts. -/
theorem dual_one {y : ℕ} (hy : 0 < y) : dual (fun _ => 1) y = ⊤ :=
  iInf₂_eq_top.mpr fun _ h => absurd h.2 (not_lt.mpr (Nat.one_le_cast.mpr hy))

section DualRing

variable {A : Type*} [CommRing A]

/-- A relation and its transpose give the same determinant when each step is weighted by the
letter reached. -/
private theorem det_transpose_steps {M : ℕ} (P : Icc 1 M → Icc 1 M → Prop) [∀ x y, Decidable (P x y)]
    (w : ℕ → A) :
    (1 - (X : A⟦X⟧) • (Matrix.of fun x y : Icc 1 M =>
      if P y x then w y else 0).map (C (R := A))).det =
    (1 - (X : A⟦X⟧) • (Matrix.of fun x y : Icc 1 M =>
      if P x y then w y else 0).map (C (R := A))).det := by
  let R : Matrix (Icc 1 M) (Icc 1 M) A⟦X⟧ := Matrix.of fun x y => if P x y then 1 else 0
  let D : Matrix (Icc 1 M) (Icc 1 M) A⟦X⟧ := diagonal fun x => X * C (w x)
  trans (1 - D * R).det
  · rw [← det_transpose]
    congr 1
    ext1 x y
    simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.of_apply, smul_eq_mul, D, R, diagonal_mul, Matrix.one_apply, eq_comm (a := y)]
    split <;> split <;> simp
  · rw [det_one_sub_mul_comm]
    congr 1
    ext1 x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.of_apply, smul_eq_mul, D, R, mul_diagonal]
    split <;> simp

private theorem evalNegHom_detU (σ : ℕ → ℕ∞) (w : ℕ → A) (M : ℕ) :
    evalNegHom (detU σ w M) = (1 - (X : A⟦X⟧) • (stepU σ w M).map (C (R := A))).det := by
  rw [detU, RingHom.map_det]
  congr 1
  ext1 x y
  have c : ∀ a : A, evalNegHom (C a) = C a := fun a => by
    ext k
    rw [evalNegHom, coeff_rescale, coeff_C]
    split <;> simp [*]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, map_add, map_mul, evalNegHom_X, c, neg_mul, ← sub_eq_add_neg]
  congr 1
  rw [Matrix.one_apply]
  split <;> simp

/-- The steps for σ* are the transposed steps that break the rule for σ. -/
theorem detT_dual {σ : ℕ → ℕ∞} (h : Mono σ) (w : ℕ → A) (M : ℕ) :
    detT (dual σ) w M = evalNegHom (detU σ w M) := by
  classical
  have e : stepT (dual σ) w M =
      Matrix.of fun x y : Icc 1 M => if ¬ σ y ≤ (x : ℕ) then w y else 0 := by
    ext x y
    simp only [stepT, Matrix.of_apply, dual_le_iff h (mem_Icc.mp y.2).1, not_le]
  have e' : stepU σ w M =
      Matrix.of fun x y : Icc 1 M => if ¬ σ x ≤ (y : ℕ) then w y else 0 := by
    ext x y
    simp only [stepU, Matrix.of_apply, ite_not]
  rw [evalNegHom_detU, detT, e, e']
  exact det_transpose_steps (fun x y : Icc 1 M => ¬ σ x ≤ (y : ℕ)) w

/-- The steps that break the rule for σ* are the transposed steps for σ. -/
theorem detU_dual {σ : ℕ → ℕ∞} (h : Mono σ) (w : ℕ → A) (M : ℕ) :
    evalNegHom (detU (dual σ) w M) = detT σ w M := by
  classical
  have e : stepU (dual σ) w M =
      Matrix.of fun x y : Icc 1 M => if σ y ≤ (x : ℕ) then w y else 0 := by
    ext x y
    simp only [stepU, Matrix.of_apply, dual_le_iff h (mem_Icc.mp y.2).1, ← not_le, ite_not]
  rw [evalNegHom_detU, e]
  exact det_transpose_steps (fun x y : Icc 1 M => σ x ≤ (y : ℕ)) w

theorem evalNegHom_evalNegHom (f : A⟦X⟧) : evalNegHom (evalNegHom f) = f := by
  ext k
  rw [evalNegHom, coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow]
  simp

/-- G_σ(z) G_σ*(-z) = 1 for a nondecreasing restriction. -/
theorem series_mul_dual {σ : ℕ → ℕ∞} (h : Mono σ) (w : ℕ → A) (M : ℕ) :
    series σ w M 1 * evalNegHom (series (dual σ) w M 1) = 1 := by
  have one := det_mul_series σ w M le_rfl
  have two := congrArg evalNegHom (det_mul_series (dual σ) w M le_rfl)
  rw [map_mul, detT_dual h, evalNegHom_evalNegHom, detU_dual h] at two
  refine (isUnit_detT σ w M).mul_left_cancel ?_
  rw [← mul_assoc, one, two, mul_one]

/-! ## Separating the two kinds of letter -/

/-- Only the letters with σ(x) ≤ x contribute to det(1 - zT). -/
theorem detT_congr {σ : ℕ → ℕ∞} (h : Mono σ) {w w' : ℕ → A} (M : ℕ)
    (hw : ∀ x, 0 < x → σ x ≤ x → w x = w' x) : detT σ w M = detT σ w' M := by
  classical
  rw [detT, detT, det_apply', det_apply']
  refine sum_congr rfl fun π _ => ?_
  congr 1
  by_cases good : ∀ x : Icc 1 M, π x ≠ x → σ (π x) ≤ (x : ℕ)
  · refine prod_congr rfl fun x _ => ?_
    have hx := (mem_Icc.mp x.2).1
    by_cases hxx : σ x ≤ (x : ℕ)
    · simp [stepT, hw x hx hxx]
    · have fixed : π x = x := by
        by_contra moved
        let S : Finset (Icc 1 M) := univ.filter (x ≤ ·)
        have maps : S.image π.symm ⊆ S := by
          intro y hy
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
          have hp : x ≤ p := (mem_filter.mp hp).2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_cases e : π.symm p = p
          · rwa [e]
          · have hg := good (π.symm p) (by rw [Equiv.apply_symm_apply]; exact fun e' => e e'.symm)
            rw [Equiv.apply_symm_apply] at hg
            have lt := (not_le.mp hxx).trans_le ((h x p hx hp).trans hg)
            exact le_of_lt (by exact_mod_cast lt)
        have all := eq_of_subset_of_card_le maps
          (card_image_of_injective S π.symm.injective).ge
        have hxS : x ∈ S.image π.symm := by
          rw [all]
          exact mem_filter.mpr ⟨mem_univ x, le_rfl⟩
        obtain ⟨p, hp, e⟩ := mem_image.mp hxS
        have hp : x ≤ p := (mem_filter.mp hp).2
        obtain rfl : p = π x := by rw [← e, Equiv.apply_symm_apply]
        exact hxx ((h x (π x) hx hp).trans (good x moved))
      simp [stepT, fixed, hxx]
  · push Not at good
    obtain ⟨x, moved, hx⟩ := good
    rw [prod_eq_zero (mem_univ x), prod_eq_zero (mem_univ x)] <;>
      simp [stepT, moved, not_le.mpr hx]

/-- Only the letters with x < σ(x) contribute to det(1 + zU). -/
theorem detU_congr {σ : ℕ → ℕ∞} (h : Mono σ) {w w' : ℕ → A} (M : ℕ)
    (hw : ∀ x : ℕ, 0 < x → (x : ℕ∞) < σ x → w x = w' x) : detU σ w M = detU σ w' M := by
  rw [← evalNegHom_evalNegHom (detU σ w M), ← evalNegHom_evalNegHom (detU σ w' M),
    ← detT_dual h, ← detT_dual h,
    detT_congr (dual_mono σ) M fun x hx le => hw x hx ((dual_le_iff h hx).mp le)]

theorem detT_zero (σ : ℕ → ℕ∞) (M : ℕ) : detT σ (fun _ => (0 : A)) M = 1 := by
  have e : stepT σ (fun _ => (0 : A)) M = 0 := by ext; simp [stepT]
  rw [detT, e, Matrix.map_zero _ (map_zero _), smul_zero, sub_zero, det_one]

theorem detU_zero (σ : ℕ → ℕ∞) (M : ℕ) : detU σ (fun _ => (0 : A)) M = 1 := by
  have e : stepU σ (fun _ => (0 : A)) M = 0 := by ext; simp [stepU]
  rw [detU, e, Matrix.map_zero _ (map_zero _), smul_zero, add_zero, det_one]

open Classical in
/-- The weights of the letters that can follow themselves. -/
noncomputable def loose (σ : ℕ → ℕ∞) (w : ℕ → A) (x : ℕ) : A := if σ x ≤ x then w x else 0

open Classical in
/-- The weights of the letters that cannot follow themselves. -/
noncomputable def strict (σ : ℕ → ℕ∞) (w : ℕ → A) (x : ℕ) : A := if σ x ≤ x then 0 else w x

/-- The generating function is the product of those for the two kinds of letter. -/
theorem series_eq_loose_mul_strict {σ : ℕ → ℕ∞} (h : Mono σ) (w : ℕ → A) (M : ℕ) :
    series σ w M 1 = series σ (loose σ w) M 1 * series σ (strict σ w) M 1 := by
  have a := det_mul_series σ w M le_rfl
  have b := det_mul_series σ (loose σ w) M le_rfl
  have c := det_mul_series σ (strict σ w) M le_rfl
  have t1 : detT σ w M = detT σ (loose σ w) M :=
    detT_congr h M fun x _ hx => by rw [loose, ite_eq_left hx]
  have t2 : detT σ (strict σ w) M = 1 := by
    rw [← detT_zero σ M]
    exact detT_congr h M fun x _ hx => by rw [strict, ite_eq_left hx]
  have u1 : detU σ w M = detU σ (strict σ w) M :=
    detU_congr h M fun x _ hx => by rw [strict, ite_eq_right (not_le.mpr hx)]
  have u2 : detU σ (loose σ w) M = 1 := by
    rw [← detU_zero σ M]
    exact detU_congr h M fun x _ hx => by rw [loose, ite_eq_right (not_le.mpr hx)]
  rw [t2, one_mul] at c
  rw [u2] at b
  refine (isUnit_detT σ w M).mul_left_cancel ?_
  rw [a, t1, ← mul_assoc, b, one_mul, c, u1]

end DualRing

end Extensions.Words
