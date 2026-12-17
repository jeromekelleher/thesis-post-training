module

public import Extensions.WeightedWords
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The generating function of a strict class has only real zeros

Take nonnegative weights on the letters 1, …, M, and suppose that x < σ(x) for every letter of
nonzero weight, with σ nondecreasing. Then the generating function `series σ w M s` is a
polynomial in z, and all its zeros are real and negative.

Let F_m be the polynomial for words with first letter at least m, so that
F_m = F_{m+1} + w(m) z F_{σ(m)}. Fix z with positive imaginary part. By descending induction on i,
F_i(z) ≠ 0 and F_i(z) / F_j(z) lies in the cone {a + bz : a, b ≥ 0} for i ≤ j ≤ σ(i). The step
uses that the cone contains z/u for every nonzero u in it.

| Statement | Declarations |
|---|---|
| the cone argument | `ne_zero_of_recurrence` |
| the polynomial and its recurrence | `poly`, `coe_poly`, `poly_step` |
| no zero off the negative real axis | `aeval_poly_ne_zero` |
| a product of factors 1 + az with a ≥ 0, sorted | `exists_factors` |
-/

namespace Extensions.Words

open Finset Polynomial

/-! ## The cone argument -/

/-- The closed cone spanned by 1 and z. -/
def InCone (z u : ℂ) : Prop := ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ u = a + b * z

theorem InCone.one (z : ℂ) : InCone z 1 := ⟨1, 0, zero_le_one, le_rfl, by simp⟩

theorem InCone.add {z u v : ℂ} (hu : InCone z u) (hv : InCone z v) : InCone z (u + v) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hu
  obtain ⟨c, d, hc, hd, rfl⟩ := hv
  exact ⟨a + c, b + d, add_nonneg ha hc, add_nonneg hb hd, by push_cast; ring⟩

theorem InCone.smul {z u : ℂ} (hu : InCone z u) {t : ℝ} (ht : 0 ≤ t) : InCone z (t * u) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hu
  exact ⟨t * a, t * b, mul_nonneg ht ha, mul_nonneg ht hb, by push_cast; ring⟩

/-- The cone is closed under u ↦ z/u. -/
theorem InCone.div {z u : ℂ} (hu : InCone z u) : InCone z (z / u) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hu
  set n := Complex.normSq (a + b * z) with hn
  have n0 : 0 ≤ n := Complex.normSq_nonneg _
  refine ⟨b * Complex.normSq z / n, a / n, by have := Complex.normSq_nonneg z; positivity,
    by positivity, ?_⟩
  have conj : (starRingEnd ℂ) (a + b * z) = a + b * (starRingEnd ℂ) z := by simp
  rw [div_eq_mul_inv, Complex.inv_def, conj, ← hn]
  have sq : z * (starRingEnd ℂ) z = Complex.normSq z := Complex.mul_conj z
  push_cast
  rw [← sq]
  ring

theorem InCone.one_add_ne_zero {z u : ℂ} (hz : 0 < z.im) (hu : InCone z u) : 1 + u ≠ 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hu
  intro h
  have im := congrArg Complex.im h
  have re := congrArg Complex.re h
  simp at im re
  rcases im with rfl | im
  · simp at re
    linarith
  · exact hz.ne' im

/-- A solution of the recurrence has no zeros in the upper half plane. -/
theorem ne_zero_of_recurrence {z : ℂ} (hz : 0 < z.im) {N : ℕ} {g : ℕ → ℂ} {τ : ℕ → ℕ} {a : ℕ → ℝ}
    (top : g N = 1) (step : ∀ m, 0 < m → m < N → g m = g (m + 1) + a m * (z * g (τ m)))
    (nonneg : ∀ m, 0 ≤ a m) (mono : ∀ i j, 0 < i → i ≤ j → τ i ≤ τ j) (bound : ∀ m, τ m ≤ N)
    (strict : ∀ m, 0 < m → m < N → a m ≠ 0 → m < τ m) {i : ℕ} (hi : 0 < i) (hiN : i ≤ N) :
    g i ≠ 0 ∧ ∀ j, i ≤ j → j ≤ τ i → InCone z (g i / g j) := by
  induction d : N - i using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    rcases Nat.eq_or_lt_of_le hiN with rfl | lt
    · refine ⟨by simp [top], fun j hij hj => ?_⟩
      obtain rfl : j = i := Nat.le_antisymm (hj.trans (bound i)) hij
      simpa [top] using InCone.one z
    · obtain ⟨ne, next⟩ := ih (N - (i + 1)) (by omega) (Nat.succ_pos i) lt rfl
      have up := mono i (i + 1) hi (Nat.le_succ i)
      by_cases ha : a i = 0
      · have e : g i = g (i + 1) := by rw [step i hi lt, ha]; simp
        refine ⟨e ▸ ne, fun j hij hj => ?_⟩
        rcases Nat.eq_or_lt_of_le hij with rfl | hij
        · rw [div_self (e ▸ ne)]
          exact InCone.one z
        · exact e ▸ next j hij (hj.trans up)
      · have ht := strict i hi lt ha
        have tN := bound i
        obtain ⟨nt, -⟩ := ih (N - τ i) (by omega) (by omega) tN rfl
        have key : InCone z (z * g (τ i) / g (i + 1)) := by
          have := (next (τ i) ht up).div
          rwa [div_div_eq_mul_div] at this
        have gi : g i = g (i + 1) * (1 + a i * (z * g (τ i) / g (i + 1))) := by
          rw [step i hi lt]
          field_simp
        have nz : g i ≠ 0 := by
          rw [gi]
          exact mul_ne_zero ne (InCone.one_add_ne_zero hz (key.smul (nonneg i)))
        refine ⟨nz, fun j hij hj => ?_⟩
        rcases Nat.eq_or_lt_of_le hij with rfl | hij
        · rw [div_self nz]
          exact InCone.one z
        · obtain ⟨nj, high⟩ := ih (N - j) (by omega) (by omega) (hj.trans tN) rfl
          have second := (high (τ i) hj (mono i j hi (by omega))).div
          rw [div_div_eq_mul_div] at second
          have e : g i / g j = g (i + 1) / g j + a i * (z * g (τ i) / g j) := by
            rw [step i hi lt]
            ring
          rw [e]
          exact (next j hij (hj.trans up)).add (second.smul (nonneg i))

/-! ## The polynomial -/

/-- Every letter of nonzero weight is smaller than σ of it, so no letter can repeat. -/
def Strict (σ : ℕ → ℕ∞) (w : ℕ → ℝ) : Prop := ∀ x : ℕ, 0 < x → w x ≠ 0 → (x : ℕ∞) < σ x

theorem wsum_nonneg (σ : ℕ → ℕ∞) {w : ℕ → ℝ} (hw : ∀ x, 0 ≤ w x) (M k : ℕ) (s : ℕ∞) :
    0 ≤ wsum σ w M k s := by
  induction k generalizing s with
  | zero => exact zero_le_one
  | succ k ih =>
    refine sum_nonneg fun x _ => ?_
    split
    · exact mul_nonneg (hw x) (ih _)
    · exact le_rfl

/-- A strict class has no words longer than its alphabet. -/
theorem wsum_eq_zero {σ : ℕ → ℕ∞} {w : ℕ → ℝ} (hs : Strict σ w) {M k a : ℕ} {s : ℕ∞}
    (has : (a : ℕ∞) ≤ s) (hk : 0 < k) (h : M + 1 < a + k) : wsum σ w M k s = 0 := by
  induction k generalizing a s with
  | zero => exact (lt_irrefl 0 hk).elim
  | succ k ih =>
    refine sum_eq_zero fun x hx => ?_
    have hx := mem_Icc.mp hx
    split
    · rename_i hsx
      have hax : a ≤ x := by exact_mod_cast has.trans hsx
      by_cases hw : w x = 0
      · rw [hw, zero_mul]
      · have up : ((x + 1 : ℕ) : ℕ∞) ≤ σ x := by
          exact_mod_cast Order.add_one_le_of_lt (hs x (by omega) hw)
        rw [ih up (by omega) (by omega), mul_zero]
    · rfl

/-- The generating function as a polynomial. -/
noncomputable def poly (σ : ℕ → ℕ∞) (w : ℕ → ℝ) (M : ℕ) (s : ℕ∞) : ℝ[X] :=
  ∑ k ∈ range (M + 2), monomial k (wsum σ w M k s)

theorem coeff_poly {σ : ℕ → ℕ∞} {w : ℕ → ℝ} (hs : Strict σ w) (M k : ℕ) (s : ℕ∞) :
    (poly σ w M s).coeff k = wsum σ w M k s := by
  have e : ∀ j ∈ range (M + 2), (monomial j (wsum σ w M j s)).coeff k =
      if j = k then wsum σ w M j s else 0 := fun j _ => by
    rw [coeff_monomial, Finsupp.single_apply]
  rw [poly, finsetSum_coeff, sum_congr rfl e, sum_ite_eq']
  simp only [mem_range]
  split
  · rfl
  · exact (wsum_eq_zero hs (a := 0) (by simp) (by omega) (by omega)).symm

theorem coe_poly {σ : ℕ → ℕ∞} {w : ℕ → ℝ} (hs : Strict σ w) (M : ℕ) (s : ℕ∞) :
    (poly σ w M s : PowerSeries ℝ) = series σ w M s := by
  ext k
  rw [coeff_coe, coeff_poly hs, coeff_series]

theorem poly_step {σ : ℕ → ℕ∞} {w : ℕ → ℝ} (hs : Strict σ w) {M m : ℕ} (hm : 0 < m)
    (hmM : m ≤ M) :
    poly σ w M m = poly σ w M (m + 1 : ℕ) + X * (C (w m) * poly σ w M (σ m)) := by
  apply Polynomial.coe_injective ℝ
  push_cast
  have h := series_step σ w hm hmM
  push_cast at h
  rw [← Nat.cast_succ, coe_poly hs, coe_poly hs, coe_poly hs, Nat.cast_succ, h]

theorem poly_of_lt {σ : ℕ → ℕ∞} {w : ℕ → ℝ} (hs : Strict σ w) {M : ℕ} {s : ℕ∞}
    (h : (M : ℕ∞) < s) : poly σ w M s = 1 := by
  apply Polynomial.coe_injective ℝ
  rw [coe_poly hs, series_of_lt σ w h, Polynomial.coe_one]

/-- The polynomial has no zeros with positive imaginary part. -/
theorem aeval_poly_ne_zero_of_im_pos {σ : ℕ → ℕ∞} (h : Mono σ) {w : ℕ → ℝ} (hs : Strict σ w)
    (hw : ∀ x, 0 ≤ w x) (M : ℕ) {z : ℂ} (hz : 0 < z.im) : aeval z (poly σ w M 1) ≠ 0 := by
  let τ : ℕ → ℕ := fun m => (min (σ m) (M + 1 : ℕ)).toNat
  have coe : ∀ m, (τ m : ℕ∞) = min (σ m) (M + 1 : ℕ) := fun m =>
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (min_le_right _ _))
  have same : ∀ m, poly σ w M (τ m) = poly σ w M (σ m) := fun m => by
    rw [coe]
    rcases le_total (σ m) (M + 1 : ℕ) with le | le
    · rw [min_eq_left le]
    · rw [min_eq_right le, poly_of_lt hs (by exact_mod_cast Nat.lt_succ_self M),
        poly_of_lt hs (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self M) le)]
  have main := ne_zero_of_recurrence hz (N := M + 1) (g := fun m => aeval z (poly σ w M m)) (τ := τ)
    (a := w) ?_ ?_ hw ?_ ?_ ?_ Nat.one_pos (Nat.succ_le_succ (Nat.zero_le M))
  · simpa using main.1
  · show aeval z (poly σ w M (M + 1 : ℕ)) = 1
    rw [poly_of_lt hs (by exact_mod_cast Nat.lt_succ_self M), map_one]
  · intro m hm hmM
    show aeval z (poly σ w M m) = aeval z (poly σ w M (m + 1 : ℕ)) +
      w m * (z * aeval z (poly σ w M (τ m)))
    rw [same, poly_step hs hm (by omega), map_add, map_mul, map_mul, aeval_X, aeval_C,
      Complex.coe_algebraMap]
    ring
  · intro i j hi hij
    have := min_le_min_right ((M + 1 : ℕ) : ℕ∞) (h i j hi hij)
    rw [← coe, ← coe] at this
    exact_mod_cast this
  · intro m
    have := min_le_right (σ m) ((M + 1 : ℕ) : ℕ∞)
    rw [← coe] at this
    exact_mod_cast this
  · intro m hm hmM ne
    have : (m : ℕ∞) < τ m := by
      rw [coe]
      exact lt_min (hs m hm ne) (by exact_mod_cast hmM)
    exact_mod_cast this

/-- The polynomial has no zeros off the negative real axis. -/
theorem aeval_poly_ne_zero {σ : ℕ → ℕ∞} (h : Mono σ) {w : ℕ → ℝ} (hs : Strict σ w)
    (hw : ∀ x, 0 ≤ w x) (M : ℕ) {z : ℂ} (hz : z.im ≠ 0 ∨ 0 ≤ z.re) :
    aeval z (poly σ w M 1) ≠ 0 := by
  by_cases im : z.im = 0
  · have re := hz.resolve_left (not_not.mpr im)
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext rfl (by simpa using im)⟩
    have pos : 0 < eval x (poly σ w M 1) := by
      rw [poly, eval_finsetSum, sum_range_succ']
      refine add_pos_of_nonneg_of_pos (sum_nonneg fun k _ => ?_) (by simp [wsum])
      rw [eval_monomial]
      exact mul_nonneg (wsum_nonneg σ hw M _ _) (pow_nonneg (by simpa using re) _)
    intro e
    have : ((eval x (poly σ w M 1) : ℝ) : ℂ) = 0 := by
      rw [← e, ← Complex.coe_algebraMap, aeval_algebraMap_apply, ← coe_aeval_eq_eval]
    exact pos.ne' (by exact_mod_cast this)
  · rcases lt_or_gt_of_ne im with neg | pos
    · intro e
      refine aeval_poly_ne_zero_of_im_pos h hs hw M (z := (starRingEnd ℂ) z) (by simpa using neg) ?_
      rw [aeval_conj, e, map_zero]
    · exact aeval_poly_ne_zero_of_im_pos h hs hw M pos

/-! ## Factors -/

/-- A real polynomial with constant term 1 and only negative real zeros is a product of factors
1 + az with a > 0. -/
theorem exists_list {p : ℝ[X]} (h0 : p.coeff 0 = 1)
    (h : ∀ z : ℂ, z.im ≠ 0 ∨ 0 ≤ z.re → aeval z p ≠ 0) :
    ∃ l : List ℝ, (∀ a ∈ l, 0 < a) ∧ l.length = p.natDegree ∧
      p = (l.map fun a => 1 + C a * X).prod := by
  induction hd : p.natDegree generalizing p with
  | zero =>
    refine ⟨[], by simp, rfl, ?_⟩
    rw [eq_C_of_natDegree_eq_zero hd, h0]
    simp
  | succ d ih =>
    have p0 : p ≠ 0 := by rintro rfl; simp at h0
    have deg : (p.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
      rw [degree_map, degree_eq_natDegree p0, hd]
      exact_mod_cast Nat.succ_ne_zero d
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ deg
    have hz : aeval z p = 0 := by rwa [IsRoot.def, eval_map_algebraMap] at hz
    have im : z.im = 0 := by
      by_contra ne
      exact h z (Or.inl ne) hz
    have re : z.re < 0 := by
      by_contra ge
      exact h z (Or.inr (not_lt.mp ge)) hz
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, z = r := ⟨z.re, Complex.ext rfl (by simpa using im)⟩
    have hr : r < 0 := by simpa using re
    have root : p.IsRoot r := by
      rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, Complex.coe_algebraMap,
        Complex.ofReal_eq_zero, coe_aeval_eq_eval] at hz
      exact hz
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr root
    have split : p = (1 + C (-r)⁻¹ * X) * (C (-r) * q) := by
      have c : (C (-r)⁻¹ * C (-r) : ℝ[X]) = 1 := by
        rw [← C_mul, inv_mul_cancel₀ (neg_ne_zero.mpr hr.ne), C_1]
      calc p = C (-r) * q + (C (-r)⁻¹ * C (-r)) * X * q := by rw [hq, c, C_neg]; ring
        _ = _ := by ring
    have q0 : (C (-r) * q) ≠ 0 := fun e => p0 (by rw [split, e, mul_zero])
    have q1 : (C (-r) * q).coeff 0 = 1 := by
      rw [split, mul_coeff_zero] at h0
      simpa using h0
    have qd : (C (-r) * q).natDegree = d := by
      have q' : q ≠ 0 := right_ne_zero_of_mul q0
      rw [hq, natDegree_mul (X_sub_C_ne_zero r) q', natDegree_X_sub_C] at hd
      rw [natDegree_C_mul (neg_ne_zero.mpr hr.ne)]
      omega
    obtain ⟨l, pos, len, prod⟩ := ih q1
      (fun z hz e => h z hz (by rw [split, map_mul, e, mul_zero])) qd
    refine ⟨(-r)⁻¹ :: l, ?_, by rw [List.length_cons, len], ?_⟩
    · simpa using ⟨hr, pos⟩
    · rw [List.map_cons, List.prod_cons, ← prod, ← split]

private theorem prod_range_getD_map (s : List ℝ) :
    (s.map fun a => (1 + C a * X : ℝ[X])).prod =
      ∏ i ∈ range s.length, (1 + C (s.getD i 0) * X) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, prod_range_succ', mul_comm]
    rfl

/-- The factors in decreasing order, followed by zeros. -/
theorem exists_factors {p : ℝ[X]} (h0 : p.coeff 0 = 1)
    (h : ∀ z : ℂ, z.im ≠ 0 ∨ 0 ≤ z.re → aeval z p ≠ 0) :
    ∃ a : ℕ → ℝ, Antitone a ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, p.natDegree ≤ i → a i = 0) ∧
      ∀ n, p.natDegree ≤ n → p = ∏ i ∈ range n, (1 + C (a i) * X) := by
  obtain ⟨l, pos, len, prod⟩ := exists_list h0 h
  set s := l.insertionSort (· ≥ ·) with hs
  have perm : s.Perm l := List.perm_insertionSort _ l
  have slen : s.length = p.natDegree := by rw [perm.length_eq, len]
  have spos : ∀ a ∈ s, 0 < a := fun a ha => pos a (perm.mem_iff.mp ha)
  have sorted : s.Pairwise (· ≥ ·) := List.pairwise_insertionSort _ l
  have zero : ∀ i, p.natDegree ≤ i → s.getD i 0 = 0 := fun i hi =>
    List.getD_eq_default _ _ (by omega)
  have nonneg : ∀ i, 0 ≤ s.getD i 0 := fun i => by
    rcases lt_or_ge i s.length with lt | ge
    · rw [List.getD_eq_getElem _ _ lt]
      exact (spos _ (List.getElem_mem lt)).le
    · rw [List.getD_eq_default _ _ ge]
  refine ⟨fun i => s.getD i 0, ?_, nonneg, zero, fun n hn => ?_⟩
  · intro i j hij
    rcases lt_or_ge j s.length with lt | ge
    · rcases Nat.eq_or_lt_of_le hij with rfl | hij
      · exact le_rfl
      · simp only [List.getD_eq_getElem _ _ lt, List.getD_eq_getElem _ _ (hij.trans lt)]
        exact List.pairwise_iff_getElem.mp sorted i j _ _ hij
    · simp only [List.getD_eq_default _ _ ge]
      exact nonneg i
  · have base : p = ∏ i ∈ range s.length, (1 + C (s.getD i 0) * X) := by
      rw [← prod_range_getD_map s]
      rw [(perm.map _).prod_eq, ← prod]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [prod_range_add, ← slen, ← base, prod_eq_one, mul_one]
    intro i _
    have e : s.getD (s.length + i) 0 = 0 := zero _ (by omega)
    show 1 + C (s.getD (s.length + i) 0) * X = 1
    rw [e, C_0, zero_mul, add_zero]

end Extensions.Words
