module

public import Extensions.GeneratingFunction
public import Extensions.RealRooted
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Every nondecreasing restriction has an Euler product

Fix 0 < q < 1, and let f_k be the sum of q^n over the compositions of n with k parts in the class
of a nondecreasing restriction σ. There are summable sequences α, β ≥ 0, depending on q, with

  (∑ f_k z^k) ∏ (1 - β_i z) = ∏ (1 + α_i z)

at every complex z where the sum converges absolutely. If x < σ(x) for all x, as for partitions
into distinct parts, there is no denominator and the sum converges everywhere. If σ(x) ≤ x for
all x, as for partitions, the right-hand side is 1.

The numerator is the limit over M of the real-rooted polynomials of `RealRooted`. Their factors
satisfy α_i ≤ q^((i+2)/2) / (1-q) for every M, so a subsequence converges by compactness. The
denominator comes from the same argument for the dual restriction.

| Statement | Declarations |
|---|---|
| the numerator, and the denominator | `strict_product`, `exists_denominator` |
| the product for weights at most q^x | `euler_product` |
| the product for σ, with f_k as a sum over n | `value`, `euler_product_count` |
| the two special cases | `euler_product_of_lt`, `euler_product_of_le` |
| absolute convergence for \\|z\\| q < 1 - q | `summable_value` |
-/

namespace Extensions.Words

open Finset Filter Topology

/-! ## Bounds and limits -/

private theorem geom_sum_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (a n : ℕ) :
    ∑ i ∈ Ico a n, x ^ i ≤ x ^ a / (1 - x) := by
  rw [le_div_iff₀ (sub_pos.mpr hx1)]
  rcases le_total a n with han | hna
  · have e : (∑ i ∈ Ico a n, x ^ i) * (1 - x) = x ^ a - x ^ n := by
      induction n, han using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [sum_Ico_succ_top hn, add_mul, ih]
        ring
    rw [e]
    exact sub_le_self _ (pow_nonneg hx n)
  · rw [Ico_eq_empty_of_le hna, sum_empty, zero_mul]
    exact pow_nonneg hx a

/-- Nonnegative weights with w(x) ≤ q^x. -/
def Small (q : ℝ) (w : ℕ → ℝ) : Prop := ∀ x, 0 ≤ w x ∧ w x ≤ q ^ x

theorem wsum_mono (σ : ℕ → ℕ∞) {w : ℕ → ℝ} (hw : ∀ x, 0 ≤ w x) (k : ℕ) (s : ℕ∞) :
    Monotone fun M => wsum σ w M k s := by
  intro M N hMN
  induction k generalizing s with
  | zero => exact le_rfl
  | succ k ih =>
    refine (sum_le_sum fun x _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hMN) fun x _ _ => ?_)
    · split
      · exact mul_le_mul_of_nonneg_left (ih _) (hw x)
      · exact le_rfl
    · split
      · exact mul_nonneg (hw x) (wsum_nonneg σ hw N k _)
      · exact le_rfl

theorem wsum_le (σ : ℕ → ℕ∞) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {w : ℕ → ℝ} (hw : Small q w)
    (M k : ℕ) (s : ℕ∞) : wsum σ w M k s ≤ (q / (1 - q)) ^ k := by
  have q1 : 0 < 1 - q := sub_pos.mpr hq1
  induction k generalizing s with
  | zero => simp [wsum]
  | succ k ih =>
    have geo : ∑ x ∈ Icc 1 M, q ^ x ≤ q / (1 - q) := by
      have := geom_sum_le hq.le hq1 1 (M + 1)
      rwa [pow_one] at this
    calc wsum σ w M (k + 1) s ≤ ∑ x ∈ Icc 1 M, q ^ x * (q / (1 - q)) ^ k := by
          refine sum_le_sum fun x _ => ?_
          split
          · exact mul_le_mul (hw x).2 (ih _) (wsum_nonneg σ (fun x => (hw x).1) M k _) (by positivity)
          · positivity
      _ = (∑ x ∈ Icc 1 M, q ^ x) * (q / (1 - q)) ^ k := by rw [sum_mul]
      _ ≤ q / (1 - q) * (q / (1 - q)) ^ k := by gcongr
      _ = _ := by rw [pow_succ']

/-- In a strict class the parts increase, so the sum over k parts is at least quadratic in k. -/
theorem wsum_strict_le {σ : ℕ → ℕ∞} {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {w : ℕ → ℝ}
    (hw : Small q w) (hs : Strict σ w) (M k : ℕ) {a : ℕ} {s : ℕ∞} (has : (a : ℕ∞) ≤ s) :
    wsum σ w M k s ≤ q ^ (k.choose 2 + k * a) / (1 - q) ^ k := by
  have q1 : 0 < 1 - q := sub_pos.mpr hq1
  induction k generalizing a s with
  | zero => simp [wsum]
  | succ k ih =>
    have r0 : 0 ≤ q ^ (k + 1) := by positivity
    have r1 : q ^ (k + 1) < 1 := pow_lt_one₀ hq.le hq1 (Nat.succ_ne_zero k)
    set K := q ^ (k.choose 2 + k) / (1 - q) ^ k
    have K0 : 0 ≤ K := by positivity
    calc wsum σ w M (k + 1) s ≤ ∑ x ∈ (Icc 1 M).filter (a ≤ ·), K * (q ^ (k + 1)) ^ x := by
          rw [sum_filter]
          refine sum_le_sum fun x hx => ?_
          have hx := mem_Icc.mp hx
          by_cases hsx : s ≤ (x : ℕ∞)
          · have hax : a ≤ x := by exact_mod_cast has.trans hsx
            rw [ite_eq_left hsx, ite_eq_left hax]
            by_cases h0 : w x = 0
            · rw [h0, zero_mul]
              positivity
            · have up : ((x + 1 : ℕ) : ℕ∞) ≤ σ x := by
                exact_mod_cast Order.add_one_le_of_lt (hs x (by omega) h0)
              calc w x * wsum σ w M k (σ x)
                  ≤ q ^ x * (q ^ (k.choose 2 + k * (x + 1)) / (1 - q) ^ k) :=
                    mul_le_mul (hw x).2 (ih up) (wsum_nonneg σ (fun x => (hw x).1) M k _)
                      (by positivity)
                _ = _ := by
                    simp only [K]
                    ring
          · rw [ite_eq_right hsx]
            split <;> positivity
      _ ≤ ∑ x ∈ Ico a (M + 1), K * (q ^ (k + 1)) ^ x := by
          refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => by positivity
          simp only [mem_filter, mem_Icc, mem_Ico] at hx ⊢
          omega
      _ ≤ K * ((q ^ (k + 1)) ^ a / (1 - q ^ (k + 1))) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (geom_sum_le r0 r1 _ _) K0
      _ ≤ K * ((q ^ (k + 1)) ^ a / (1 - q)) := by
          have : q ^ (k + 1) ≤ q := pow_le_of_le_one hq.le hq1.le (Nat.succ_ne_zero k)
          gcongr
      _ = _ := by
          simp only [K]
          rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
          field_simp
          ring

/-- The weighted count of all words with k letters. -/
noncomputable def total (σ : ℕ → ℕ∞) (w : ℕ → ℝ) (k : ℕ) : ℝ := ⨆ M, wsum σ w M k 1

theorem tendsto_total (σ : ℕ → ℕ∞) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {w : ℕ → ℝ}
    (hw : Small q w) (k : ℕ) : Tendsto (fun M => wsum σ w M k 1) atTop (𝓝 (total σ w k)) :=
  tendsto_atTop_ciSup (wsum_mono σ (fun x => (hw x).1) k 1)
    ⟨_, Set.forall_mem_range.mpr fun M => wsum_le σ hq hq1 hw M k 1⟩

theorem total_nonneg (σ : ℕ → ℕ∞) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {w : ℕ → ℝ}
    (hw : Small q w) (k : ℕ) : 0 ≤ total σ w k :=
  ge_of_tendsto' (tendsto_total σ hq hq1 hw k) fun M => wsum_nonneg σ (fun x => (hw x).1) M k 1

theorem total_le (σ : ℕ → ℕ∞) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {w : ℕ → ℝ}
    (hw : Small q w) (k : ℕ) : total σ w k ≤ (q / (1 - q)) ^ k :=
  le_of_tendsto' (tendsto_total σ hq hq1 hw k) fun M => wsum_le σ hq hq1 hw M k 1

theorem summable_quadratic {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (c : ℝ) :
    Summable fun k : ℕ => q ^ (k.choose 2 + k * 1) / (1 - q) ^ k * c ^ k := by
  have q1 : 0 < 1 - q := sub_pos.mpr hq1
  have lim : Tendsto (fun k : ℕ => q ^ (k + 1) * (|c| / (1 - q))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).comp
      (tendsto_add_atTop_nat 1)).mul_const (|c| / (1 - q))
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [lim.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with k hk
  have e : q ^ ((k + 1).choose 2 + (k + 1) * 1) / (1 - q) ^ (k + 1) * c ^ (k + 1) =
      q ^ (k + 1) * (c / (1 - q)) * (q ^ (k.choose 2 + k * 1) / (1 - q) ^ k * c ^ k) := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    field_simp
    ring
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rwa [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos q1, abs_of_pos (pow_pos hq _)]

/-! ## The numerator -/

open Polynomial in
private theorem prod_le_coeff {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    ∀ k, 0 ≤ (∏ i ∈ range n, (1 + C (a i) * X)).coeff k ∧
      (k ≤ n → ∏ i ∈ range k, a i ≤ (∏ i ∈ range n, (1 + C (a i) * X)).coeff k) := by
  induction n with
  | zero =>
    intro k
    rw [prod_range_zero, coeff_one]
    refine ⟨by split <;> norm_num, fun hk => ?_⟩
    obtain rfl := Nat.le_zero.mp hk
    simp
  | succ n ih =>
    intro k
    have e : ∏ i ∈ range (n + 1), (1 + C (a i) * X) =
        ∏ i ∈ range n, (1 + C (a i) * X) + C (a n) * ((∏ i ∈ range n, (1 + C (a i) * X)) * X) := by
      rw [prod_range_succ]
      ring
    cases k with
    | zero =>
      have := ih 0
      simp only [e, coeff_add, coeff_C_mul, coeff_mul_X_zero, mul_zero, add_zero]
      exact ⟨this.1, fun _ => this.2 (Nat.zero_le n)⟩
    | succ k =>
      simp only [e, coeff_add, coeff_C_mul, coeff_mul_X]
      refine ⟨add_nonneg (ih _).1 (mul_nonneg (ha n) (ih k).1), fun hk => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with h | h
      · obtain rfl : k = n := by omega
        rw [prod_range_succ, mul_comm]
        exact le_add_of_nonneg_of_le (ih _).1 (mul_le_mul_of_nonneg_left ((ih k).2 le_rfl) (ha k))
      · exact le_add_of_le_of_nonneg ((ih _).2 (by omega)) (mul_nonneg (ha n) (ih k).1)

/-- The bound on the i-th factor, where q = r². -/
noncomputable def factorBound (r : ℝ) (i : ℕ) : ℝ := r ^ (i + 2) / (1 - r ^ 2)

theorem summable_factorBound {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : Summable (factorBound r) :=
  (((summable_geometric_of_lt_one hr.le hr1).comp_injective (add_left_injective 2)).div_const _)

/-- The product for a finite alphabet, with factors bounded independently of M. -/
theorem exists_bounded_factors {σ : ℕ → ℕ∞} (h : Mono σ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {w : ℕ → ℝ} (hw : Small (r ^ 2) w) (hs : Strict σ w) (M : ℕ) :
    ∃ a : ℕ → ℝ, (∀ i, a i ∈ Set.Icc 0 (factorBound r i)) ∧
      ∀ z : ℂ, ∑' k, ((wsum σ w M k 1 : ℝ) : ℂ) * z ^ k = ∏' i, (1 + (a i : ℂ) * z) := by
  have q0 : 0 < r ^ 2 := by positivity
  have q1 : r ^ 2 < 1 := pow_lt_one₀ hr.le hr1 two_ne_zero
  have d0 : 0 < 1 - r ^ 2 := sub_pos.mpr q1
  set p := poly σ w M 1 with hp
  obtain ⟨a, anti, nonneg, zero, prod⟩ := exists_factors (p := p)
    (by rw [hp, coeff_poly hs, wsum])
    fun z hz => aeval_poly_ne_zero h hs (fun x => (hw x).1) M hz
  refine ⟨a, fun i => ⟨nonneg i, ?_⟩, fun z => ?_⟩
  · rcases lt_or_ge i p.natDegree with lt | ge
    · refine (pow_le_pow_iff_left₀ (nonneg i) (by rw [factorBound]; positivity)
        (Nat.succ_ne_zero i)).mp ?_
      calc a i ^ (i + 1) = ∏ j ∈ range (i + 1), a i := by rw [prod_const, card_range]
        _ ≤ ∏ j ∈ range (i + 1), a j :=
            Finset.prod_le_prod₀ (fun _ _ => nonneg i) fun j hj =>
              anti (Nat.lt_succ_iff.mp (mem_range.mp hj))
        _ ≤ p.coeff (i + 1) := by
            conv_rhs => rw [prod _ le_rfl]
            exact (prod_le_coeff nonneg _ _).2 lt
        _ ≤ (r ^ 2) ^ ((i + 1).choose 2 + (i + 1) * 1) / (1 - r ^ 2) ^ (i + 1) := by
            rw [hp, coeff_poly hs]
            exact wsum_strict_le q0 q1 hw hs M (i + 1) (by simp)
        _ = factorBound r i ^ (i + 1) := by
            have tri : (i + 1).choose 2 * 2 = (i + 1) * i := by
              rw [Nat.choose_two_right, Nat.add_sub_cancel]
              exact Nat.div_mul_cancel (by rw [mul_comm]; exact (Nat.even_mul_succ_self i).two_dvd)
            rw [factorBound, div_pow, ← pow_mul, ← pow_mul]
            congr 2
            linarith
    · rw [zero i ge, factorBound]
      positivity
  · have left : ∑' k, ((wsum σ w M k 1 : ℝ) : ℂ) * z ^ k = Polynomial.aeval z p := by
      rw [Polynomial.aeval_eq_sum_range, tsum_eq_sum (s := range (p.natDegree + 1))]
      · refine sum_congr rfl fun k _ => ?_
        rw [hp, coeff_poly hs, Complex.real_smul]
      · intro k hk
        have : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
          simp only [mem_range] at hk
          omega)
        rw [hp, coeff_poly hs] at this
        rw [this, Complex.ofReal_zero, zero_mul]
    rw [left, tprod_eq_prod (s := range p.natDegree)]
    · conv_lhs => rw [prod _ le_rfl]
      simp
    · intro i hi
      rw [zero i (by simpa using hi), Complex.ofReal_zero, zero_mul, add_zero]

/-- The generating function of a strict class is a product of factors 1 + αz with α ≥ 0. -/
theorem strict_product {σ : ℕ → ℕ∞} (h : Mono σ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {w : ℕ → ℝ} (hw : Small q w) (hs : Strict σ w) :
    ∃ α : ℕ → ℝ, (∀ i, 0 ≤ α i) ∧ Summable α ∧ ∀ z : ℂ,
      (Summable fun k => ‖(total σ w k : ℂ) * z ^ k‖) ∧
        ∑' k, (total σ w k : ℂ) * z ^ k = ∏' i, (1 + (α i : ℂ) * z) := by
  obtain ⟨r, hr, hr1, rfl⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ^ 2 = q :=
    ⟨√q, Real.sqrt_pos.mpr hq, (Real.sqrt_lt' one_pos).mpr (by simpa using hq1),
      Real.sq_sqrt hq.le⟩
  choose a mem prod using exists_bounded_factors h hr hr1 hw hs
  obtain ⟨α, hα, φ, hφ, lim⟩ := (isCompact_univ_pi fun i =>
    isCompact_Icc (a := (0 : ℝ)) (b := factorBound r i)).tendsto_subseq
      (x := a) fun M => Set.mem_univ_pi.mpr (mem M)
  have hα := Set.mem_univ_pi.mp hα
  have sum := summable_factorBound hr hr1
  refine ⟨α, fun i => (hα i).1, sum.of_nonneg_of_le (fun i => (hα i).1) fun i => (hα i).2,
    fun z => ?_⟩
  have bound := summable_quadratic hq hq1 ‖z‖
  have norm : ∀ M k, ‖((wsum σ w M k 1 : ℝ) : ℂ) * z ^ k‖ ≤
      (r ^ 2) ^ (k.choose 2 + k * 1) / (1 - r ^ 2) ^ k * ‖z‖ ^ k := fun M k => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (wsum_nonneg σ (fun x => (hw x).1) M k 1)]
    exact mul_le_mul_of_nonneg_right (wsum_strict_le hq hq1 hw hs M k (by simp)) (by positivity)
  have term : ∀ k, Tendsto (fun M => ((wsum σ w M k 1 : ℝ) : ℂ) * z ^ k) atTop
      (𝓝 ((total σ w k : ℂ) * z ^ k)) := fun k =>
    ((Complex.continuous_ofReal.tendsto _).comp (tendsto_total σ hq hq1 hw k)).mul_const _
  refine ⟨bound.of_nonneg_of_le (fun _ => norm_nonneg _) fun k =>
    le_of_tendsto' (term k).norm fun M => norm M k, ?_⟩
  have left := (tendsto_tsum_of_dominated_convergence bound term
    (Eventually.of_forall norm)).comp hφ.tendsto_atTop
  have right := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := atTop)
    (f := fun n i => (a (φ n) i : ℂ) * z) (g := fun i => (α i : ℂ) * z)
    (sum.mul_right ‖z‖)
    (fun i => ((Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_pi_nhds.mp lim) i)).mul_const z)
    (Eventually.of_forall fun n i => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mem (φ n) i).1]
      exact mul_le_mul_of_nonneg_right (mem (φ n) i).2 (norm_nonneg z))
  refine tendsto_nhds_unique left (right.congr fun n => ?_)
  exact (prod (φ n) z).symm

/-! ## The product -/

theorem strict_strict (σ : ℕ → ℕ∞) (w : ℕ → ℝ) : Strict σ (strict σ w) := fun x _ h => by
  by_contra hx
  exact h (by rw [strict, ite_eq_left (not_lt.mp hx)])

theorem strict_dual_loose {σ : ℕ → ℕ∞} (h : Mono σ) (w : ℕ → ℝ) :
    Strict (dual σ) (loose σ w) := fun x hx hl => by
  by_contra hn
  exact hl (by rw [loose, ite_eq_right (not_le.mpr ((dual_le_iff h hx).mp (not_lt.mp hn)))])

theorem small_strict (σ : ℕ → ℕ∞) {q : ℝ} (hq : 0 < q) {w : ℕ → ℝ} (hw : Small q w) :
    Small q (strict σ w) := fun x => by
  rw [strict]
  split
  · exact ⟨le_rfl, by positivity⟩
  · exact hw x

theorem small_loose (σ : ℕ → ℕ∞) {q : ℝ} (hq : 0 < q) {w : ℕ → ℝ} (hw : Small q w) :
    Small q (loose σ w) := fun x => by
  rw [loose]
  split
  · exact hw x
  · exact ⟨le_rfl, by positivity⟩

/-- The total generating function times the one for the dual on the letters that can repeat. -/
theorem total_mul_dual {σ : ℕ → ℕ∞} (h : Mono σ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {w : ℕ → ℝ} (hw : Small q w) (k : ℕ) :
    ∑ p ∈ antidiagonal k, total σ w p.1 * ((-1) ^ p.2 * total (dual σ) (loose σ w) p.2) =
      total σ (strict σ w) k := by
  have fin : ∀ M, ∑ p ∈ antidiagonal k,
      wsum σ w M p.1 1 * ((-1) ^ p.2 * wsum (dual σ) (loose σ w) M p.2 1) =
        wsum σ (strict σ w) M k 1 := fun M => by
    have e : series σ w M 1 * PowerSeries.evalNegHom (series (dual σ) (loose σ w) M 1) =
        series σ (strict σ w) M 1 := by
      rw [series_eq_loose_mul_strict h, mul_right_comm, series_mul_dual h, one_mul]
    have := congrArg (PowerSeries.coeff k) e
    rw [PowerSeries.coeff_mul, coeff_series] at this
    rw [← this]
    refine sum_congr rfl fun p _ => ?_
    rw [coeff_series, PowerSeries.evalNegHom, PowerSeries.coeff_rescale, coeff_series]
  refine tendsto_nhds_unique ?_ (tendsto_total σ hq hq1 (small_strict σ hq hw) k)
  refine (tendsto_finsetSum _ fun p _ => (tendsto_total σ hq hq1 hw p.1).mul
    ((tendsto_total (dual σ) hq hq1 (small_loose σ hq hw) p.2).const_mul _)).congr fin

/-- The denominator clears the letters that can repeat. -/
theorem exists_denominator {σ : ℕ → ℕ∞} (h : Mono σ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {w : ℕ → ℝ} (hw : Small q w) :
    ∃ β : ℕ → ℝ, (∀ i, 0 ≤ β i) ∧ Summable β ∧ ∀ z : ℂ,
      (Summable fun k => ‖(total σ w k : ℂ) * z ^ k‖) →
        (∑' k, (total σ w k : ℂ) * z ^ k) * ∏' i, (1 - (β i : ℂ) * z) =
          ∑' k, (total σ (strict σ w) k : ℂ) * z ^ k := by
  obtain ⟨β, β0, βs, hβ⟩ := strict_product (dual_mono σ) hq hq1 (small_loose σ hq hw)
    (strict_dual_loose h w)
  refine ⟨β, β0, βs, fun z hz => ?_⟩
  have den : ∏' i, (1 - (β i : ℂ) * z) = ∏' i, (1 + (β i : ℂ) * (-z)) :=
    tprod_congr fun i => by ring
  rw [den, ← (hβ (-z)).2,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hz (hβ (-z)).1]
  refine tsum_congr fun k => ?_
  rw [← total_mul_dual h hq hq1 hw k, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp, neg_pow z, pow_add]
  push_cast
  ring

/-- The product for any nondecreasing restriction and weights at most q^x. -/
theorem euler_product {σ : ℕ → ℕ∞} (h : Mono σ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {w : ℕ → ℝ} (hw : Small q w) :
    ∃ α β : ℕ → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧ Summable α ∧ Summable β ∧ ∀ z : ℂ,
      (Summable fun k => ‖(total σ w k : ℂ) * z ^ k‖) →
        (∑' k, (total σ w k : ℂ) * z ^ k) * ∏' i, (1 - (β i : ℂ) * z) =
          ∏' i, (1 + (α i : ℂ) * z) := by
  obtain ⟨α, α0, αs, hα⟩ := strict_product h hq hq1 (small_strict σ hq hw) (strict_strict σ w)
  obtain ⟨β, β0, βs, hβ⟩ := exists_denominator h hq hq1 hw
  exact ⟨α, β, α0, β0, αs, βs, fun z hz => (hβ z hz).trans (hα z).2⟩

end Extensions.Words

namespace Extensions.GeneratingFunction

open Finset Filter Topology Extensions.Words

/-! ## The product for the counts -/

/-- The sum of q^n over the compositions of n with k parts. -/
noncomputable def value (σ : ℕ → ℕ∞) (q : ℝ) (k : ℕ) : ℝ := ∑' n, (count σ k n 1 : ℝ) * q ^ n

theorem small_pow {q : ℝ} (hq : 0 < q) : Small q (q ^ ·) := fun _ => ⟨by positivity, le_rfl⟩

private theorem wsum_eq_sum (σ : ℕ → ℕ∞) (q : ℝ) (M k : ℕ) (s : ℕ∞) :
    ∃ N, M + 1 ≤ N ∧ wsum σ (fun x => q ^ x) M k s = ∑ n ∈ range N,
      ((wsum σ (fun x => (Polynomial.X : Polynomial ℕ) ^ x) M k s).coeff n : ℝ) * q ^ n := by
  set P := wsum σ (fun x => (Polynomial.X : Polynomial ℕ) ^ x) M k s with hP
  refine ⟨max (M + 1) (P.natDegree + 1), le_max_left _ _, ?_⟩
  have e : (fun x : ℕ => q ^ x) = fun x => Polynomial.eval₂RingHom (Nat.castRingHom ℝ) q
      ((Polynomial.X : Polynomial ℕ) ^ x) := by
    funext x
    simp
  rw [e, ← map_wsum, ← hP, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_eq_sum_range' _ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))]
  rfl

theorem sum_count_le (σ : ℕ → ℕ∞) {q : ℝ} (hq : 0 < q) (M k : ℕ) (s : ℕ∞) :
    ∑ n ∈ range (M + 1), (count σ k n s : ℝ) * q ^ n ≤ wsum σ (fun x => q ^ x) M k s := by
  obtain ⟨N, hN, e⟩ := wsum_eq_sum σ q M k s
  rw [e]
  refine (sum_le_sum fun n hn => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hN) fun n _ _ => by positivity)
  rw [(coeff_wsum σ M k n s).2 (Nat.lt_succ_iff.mp (mem_range.mp hn))]

theorem summable_count (σ : ℕ → ℕ∞) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    Summable fun n => (count σ k n 1 : ℝ) * q ^ n := by
  refine summable_of_sum_range_le (c := (q / (1 - q)) ^ k) (fun n => by positivity) fun n => ?_
  refine (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.le_succ n))
    fun n _ _ => by positivity).trans ((sum_count_le σ hq n k 1).trans ?_)
  exact wsum_le σ hq hq1 (small_pow hq) n k 1

theorem total_eq_value (σ : ℕ → ℕ∞) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (k : ℕ) :
    total σ (q ^ ·) k = value σ q k := by
  have sum := summable_count σ hq hq1 k
  refine tendsto_nhds_unique (tendsto_total σ hq hq1 (small_pow hq) k) ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) tendsto_const_nhds
    (fun M => sum_count_le σ hq M k 1) fun M => ?_
  obtain ⟨N, -, e⟩ := wsum_eq_sum σ q M k 1
  show wsum σ (fun x => q ^ x) M k 1 ≤ _
  rw [e]
  refine (sum_le_sum fun n _ => ?_).trans (sum.sum_le_tsum (range N) fun n _ => by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (coeff_wsum σ M k n 1).1) (by positivity)

/-- The sum over k converges absolutely when |z| q < 1 - q. -/
theorem summable_value (σ : ℕ → ℕ∞) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : ‖z‖ * q < 1 - q) : Summable fun k => ‖(value σ q k : ℂ) * z ^ k‖ := by
  have q1 : 0 < 1 - q := sub_pos.mpr hq1
  have lt : q / (1 - q) * ‖z‖ < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one q1, mul_comm]
    exact hz
  refine (summable_geometric_of_lt_one (by positivity) lt).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun k => ?_
  rw [← total_eq_value σ hq hq1, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (total_nonneg σ hq hq1 (small_pow hq) k), mul_pow]
  exact mul_le_mul_of_nonneg_right (total_le σ hq hq1 (small_pow hq) k) (by positivity)

/-- Every nondecreasing restriction has an Euler product. -/
theorem euler_product_count {σ : ℕ → ℕ∞} (h : Mono σ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ α β : ℕ → ℝ, (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧ Summable α ∧ Summable β ∧ ∀ z : ℂ,
      (Summable fun k => ‖(value σ q k : ℂ) * z ^ k‖) →
        (∑' k, (value σ q k : ℂ) * z ^ k) * ∏' i, (1 - (β i : ℂ) * z) =
          ∏' i, (1 + (α i : ℂ) * z) := by
  simpa only [total_eq_value σ hq hq1] using euler_product h hq hq1 (small_pow hq)

/-- If x < σ(x) for all x then there is no denominator, and the sum converges for all z. -/
theorem euler_product_of_lt {σ : ℕ → ℕ∞} (h : Mono σ) (lt : ∀ x : ℕ, 0 < x → (x : ℕ∞) < σ x)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ α : ℕ → ℝ, (∀ i, 0 ≤ α i) ∧ Summable α ∧ ∀ z : ℂ,
      (Summable fun k => ‖(value σ q k : ℂ) * z ^ k‖) ∧
        ∑' k, (value σ q k : ℂ) * z ^ k = ∏' i, (1 + (α i : ℂ) * z) := by
  simpa only [total_eq_value σ hq hq1] using
    strict_product h hq hq1 (small_pow hq) fun x hx _ => lt x hx

/-- If σ(x) ≤ x for all x then the numerator is 1. -/
theorem euler_product_of_le {σ : ℕ → ℕ∞} (h : Mono σ) (le : ∀ x : ℕ, 0 < x → σ x ≤ x)
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ β : ℕ → ℝ, (∀ i, 0 ≤ β i) ∧ Summable β ∧ ∀ z : ℂ,
      (Summable fun k => ‖(value σ q k : ℂ) * z ^ k‖) →
        (∑' k, (value σ q k : ℂ) * z ^ k) * ∏' i, (1 - (β i : ℂ) * z) = 1 := by
  obtain ⟨β, β0, βs, hβ⟩ := exists_denominator h hq hq1 (small_pow hq)
  refine ⟨β, β0, βs, fun z hz => ?_⟩
  simp only [← total_eq_value σ hq hq1] at hz ⊢
  rw [hβ z hz, tsum_eq_single 0]
  · simp [total, wsum]
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have none : ∀ M, wsum σ (strict σ (q ^ ·)) M (k + 1) 1 = 0 := fun M =>
      sum_eq_zero fun x hx => by
        rw [strict, ite_eq_left (le x (mem_Icc.mp hx).1), zero_mul, ite_self]
    simp only [Nat.succ_eq_add_one, total, none, ciSup_const, Complex.ofReal_zero, zero_mul]

end Extensions.GeneratingFunction
