module

public import Extensions.GeneratingFunction
public import Mathlib.RingTheory.PowerSeries.PiTopology

@[expose] public section

/-!
# One factor for each term of the greedy chain

Let σ : ℕ → ℕ be nondecreasing with x < σ(x). The generating function factors formally as
F(z) = ∏ (1 + z r_k) over k ≥ 0, where r_k is a power series in q with integer coefficients and
r_k = q^(σ^k(1)) (1 + O(q)). The exponents 1, σ(1), σ(σ(1)), … are the parts that the succession
rule writes.

The coefficient of z^k in F is q^S (1 + O(q)), where S is the sum of the first k terms of this
chain. The exponents increase strictly, so one factor can be split off at a time. Its root is the
fixed point of a contraction in the q-adic metric.

| Statement | Declarations |
|---|---|
| splitting off one factor | `Slopes`, `exists_factor` |
| the factorisation of a series with increasing slopes | `exists_formal_product` |
| the generating function has slopes 1, σ(1), σ(σ(1)), … | `slopes_gf` |
| the factorisation of F | `formal_product` |
-/

namespace Extensions.GeneratingFunction

open Finset PowerSeries Extensions.Words
open scoped PowerSeries.WithPiTopology

/-! ## Convergent sums -/

theorem summable_of_dvd {a : ℕ → ℤ⟦X⟧} (h : ∀ i, X ^ i ∣ a i) : Summable a := by
  refine (WithPiTopology.summable_iff_summable_coeff _).mpr fun d => ?_
  refine summable_of_ne_finset_zero (s := range (d + 1)) fun i hi => ?_
  exact X_pow_dvd_iff.mp (h i) d (by
    have := mem_range.not.mp hi
    omega)

theorem dvd_tsum {a : ℕ → ℤ⟦X⟧} (h : ∀ i, X ^ i ∣ a i) {N : ℕ} (hN : ∀ i, X ^ N ∣ a i) :
    X ^ N ∣ ∑' i, a i := by
  refine X_pow_dvd_iff.mpr fun d hd => ?_
  have := ((WithPiTopology.hasSum_iff_hasSum_coeff _).mp (summable_of_dvd h).hasSum d).tsum_eq
  rw [← this]
  simp [X_pow_dvd_iff.mp (hN _) d hd]

theorem eq_zero_of_dvd {a : ℤ⟦X⟧} (h : ∀ n, X ^ n ∣ a) : a = 0 := by
  ext n
  rw [X_pow_dvd_iff.mp (h (n + 1)) n (Nat.lt_succ_self n), map_zero]

/-- The equation t = v (1 + b₀ t² + b₁ t³ + ⋯) has a solution when q^(i+1) divides b_i. -/
theorem exists_fixed (v : ℤ⟦X⟧) {b : ℕ → ℤ⟦X⟧} (hb : ∀ i, X ^ (i + 1) ∣ b i) :
    ∃ t : ℤ⟦X⟧, t = v * (1 + ∑' i, b i * t ^ (i + 2)) := by
  have hb' : ∀ i, X ^ i ∣ b i := fun i => (pow_dvd_pow X (Nat.le_succ i)).trans (hb i)
  let Φ : ℤ⟦X⟧ → ℤ⟦X⟧ := fun t => v * (1 + ∑' i, b i * t ^ (i + 2))
  have contract : ∀ N s t, X ^ N ∣ s - t → X ^ (N + 1) ∣ Φ s - Φ t := fun N s t h => by
    have e : Φ s - Φ t = v * ∑' i, b i * (s ^ (i + 2) - t ^ (i + 2)) := by
      simp only [Φ, mul_sub]
      rw [(summable_of_dvd fun i => (hb' i).mul_right _).tsum_sub
        (summable_of_dvd fun i => (hb' i).mul_right _)]
      ring
    rw [e]
    refine (dvd_tsum (fun i => (hb' i).mul_right _) fun i => ?_).mul_left v
    rw [pow_succ']
    exact mul_dvd_mul ((dvd_pow_self X (Nat.succ_ne_zero i)).trans (hb i))
      (h.trans (sub_dvd_pow_sub_pow s t _))
  let T : ℕ → ℤ⟦X⟧ := fun n => Φ^[n] 0
  have T_succ : ∀ n, T (n + 1) = Φ (T n) := fun n => Function.iterate_succ_apply' Φ n 0
  have near : ∀ n, X ^ n ∣ T (n + 1) - T n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [T_succ (n + 1), T_succ n]
      exact contract n _ _ (by rwa [← T_succ])
  have far : ∀ n j, X ^ n ∣ T (n + j) - T n := fun n j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have := ((pow_dvd_pow X (Nat.le_add_right n j)).trans (near (n + j))).add ih
      rwa [sub_add_sub_cancel] at this
  let t : ℤ⟦X⟧ := PowerSeries.mk fun n => coeff n (T (n + 1))
  have close : ∀ n, X ^ n ∣ t - T n := fun n => X_pow_dvd_iff.mpr fun j hj => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
    have := X_pow_dvd_iff.mp (far (j + 1) i) j (Nat.lt_succ_self j)
    rw [map_sub, sub_eq_zero] at this
    rw [map_sub, coeff_mk, ← this, sub_self]
  refine ⟨t, sub_eq_zero.mp (eq_zero_of_dvd fun n => (pow_dvd_pow X (Nat.le_succ n)).trans ?_)⟩
  have := (close (n + 1)).sub (contract n _ _ (close n))
  rw [T_succ] at this
  rwa [sub_sub_sub_cancel_right] at this

/-! ## Splitting off a factor -/

/-- The coefficient of z^k is q^(e₀ + ⋯ + e_(k-1)) (1 + O(q)), and the constant term is 1. -/
def Slopes (e : ℕ → ℕ) (f : ℤ⟦X⟧⟦X⟧) : Prop :=
  ∃ u : ℕ → ℤ⟦X⟧, u 0 = 1 ∧ (∀ k, constantCoeff (u k) = 1) ∧
    ∀ k, coeff k f = X ^ (∑ j ∈ range k, e j) * u k

/-- A series with increasing slopes e₀ < e₁ < ⋯ is (1 + zr) g, where r = q^e₀ (1 + O(q)) and g has
slopes e₁ < e₂ < ⋯. -/
theorem exists_factor {e : ℕ → ℕ} (he : StrictMono e) {f : ℤ⟦X⟧⟦X⟧} (hf : Slopes e f) :
    ∃ (s : ℤ⟦X⟧) (g : ℤ⟦X⟧⟦X⟧), constantCoeff s = 1 ∧ Slopes (fun j => e (j + 1)) g ∧
      f = (1 + X * PowerSeries.C (X ^ e 0 * s)) * g := by
  obtain ⟨u, u0, uc, hu⟩ := hf
  let E : ℕ → ℕ → ℕ := fun k i => ∑ j ∈ range i, (e (k + 1 + j) - e 0)
  have gap : ∀ k, 1 ≤ e (k + 1) - e 0 := fun k => Nat.sub_pos_of_lt (he (Nat.succ_pos k))
  have E_ge : ∀ k i, i ≤ E k i := fun k i => by
    calc i = ∑ _j ∈ range i, 1 := by simp
      _ ≤ _ := sum_le_sum fun j _ => by
        rw [show k + 1 + j = (k + j) + 1 by omega]
        exact gap _
  have E_succ : ∀ k i, E k (i + 1) = (e (k + 1) - e 0) + E (k + 1) i := fun k i => by
    simp only [E]
    rw [sum_range_succ', add_comm, add_zero]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show k + 1 + (j + 1) = k + 1 + 1 + j by omega]
  obtain ⟨v, hv⟩ : ∃ v, u 1 * v = 1 := by
    have : IsUnit (u 1) := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [uc]; exact isUnit_one)
    exact this.exists_right_inv
  let b : ℕ → ℤ⟦X⟧ := fun i => (-1) ^ i * (X ^ E 0 (i + 1) * u (i + 2))
  have hb : ∀ i, X ^ (i + 1) ∣ b i := fun i =>
    ((pow_dvd_pow X (E_ge 0 (i + 1))).mul_right _).mul_left _
  obtain ⟨t, ht⟩ := exists_fixed v hb
  let a : ℕ → ℕ → ℤ⟦X⟧ := fun k i => (-1) ^ i * (X ^ E k i * u (k + 1 + i)) * t ^ i
  have ha : ∀ k i, X ^ i ∣ a k i := fun k i =>
    (((pow_dvd_pow X (E_ge k i)).mul_right _).mul_left _).mul_right _
  let y : ℕ → ℤ⟦X⟧ := fun k => ∑' i, a k i
  let w : ℕ → ℤ⟦X⟧ := fun k => t * y k
  have y_eq : ∀ k, y k = u (k + 1) - X ^ (e (k + 1) - e 0) * w (k + 1) := fun k => by
    have first : a k 0 = u (k + 1) := by simp [a, E]
    have next : ∀ i, a k (i + 1) = -(X ^ (e (k + 1) - e 0) * t) * a (k + 1) i := fun i => by
      simp only [a]
      rw [E_succ, show k + 1 + (i + 1) = k + 1 + 1 + i by omega]
      ring
    simp only [y, w]
    rw [(summable_of_dvd (ha k)).tsum_eq_zero_add, first, tsum_congr next,
      (summable_of_dvd (ha (k + 1))).tsum_mul_left]
    ring
  have yc : ∀ k, constantCoeff (y k) = 1 := fun k => by
    rw [y_eq, map_sub, uc, map_mul, map_pow, constantCoeff_X,
      zero_pow (Nat.one_le_iff_ne_zero.mp (gap k)), zero_mul, sub_zero]
  have w0 : w 0 = 1 := by
    have tail : ∀ i, a 0 (i + 1) * t = -(b i * t ^ (i + 2)) := fun i => by
      simp only [a, b]
      rw [show 0 + 1 + (i + 1) = i + 2 by omega]
      ring
    have sa : Summable fun i => a 0 (i + 1) :=
      summable_of_dvd fun i => (pow_dvd_pow X (Nat.le_succ i)).trans (ha 0 (i + 1))
    have first : a 0 0 = u 1 := by simp [a, E]
    have eq : u 1 * t = 1 + ∑' i, b i * t ^ (i + 2) := by
      conv_lhs => rw [ht]
      rw [← mul_assoc, hv, one_mul]
    simp only [w, y]
    rw [(summable_of_dvd (ha 0)).tsum_eq_zero_add, first, mul_add, mul_comm t, eq,
      mul_comm t, ← sa.tsum_mul_right, tsum_congr tail, tsum_neg, add_neg_cancel_right]
  have tc : constantCoeff t = 1 := by
    have := congrArg constantCoeff w0
    simpa only [w, map_mul, yc, mul_one, map_one] using this
  obtain ⟨s, hs⟩ : ∃ s, t * s = 1 :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [tc]; exact isUnit_one)).exists_right_inv
  refine ⟨s, PowerSeries.mk fun k => X ^ (∑ j ∈ range k, e (j + 1)) * w k, ?_,
    ⟨w, w0, fun k => by rw [map_mul, tc, yc, mul_one], fun k => by rw [coeff_mk]⟩, ?_⟩
  · have := congrArg constantCoeff hs
    simpa only [map_mul, tc, one_mul, map_one] using this
  · ext1 k
    rw [add_mul, one_mul, mul_assoc, map_add]
    cases k with
    | zero => rw [coeff_zero_X_mul, add_zero, coeff_mk, hu, u0, w0]; simp
    | succ k =>
      rw [coeff_succ_X_mul, coeff_C_mul, coeff_mk, coeff_mk, hu, sum_range_succ' (fun j => e j),
        sum_range_succ (fun j => e (j + 1)), pow_add, pow_add]
      have split : (X : ℤ⟦X⟧) ^ e (k + 1) = X ^ e 0 * X ^ (e (k + 1) - e 0) := by
        rw [← pow_add, Nat.add_sub_cancel' (he.monotone (Nat.zero_le _))]
      have hw : s * w k = y k := by
        simp only [w]
        rw [← mul_assoc, mul_comm s, hs, one_mul]
      calc X ^ (∑ j ∈ range k, e (j + 1)) * X ^ e 0 * u (k + 1)
          = X ^ (∑ j ∈ range k, e (j + 1)) * X ^ e 0 *
              (y k + X ^ (e (k + 1) - e 0) * w (k + 1)) := by rw [y_eq, sub_add_cancel]
        _ = X ^ (∑ j ∈ range k, e (j + 1)) * X ^ e (k + 1) * w (k + 1) +
              X ^ e 0 * s * (X ^ (∑ j ∈ range k, e (j + 1)) * w k) := by
            rw [← hw, split]
            ring

/-- A series with increasing slopes is the infinite product of factors 1 + z q^(e_k) (1 + O(q)). -/
theorem exists_formal_product {e : ℕ → ℕ} (he : StrictMono e) {f : ℤ⟦X⟧⟦X⟧} (hf : Slopes e f) :
    ∃ s : ℕ → ℤ⟦X⟧, (∀ k, constantCoeff (s k) = 1) ∧ ∀ K,
      modq (e K) f = modq (e K) (∏ k ∈ range K, (1 + X * PowerSeries.C (X ^ e k * s k))) := by
  have shift : ∀ n, StrictMono fun j => e (j + n) := fun n i j h => he (Nat.add_lt_add_right h n)
  have step : ∀ n (g : {g // Slopes (fun j => e (j + n)) g}),
      ∃ (s : ℤ⟦X⟧) (g' : {g // Slopes (fun j => e (j + (n + 1))) g}), constantCoeff s = 1 ∧
        g.1 = (1 + X * PowerSeries.C (X ^ e n * s)) * g'.1 := fun n g => by
    obtain ⟨s, g', sc, hg', eq⟩ := exists_factor (shift n) g.2
    have same : (fun j => e (j + 1 + n)) = fun j => e (j + (n + 1)) := by
      funext j
      rw [show j + 1 + n = j + (n + 1) by omega]
    refine ⟨s, ⟨g', same ▸ hg'⟩, sc, ?_⟩
    simpa only [zero_add] using eq
  choose s next sc eq using step
  let G : (n : ℕ) → {g // Slopes (fun j => e (j + n)) g} := fun n =>
    Nat.rec ⟨f, hf⟩ (fun n g => next n g) n
  refine ⟨fun n => s n (G n), fun n => sc n (G n), fun K => ?_⟩
  have prod : ∀ K, f = (∏ k ∈ range K, (1 + X * PowerSeries.C (X ^ e k * s k (G k)))) * (G K).1 := by
    intro K
    induction K with
    | zero => exact (one_mul f).symm
    | succ K ih => rw [prod_range_succ, mul_assoc, ← eq K (G K), ← ih]
  have rest : modq (e K) (G K).1 = modq (e K) 1 := by
    obtain ⟨u, u0, -, hu⟩ := (G K).2
    refine modq_eq_iff.mpr fun k n hn => ?_
    rw [hu, coeff_one]
    cases k with
    | zero => rw [u0]; simp
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k), map_zero, sum_range_succ', zero_add]
      exact X_pow_dvd_iff.mp ((pow_dvd_pow X (Nat.le_add_left _ _)).mul_right _) n hn
  conv_lhs => rw [prod K]
  rw [map_mul, rest, map_one, mul_one]

/-! ## The generating function -/

theorem chainSum_mono {σ : ℕ → ℕ} (h : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (hpos : ∀ x, 0 < x → 0 < σ x) (k : ℕ) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    PartitionTheory.chainSum σ a k ≤ PartitionTheory.chainSum σ b k := by
  induction k generalizing a b with
  | zero => exact le_rfl
  | succ k ih => exact Nat.add_le_add hab (ih (hpos a ha) (h a b ha hab))

theorem chainSum_eq_sum (σ : ℕ → ℕ) (m k : ℕ) :
    PartitionTheory.chainSum σ m k = ∑ j ∈ range k, σ^[j] m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => rw [PartitionTheory.chainSum, ih, sum_range_succ', add_comm]; rfl

/-- The greedy chain is the only composition with k parts of least weight. -/
theorem count_chain {σ : ℕ → ℕ} (h : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (hpos : ∀ x, 0 < x → 0 < σ x) (k : ℕ) {m : ℕ} (hm : 0 < m) :
    (∀ n < PartitionTheory.chainSum σ m k, count (fun x => σ x) k n m = 0) ∧
      count (fun x => σ x) k (PartitionTheory.chainSum σ m k) m = 1 := by
  induction k generalizing m with
  | zero => simp [PartitionTheory.chainSum, count_zero]
  | succ k ih =>
    rw [PartitionTheory.chainSum]
    constructor
    · intro n hn
      rw [count_succ]
      refine sum_eq_zero fun x hx => ?_
      have hx := mem_Icc.mp hx
      split
      · rename_i hmx
        have hmx : m ≤ x := by exact_mod_cast hmx
        have := chainSum_mono h hpos k (hpos m hm) (h m x hm hmx)
        exact (ih (hpos x hx.1)).1 _ (by omega)
      · rfl
    · rw [count_succ, sum_eq_single m]
      · rw [ite_eq_left le_rfl, Nat.add_sub_cancel_left]
        exact (ih (hpos m hm)).2
      · intro x hx ne
        have hx := mem_Icc.mp hx
        split
        · rename_i hmx
          have hmx : m ≤ x := by exact_mod_cast hmx
          have := chainSum_mono h hpos k (hpos m hm) (h m x hm hmx)
          exact (ih (hpos x hx.1)).1 _ (by omega)
        · rfl
      · intro hn
        exact (hn (mem_Icc.mpr ⟨hm, Nat.le_add_right _ _⟩)).elim

/-- The slopes of the generating function are the terms of the greedy chain. -/
theorem slopes_gf {σ : ℕ → ℕ} (h : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (hpos : ∀ x, 0 < x → 0 < σ x) {m : ℕ} (hm : 0 < m) :
    Slopes (fun j => σ^[j] m) (gf (fun x => σ x) m) := by
  have dvd : ∀ k, X ^ (∑ j ∈ range k, σ^[j] m) ∣ coeff k (gf (fun x => σ x) m) := fun k =>
    X_pow_dvd_iff.mpr fun n hn => by
      rw [coeff_gf, (count_chain h hpos k hm).1 n (by rwa [chainSum_eq_sum]), Nat.cast_zero]
  choose u hu using dvd
  refine ⟨u, ?_, fun k => ?_, hu⟩
  · have := hu 0
    rw [coeff_zero_gf, range_zero, sum_empty, pow_zero, one_mul] at this
    exact this.symm
  · have := congrArg (coeff (∑ j ∈ range k, σ^[j] m)) (hu k)
    rw [coeff_gf, ← chainSum_eq_sum, (count_chain h hpos k hm).2, coeff_X_pow_mul',
      ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, Nat.cast_one] at this
    exact this.symm

/-- F(z) = ∏ (1 + z r_k) with r_k = q^(σ^k(1)) (1 + O(q)). The first K factors determine F
modulo q^(σ^K(1)). -/
theorem formal_product {σ : ℕ → ℕ} (h : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (lt : ∀ x, 0 < x → x < σ x) :
    ∃ s : ℕ → ℤ⟦X⟧, (∀ k, constantCoeff (s k) = 1) ∧ ∀ K,
      modq (σ^[K] 1) (gf (fun x => σ x) 1) =
        modq (σ^[K] 1) (∏ k ∈ range K, (1 + X * PowerSeries.C (X ^ σ^[k] 1 * s k))) := by
  have pos : ∀ j, 0 < σ^[j] 1 := fun j => by
    induction j with
    | zero => exact one_pos
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (lt _ ih)
  have mono : StrictMono fun j => σ^[j] 1 := strictMono_nat_of_lt_succ fun j => by
    rw [Function.iterate_succ_apply']
    exact lt _ (pos j)
  have slopes := slopes_gf h (fun x hx => hx.trans (lt x hx)) one_pos
  rw [Nat.cast_one] at slopes
  exact exists_formal_product mono slopes

end Extensions.GeneratingFunction
