module

public import Extensions.WeightedWords
public import Extensions.SuccessorSums
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

/-!
# The generating function of the interpart restricted compositions

Let F_m(z) = ∑ z^k q^n over the compositions of n ≥ 0 with k parts, first part at least m, and
consecutive parts a, b satisfying σ(a) ≤ b. The empty composition is included. It is a power
series in z whose coefficients are power series in q. Here σ takes values in ℕ∞. For the
restrictions σ : ℕ → ℕ of the thesis, the coefficients sum over k to C(n, m).

Chapter 3 (`thesis/irc/irc.tex`) and `thesis/cfw/cfw.tex` leave open the generating function of
a general class. The results below hold as identities of formal power series.

| Statement | Declarations |
|---|---|
| the coefficients of F_m, and their sum C(n, m) | `count`, `gf`, `C_eq_sum_count` |
| F_m = F_{m+1} + z q^m F_{σ(m)}, the recurrence `the-nirc` | `gf_step` |
| det(1 - zT) F = det(1 + zU) modulo q^(M+1), for the M × M matrices of steps | `det_mul_gf` |
| F_σ(z) F_σ*(-z) = 1 for nondecreasing σ | `gf_mul_dual` |
| the closed form for σ(x) = rx + d | `affine_coeff` |
| F(1) = ∏ 1/(1 - q^[j]) for σ(x) = rx, with r ≥ 1 | `hickerson_product` |
| F_m (1 - zq^p) = (words below p) F_{p+1} at a fixed point p | `gf_fixed` |
| R_m R_{m+1} ⋯ R_{σ(m)-1} = R_{m+1} ⋯ R_{σ(m)-1} + zq^m, for R_m = F_m / F_{m+1} | `ratio_mul_prod` |
-/

namespace Extensions.GeneratingFunction

open Finset PowerSeries Extensions.IRC Extensions.Words

/-! ## The coefficients -/

/-- A composition of n with k parts, restricted by σ, whose first part is at least s. -/
def IsWord (σ : ℕ → ℕ∞) (k n : ℕ) (s : ℕ∞) (l : List ℕ) : Prop :=
  l.length = k ∧ l.sum = n ∧ (∀ x ∈ l, 0 < x) ∧ l.IsChain (fun a b => σ a ≤ (b : ℕ∞)) ∧
    ∀ x ∈ l.head?, s ≤ (x : ℕ∞)

/-- The number of these compositions. -/
noncomputable def count (σ : ℕ → ℕ∞) (k n : ℕ) (s : ℕ∞) : ℕ := {l | IsWord σ k n s l}.ncard

theorem isWord_zero (σ : ℕ → ℕ∞) (n : ℕ) (s : ℕ∞) (l : List ℕ) :
    IsWord σ 0 n s l ↔ l = [] ∧ n = 0 := by
  constructor
  · rintro ⟨h, rfl, -⟩
    obtain rfl := List.length_eq_zero_iff.mp h
    simp
  · rintro ⟨rfl, rfl⟩
    simp [IsWord]

theorem isWord_succ (σ : ℕ → ℕ∞) (k n : ℕ) (s : ℕ∞) (l : List ℕ) :
    IsWord σ (k + 1) n s l ↔
      ∃ x ∈ Icc 1 n, s ≤ (x : ℕ∞) ∧ ∃ t, IsWord σ k (n - x) (σ x) t ∧ x :: t = l := by
  constructor
  · rintro ⟨len, sum, pos, chain, head⟩
    cases l with
    | nil => simp at len
    | cons x t =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.sum_cons, List.mem_cons,
        forall_eq_or_imp, List.isChain_cons, List.head?_cons, Option.mem_some_iff,
        forall_eq'] at len sum pos chain head
      exact ⟨x, mem_Icc.mpr ⟨pos.1, by omega⟩, head, t,
        ⟨len, by omega, pos.2, chain.2, chain.1⟩, rfl⟩
  · rintro ⟨x, hx, hs, t, ⟨len, sum, pos, chain, head⟩, rfl⟩
    have := mem_Icc.mp hx
    exact ⟨by simp [len], by simp only [List.sum_cons]; omega,
      by simpa using ⟨by omega, pos⟩, List.isChain_cons.mpr ⟨head, chain⟩, by simpa using hs⟩

theorem finite_isWord (σ : ℕ → ℕ∞) (k n : ℕ) (s : ℕ∞) : {l | IsWord σ k n s l}.Finite := by
  induction k generalizing n s with
  | zero => exact (Set.finite_singleton []).subset fun l h => ((isWord_zero σ n s l).mp h).1
  | succ k ih =>
    refine ((Icc 1 n).finite_toSet.biUnion fun x _ => (ih (n - x) (σ x)).image (x :: ·)).subset ?_
    intro l h
    obtain ⟨x, hx, -, t, ht, rfl⟩ := (isWord_succ σ k n s l).mp h
    exact Set.mem_biUnion hx ⟨t, ht, rfl⟩

theorem count_zero (σ : ℕ → ℕ∞) (n : ℕ) (s : ℕ∞) : count σ 0 n s = if n = 0 then 1 else 0 := by
  simp only [count, isWord_zero]
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [h]

theorem count_succ (σ : ℕ → ℕ∞) (k n : ℕ) (s : ℕ∞) :
    count σ (k + 1) n s = ∑ x ∈ Icc 1 n, if s ≤ (x : ℕ∞) then count σ k (n - x) (σ x) else 0 := by
  classical
  let part := fun x : ℕ => if s ≤ (x : ℕ∞) then
    (finite_isWord σ k (n - x) (σ x)).toFinset.image (x :: ·) else ∅
  have e : {l | IsWord σ (k + 1) n s l} = ((Icc 1 n).biUnion part : Finset (List ℕ)) := by
    ext l
    simp only [Set.mem_ofPred_eq, isWord_succ, coe_biUnion, Set.mem_iUnion, part]
    refine exists_congr fun x => ?_
    by_cases hs : s ≤ (x : ℕ∞) <;> simp [hs]
  rw [count, e, Set.ncard_coe_finset, card_biUnion]
  · refine sum_congr rfl fun x _ => ?_
    simp only [part]
    split
    · rw [card_image_of_injective _ List.cons_injective, count,
        ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    · rfl
  · intro x _ y _ hxy
    refine disjoint_left.mpr fun l hx hy => hxy ?_
    simp only [part] at hx hy
    split at hx <;> split at hy <;> simp only [mem_image, notMem_empty] at hx hy
    obtain ⟨t, -, rfl⟩ := hx
    obtain ⟨u, -, h⟩ := hy
    exact (List.cons.inj h).1.symm

/-- No composition of n starts above n. -/
theorem count_of_lt (σ : ℕ → ℕ∞) (k : ℕ) {n : ℕ} {s : ℕ∞} (h : (n : ℕ∞) < s) :
    count σ (k + 1) n s = 0 := by
  rw [count_succ]
  refine sum_eq_zero fun x hx => ite_eq_right fun hs => ?_
  have : (x : ℕ∞) ≤ n := by exact_mod_cast (mem_Icc.mp hx).2
  exact absurd (hs.trans this) (not_le.mpr h)

/-- With letters up to M of weight q^x, the weighted count has the coefficients `count` up to
q^M and smaller ones beyond. -/
theorem coeff_wsum (σ : ℕ → ℕ∞) (M k n : ℕ) (s : ℕ∞) :
    (wsum σ (fun x => (Polynomial.X : Polynomial ℕ) ^ x) M k s).coeff n ≤ count σ k n s ∧
      (n ≤ M → (wsum σ (fun x => (Polynomial.X : Polynomial ℕ) ^ x) M k s).coeff n =
        count σ k n s) := by
  induction k generalizing n s with
  | zero => simp [wsum, count_zero, Polynomial.coeff_one]
  | succ k ih =>
    have e : (wsum σ (fun x => (Polynomial.X : Polynomial ℕ) ^ x) M (k + 1) s).coeff n =
        ∑ x ∈ Icc 1 M, if x ≤ n then (if s ≤ (x : ℕ∞) then
          (wsum σ (fun x => (Polynomial.X : Polynomial ℕ) ^ x) M k (σ x)).coeff (n - x) else 0)
          else 0 := by
      rw [wsum, Polynomial.finsetSum_coeff]
      refine sum_congr rfl fun x _ => ?_
      split <;> simp [Polynomial.coeff_X_pow_mul']
    rw [e, ← sum_filter, count_succ]
    constructor
    · refine (sum_le_sum fun x _ => ?_).trans (sum_le_sum_of_subset (s := _) (t := Icc 1 n) ?_)
      · split
        · exact (ih (n - x) (σ x)).1
        · exact le_rfl
      · intro x hx
        simp only [mem_filter, mem_Icc] at hx ⊢
        omega
    · intro hn
      refine sum_congr ?_ fun x hx => ?_
      · ext x
        simp only [mem_filter, mem_Icc]
        omega
      · split
        · exact (ih (n - x) (σ x)).2 (by omega)
        · rfl

/-! ## The generating function -/

/-- F_s(z), a power series in z over the power series in q. -/
noncomputable def gf (σ : ℕ → ℕ∞) (s : ℕ∞) : ℤ⟦X⟧⟦X⟧ :=
  PowerSeries.mk fun k => PowerSeries.mk fun n => (count σ k n s : ℤ)

/-- The weight q^x of a part x. -/
noncomputable def qpow (x : ℕ) : ℤ⟦X⟧ := X ^ x

theorem coeff_gf (σ : ℕ → ℕ∞) (s : ℕ∞) (k n : ℕ) :
    coeff n (coeff k (gf σ s)) = count σ k n s := by
  rw [gf, coeff_mk, coeff_mk]

theorem coeff_series_qpow (σ : ℕ → ℕ∞) (s : ℕ∞) (k : ℕ) {n M : ℕ} (h : n ≤ M) :
    coeff n (coeff k (series σ qpow M s)) = count σ k n s := by
  let f : Polynomial ℕ →+* ℤ⟦X⟧ :=
    (Polynomial.coeToPowerSeries.ringHom (R := ℤ)).comp (Polynomial.mapRingHom (Nat.castRingHom ℤ))
  have e : qpow = fun x => f (Polynomial.X ^ x) := by
    funext x
    simp [f, qpow]
  rw [coeff_series, e, ← map_wsum f, ← (coeff_wsum σ M k n s).2 h]
  simp [f]

/-- Reduction of the coefficients of z^k modulo q^N. -/
noncomputable def modq (N : ℕ) : ℤ⟦X⟧⟦X⟧ →+* (ℤ⟦X⟧ ⧸ Ideal.span {(X : ℤ⟦X⟧) ^ N})⟦X⟧ :=
  PowerSeries.map (Ideal.Quotient.mk _)

theorem modq_eq_iff {N : ℕ} {f g : ℤ⟦X⟧⟦X⟧} :
    modq N f = modq N g ↔ ∀ k, ∀ n < N, coeff n (coeff k f) = coeff n (coeff k g) := by
  rw [PowerSeries.ext_iff]
  simp only [modq, coeff_map, Ideal.Quotient.eq,
    Ideal.mem_span_singleton, X_pow_dvd_iff, map_sub, sub_eq_zero]

theorem eq_of_modq {f g : ℤ⟦X⟧⟦X⟧} (h : ∀ N, modq N f = modq N g) : f = g := by
  ext k n
  exact modq_eq_iff.mp (h (n + 1)) k n (Nat.lt_succ_self n)

theorem modq_gf (σ : ℕ → ℕ∞) (s : ℕ∞) {N M : ℕ} (h : N ≤ M + 1) :
    modq N (gf σ s) = modq N (series σ qpow M s) :=
  modq_eq_iff.mpr fun k n hn => by rw [coeff_gf, coeff_series_qpow σ s k (by omega)]

theorem modq_evalNegHom (N : ℕ) (f : ℤ⟦X⟧⟦X⟧) :
    modq N (evalNegHom f) = evalNegHom (modq N f) := by
  ext k : 1
  simp [modq, evalNegHom, coeff_rescale]

/-! ## The identities -/

/-- The recurrence `the-nirc`: the first part is m, or it is larger. -/
theorem gf_step (σ : ℕ → ℕ∞) {m : ℕ} (hm : 0 < m) :
    gf σ m = gf σ (m + 1 : ℕ) + X * (PowerSeries.C (X ^ m) * gf σ (σ m)) := by
  refine eq_of_modq fun N => ?_
  have h : N ≤ N + m + 1 := by omega
  rw [map_add, map_mul, map_mul, modq_gf σ _ h, modq_gf σ _ h, modq_gf σ _ h, ← map_mul, ← map_mul,
    ← map_add, series_step σ qpow hm (by omega)]
  rfl

/-- The determinant form. The matrices T and U have rows and columns 1, …, M, with
T(x, y) = [σ(x) ≤ y] q^y and U(x, y) = [y < σ(x)] q^y. -/
theorem det_mul_gf (σ : ℕ → ℕ∞) (M : ℕ) {s : ℕ∞} (hs : s ≤ 1) :
    modq (M + 1) (detT σ qpow M * gf σ s) = modq (M + 1) (detU σ qpow M) := by
  rw [map_mul, modq_gf σ s le_rfl, ← map_mul, det_mul_series σ qpow M hs]

/-- F_σ(z) F_σ*(-z) = 1 for a nondecreasing restriction. -/
theorem gf_mul_dual {σ : ℕ → ℕ∞} (h : Mono σ) :
    gf σ 1 * evalNegHom (gf (dual σ) 1) = 1 := by
  refine eq_of_modq fun N => ?_
  have hN : N ≤ N + 1 := Nat.le_succ N
  rw [map_mul, modq_gf σ 1 hN, modq_evalNegHom, modq_gf (dual σ) 1 hN, ← modq_evalNegHom,
    ← map_mul, series_mul_dual h]

theorem coeff_zero_gf (σ : ℕ → ℕ∞) (s : ℕ∞) : coeff 0 (gf σ s) = 1 := by
  ext n
  rw [coeff_gf, count_zero, coeff_one]
  split <;> simp

theorem coeff_gf_step (σ : ℕ → ℕ∞) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    coeff (k + 1) (gf σ m) =
      coeff (k + 1) (gf σ (m + 1 : ℕ)) + X ^ m * coeff k (gf σ (σ m)) := by
  rw [gf_step σ hm, map_add, coeff_succ_X_mul, coeff_C_mul]

theorem X_pow_dvd_coeff_gf (σ : ℕ → ℕ∞) (k m : ℕ) : X ^ m ∣ coeff (k + 1) (gf σ m) :=
  X_pow_dvd_iff.mpr fun n hn => by
    rw [coeff_gf, count_of_lt σ k (by exact_mod_cast hn), Nat.cast_zero]

/-! ## The restrictions of the thesis -/

/-- For σ : ℕ → ℕ the compositions counted here are those of Chapter 3. -/
theorem isWord_iff_bounded (σ : ℕ → ℕ) {k : ℕ} (hk : 0 < k) (n m : ℕ) (l : List ℕ) :
    IsWord (fun x => σ x) k n m l ↔ Bounded σ n m l ∧ l.length = k := by
  have chain : ∀ l : List ℕ, l.IsChain (fun a b => (σ a : ℕ∞) ≤ (b : ℕ∞)) ↔ Adjacent σ l := by
    intro l
    induction l with
    | nil => simp [Adjacent]
    | cons a t ih =>
      cases t with
      | nil => simp [Adjacent]
      | cons b t => rw [List.isChain_cons_cons, ih, Nat.cast_le, Adjacent]
  rw [IsWord, chain]
  cases l with
  | nil => simp [Bounded, IsIRC, hk.ne]
  | cons x t =>
    simp only [Bounded, IsIRC, List.head?_cons, Option.mem_some_iff, forall_eq', Nat.cast_le,
      List.headD_cons, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    tauto

/-- C(n, m) is the coefficient of q^n in F_m(1). -/
theorem C_eq_sum_count (σ : ℕ → ℕ) (hpos : ∀ x, 0 < x → 0 < σ x) {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) : IRC.C σ n m = ∑ k ∈ range (n + 1), count (fun x => σ x) k n m := by
  classical
  have len : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum := by
    intro l h
    induction l with
    | nil => simp
    | cons x t ih =>
      have := h x (by simp)
      have := ih fun y hy => h y (by simp [hy])
      simp only [List.length_cons, List.sum_cons]
      omega
  rw [IRC.C, card_eq_sum_card_fiberwise (f := List.length) (t := range (n + 1))]
  · refine sum_congr rfl fun k _ => ?_
    rw [count, ← Set.ncard_coe_finset]
    congr 1
    ext l
    simp only [coe_filter, List.mem_toFinset, Set.mem_ofPred_eq, mem_ircs_iff σ hpos n m hm]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [isWord_zero]
      constructor
      · rintro ⟨h, e⟩
        exact (h.1.1 (List.length_eq_zero_iff.mp e)).elim
      · rintro ⟨-, rfl⟩
        omega
    · exact (isWord_iff_bounded σ hk n m l).symm
  · intro l hl
    have h := (mem_ircs_iff σ hpos n m hm l).mp (List.mem_toFinset.mp hl)
    have := len l h.1.2.2.1
    rw [h.1.2.1] at this
    exact mem_coe.mpr (mem_range.mpr (by omega))

/-! ## Affine restrictions -/

/-- 1 + r + ⋯ + r^(j-1) -/
def geom (r j : ℕ) : ℕ := ∑ i ∈ range j, r ^ i

theorem geom_succ (r j : ℕ) : geom r (j + 1) = 1 + r * geom r j := by
  rw [geom, sum_range_succ', pow_zero, add_comm, geom, mul_sum]
  simp only [pow_succ']

theorem chainSum_affine_add (r d e k m : ℕ) :
    PartitionTheory.chainSum (fun x => r * x + d) (m + e) k =
      PartitionTheory.chainSum (fun x => r * x + d) m k + e * geom r k := by
  induction k generalizing m e with
  | zero => simp [PartitionTheory.chainSum, geom]
  | succ k ih =>
    rw [PartitionTheory.chainSum, PartitionTheory.chainSum,
      show r * (m + e) + d = r * m + d + r * e by ring, ih, geom_succ]
    ring

/-- For σ(x) = rx + d the coefficient of z^k in F_m is q^S(m,k) / ∏ (1 - q^[j]) over
1 ≤ j ≤ k, where S(m, k) is the sum of the first k terms of the chain from m and
[j] = 1 + r + ⋯ + r^(j-1). The case r = 0 gives compositions with a least part, r = 1 gives
partitions with a least difference, and d = 0 gives r-Hickerson partitions. -/
theorem affine_coeff (r d k : ℕ) {m : ℕ} (hm : 0 < m) (hrd : 0 < r + d) :
    coeff k (gf (fun x => (r * x + d : ℕ)) m) * ∏ j ∈ range k, (1 - X ^ geom r (j + 1)) =
      X ^ PartitionTheory.chainSum (fun x => r * x + d) m k := by
  induction k generalizing m with
  | zero => simp [coeff_zero_gf, PartitionTheory.chainSum]
  | succ k ih =>
    set σ : ℕ → ℕ := fun x => r * x + d
    set D : ℤ⟦X⟧ := ∏ j ∈ range (k + 1), (1 - X ^ geom r (j + 1))
    let H : ℕ → ℤ⟦X⟧ := fun m =>
      coeff (k + 1) (gf (fun x => σ x) m) * D - X ^ PartitionTheory.chainSum σ m (k + 1)
    have step : ∀ m, 0 < m → H m = H (m + 1) := fun m hm => by
      have hs : 0 < σ m := by
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · exact Nat.add_pos_right _ (by omega)
        · exact Nat.add_pos_left (Nat.mul_pos hr hm) _
      have e := chainSum_affine_add r d 1 (k + 1) m
      simp only [H, D]
      rw [coeff_gf_step _ hm, add_mul, e, prod_range_succ, mul_assoc (X ^ m),
        ← mul_assoc (coeff k _), ih hs, one_mul, pow_add, PartitionTheory.chainSum, pow_add]
      ring
    have far : ∀ j, H m = H (m + j) := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [ih, step _ (by omega), add_assoc]
    have small : ∀ m, X ^ m ∣ H m := fun m =>
      dvd_sub ((X_pow_dvd_coeff_gf _ k m).mul_right _)
        (pow_dvd_pow _ (by rw [PartitionTheory.chainSum]; exact Nat.le_add_right _ _))
    have zero : H m = 0 := by
      ext n
      rw [far (n + 1), X_pow_dvd_iff.mp (small (m + (n + 1))) n (by omega), map_zero]
    exact sub_eq_zero.mp zero

/-- For σ(x) = rx with r ≥ 1 the sum over the number of parts telescopes, and
F(1) = ∏ 1 / (1 - q^[j]). With `C_eq_sum_count` this is the product for r-Hickerson partitions, and
Euler's product for partitions when r = 1. -/
theorem hickerson_product {r : ℕ} (hr : 0 < r) (K : ℕ) :
    (∑ k ∈ range (K + 1), coeff k (gf (fun x => (r * x : ℕ)) 1)) *
      ∏ j ∈ range K, (1 - X ^ geom r (j + 1)) = 1 := by
  have chain : ∀ k m, PartitionTheory.chainSum (fun x => r * x) m k = m * geom r k := by
    intro k
    induction k with
    | zero => simp [PartitionTheory.chainSum, geom]
    | succ k ih =>
      intro m
      rw [PartitionTheory.chainSum, ih, geom_succ]
      ring
  induction K with
  | zero => simp [coeff_zero_gf]
  | succ K ih =>
    have last := affine_coeff r 0 (K + 1) one_pos (by omega)
    simp only [add_zero, chain, one_mul, Nat.cast_one] at last
    rw [sum_range_succ, add_mul, last, prod_range_succ, ← mul_assoc, ih]
    ring

/-! ## Fixed points -/

/-- A fixed point p contributes the factor 1 / (1 - zq^p) and separates the letters below it from
those above it. The first factor on the right counts the words with letters below p. -/
theorem gf_fixed {σ : ℕ → ℕ∞} (h : Mono σ) (ge : ∀ x : ℕ, 0 < x → (x : ℕ∞) ≤ σ x) {p : ℕ}
    (hp : σ p = p) {m : ℕ} (hm : 0 < m) (hmp : m ≤ p) :
    gf σ m * (1 - X * PowerSeries.C (X ^ p)) =
      series σ qpow (p - 1) m * gf σ (p + 1 : ℕ) := by
  induction d : p - m using Nat.strong_induction_on generalizing m with
  | _ d ih =>
    rcases Nat.eq_or_lt_of_le hmp with rfl | lt
    · rw [series_of_lt σ qpow (by exact_mod_cast Nat.sub_lt hm one_pos), one_mul]
      have e := gf_step σ hm
      rw [hp] at e
      linear_combination e
    · have up := ih (p - (m + 1)) (by omega) (Nat.succ_pos m) lt rfl
      have step := gf_step σ hm
      have step' := series_step σ qpow hm (show m ≤ p - 1 by omega)
      have top : σ m ≤ p := hp ▸ h m p hm hmp
      obtain ⟨s, hs⟩ : ∃ s : ℕ, σ m = s := ⟨(σ m).toNat,
        (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top p) top)).symm⟩
      have low := ge m hm
      rw [hs] at step step' top low
      have top : s ≤ p := by exact_mod_cast top
      have low : m ≤ s := by exact_mod_cast low
      simp only [qpow] at step' up
      rcases Nat.eq_or_lt_of_le low with rfl | low
      · have unit : IsUnit (1 - (X : ℤ⟦X⟧⟦X⟧) * PowerSeries.C (X ^ m)) := by
          rw [PowerSeries.isUnit_iff_constantCoeff]
          simp
        refine unit.mul_left_cancel ?_
        linear_combination (1 - X * PowerSeries.C (X ^ p)) * step + up - gf σ (p + 1 : ℕ) * step'
      · have over := ih (p - s) (by omega) (by omega) top rfl
        linear_combination (1 - X * PowerSeries.C (X ^ p)) * step + up +
          X * PowerSeries.C (X ^ m) * over - gf σ (p + 1 : ℕ) * step'

/-! ## The continued fraction -/

theorem isUnit_gf (σ : ℕ → ℕ∞) (s : ℕ∞) : IsUnit (gf σ s) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_zero_gf]
  exact isUnit_one

/-- R_m = F_m / F_{m+1} -/
noncomputable def ratio (σ : ℕ → ℕ∞) (m : ℕ) : ℤ⟦X⟧⟦X⟧ :=
  gf σ m * Ring.inverse (gf σ (m + 1 : ℕ))

theorem ratio_mul (σ : ℕ → ℕ∞) (m : ℕ) : ratio σ m * gf σ (m + 1 : ℕ) = gf σ m := by
  rw [ratio, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_gf σ _), mul_one]

theorem prod_ratio_mul (σ : ℕ → ℕ∞) {a b : ℕ} (h : a ≤ b) :
    (∏ j ∈ Ico a b, ratio σ j) * gf σ b = gf σ a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [prod_Ico_succ_top hab, mul_assoc, ratio_mul, ih]

/-- R_m = 1 + zq^m / (R_{m+1} ⋯ R_{σ(m)-1}) with the denominator cleared. For σ(x) = x + 2 this
is the step of the Rogers–Ramanujan continued fraction. -/
theorem ratio_mul_prod (σ : ℕ → ℕ) {m : ℕ} (hm : 0 < m) (h : m < σ m) :
    ratio (fun x => σ x) m * ∏ j ∈ Ico (m + 1) (σ m), ratio (fun x => σ x) j =
      ∏ j ∈ Ico (m + 1) (σ m), ratio (fun x => σ x) j + X * PowerSeries.C (X ^ m) := by
  have tail := prod_ratio_mul (fun x => σ x) (show m + 1 ≤ σ m from h)
  refine (isUnit_gf (fun x => σ x) (σ m)).mul_right_cancel ?_
  rw [mul_assoc, tail, ratio_mul, add_mul, tail, gf_step _ hm, mul_assoc]

end Extensions.GeneratingFunction
