module

public import Extensions.GeneratingFunction
public import Mathlib.RingTheory.Ideal.Quotient.Defs

@[expose] public section

/-!
# The generating function of the succession rule

Let σ : ℕ → ℕ have positive values; it need not be nondecreasing. Let W_a be the series in q for
the words in the class that end in a, with W_0 = 1 for the empty word, and write S(c, j) for the
sum of the first j terms of the greedy chain from c. Then

  (1 - q)(F(1) - 1) = q + ∑_{a ≥ 0} W_a ∑_{j ≥ 2} q^(S(a+1, j) - a).

The term for a and j is what the succession rule writes when it raises a last part a to a + 1 and
follows it by j - 1 further terms of the chain. For partitions the identity is one of Euler's.

| Statement | Declarations |
|---|---|
| the words that end in c | `endCount`, `C_eq_sum_endCount` |
| the recurrence on the last part | `endCount_eq` |
| the identity | `successor_identity` |
-/

namespace Extensions.GeneratingFunction

open Finset PowerSeries Extensions.IRC

/-! ## Words by last part -/

/-- The number of compositions of n in the class with last part c. -/
def endCount (σ : ℕ → ℕ) (n c : ℕ) : ℕ :=
  #((ircs σ n 1).toFinset.filter fun l => l.getLast? = some c)

theorem mem_words {σ : ℕ → ℕ} (hpos : ∀ x, 0 < x → 0 < σ x) {n : ℕ} {l : List ℕ} :
    l ∈ (ircs σ n 1).toFinset ↔ IsIRC σ n l := by
  rw [List.mem_toFinset, mem_ircs_iff σ hpos n 1 one_pos, Bounded, and_iff_left_iff_imp]
  rintro ⟨ne, -, pos, -⟩
  cases l with
  | nil => exact (ne rfl).elim
  | cons x t => exact pos x List.mem_cons_self

theorem last_mem_Icc {σ : ℕ → ℕ} {n c : ℕ} {l : List ℕ} (h : IsIRC σ n l)
    (hc : l.getLast? = some c) : c ∈ Icc 1 n := by
  have mem := List.mem_of_getLast? hc
  exact mem_Icc.mpr ⟨h.2.2.1 c mem, h.2.1 ▸ List.le_sum_of_mem mem⟩

theorem endCount_of_lt {σ : ℕ → ℕ} (hpos : ∀ x, 0 < x → 0 < σ x) {n c : ℕ} (h : n < c) :
    endCount σ n c = 0 := by
  rw [endCount, card_eq_zero, filter_eq_empty_iff]
  intro l hl hc
  have := mem_Icc.mp (last_mem_Icc ((mem_words hpos).mp hl) hc)
  omega

/-- The compositions of n are sorted by their last part. -/
theorem C_eq_sum_endCount {σ : ℕ → ℕ} (hpos : ∀ x, 0 < x → 0 < σ x) {n N : ℕ} (h : n ≤ N) :
    IRC.C σ n 1 = ∑ c ∈ Icc 1 N, endCount σ n c := by
  rw [IRC.C, card_eq_sum_card_fiberwise (f := fun l => l.getLastD 0) (t := Icc 1 N)]
  · refine sum_congr rfl fun c hc => ?_
    rw [endCount]
    congr 1
    refine filter_congr fun l hl => ?_
    have ne := ((mem_words hpos).mp hl).1
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne]
    simp
  · intro l hl
    have irc := (mem_words hpos).mp (mem_coe.mp hl)
    have := mem_Icc.mp (last_mem_Icc irc (List.getLast?_eq_some_getLast irc.1))
    show l.getLastD 0 ∈ (Icc 1 N : Finset ℕ)
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast irc.1, Option.getD_some]
    exact mem_Icc.mpr ⟨this.1, this.2.trans h⟩

theorem adjacent_concat (σ : ℕ → ℕ) (t : List ℕ) (c : ℕ) :
    Adjacent σ (t ++ [c]) ↔ Adjacent σ t ∧ ∀ p ∈ t.getLast?, σ p ≤ c := by
  induction t with
  | nil => simp [Adjacent]
  | cons a t ih =>
    cases t with
    | nil => simp [Adjacent]
    | cons b t =>
      rw [List.cons_append, List.cons_append, Adjacent, ← List.cons_append, ih, Adjacent, and_assoc]
      simp

/-- Remove the last part c. Either nothing is left, or the word left ends in some p with
σ(p) ≤ c. -/
theorem endCount_eq {σ : ℕ → ℕ} (hpos : ∀ x, 0 < x → 0 < σ x) {n c N : ℕ} (hc : 0 < c)
    (hcn : c ≤ n) (hN : n ≤ N) : endCount σ n c =
      (if n = c then 1 else 0) + ∑ p ∈ Icc 1 N, if σ p ≤ c then endCount σ (n - c) p else 0 := by
  let rest : Finset (List ℕ) := (Icc 1 N).biUnion fun p => if σ p ≤ c then
    (ircs σ (n - c) 1).toFinset.filter (fun l => l.getLast? = some p) else ∅
  let first : Finset (List ℕ) := if n = c then {[]} else ∅
  have mem_rest : ∀ t, t ∈ rest ↔ IsIRC σ (n - c) t ∧ ∀ p ∈ t.getLast?, σ p ≤ c := fun t => by
    simp only [rest, mem_biUnion]
    constructor
    · rintro ⟨p, -, ht⟩
      split at ht
      · rename_i hp
        have ht := mem_filter.mp ht
        refine ⟨(mem_words hpos).mp ht.1, fun p' hp' => ?_⟩
        rw [ht.2] at hp'
        obtain rfl := Option.some.inj hp'
        exact hp
      · exact (notMem_empty t ht).elim
    · rintro ⟨irc, last⟩
      have e := List.getLast?_eq_some_getLast irc.1
      have := mem_Icc.mp (last_mem_Icc irc e)
      refine ⟨_, mem_Icc.mpr ⟨this.1, by omega⟩, ?_⟩
      rw [ite_eq_left (last _ e)]
      exact mem_filter.mpr ⟨(mem_words hpos).mpr irc, e⟩
  have disj : Disjoint first rest := disjoint_left.mpr fun t h1 h2 => by
    simp only [first] at h1
    split at h1
    · exact ((mem_rest t).mp h2).1.1 (mem_singleton.mp h1)
    · exact notMem_empty t h1
  have image : (ircs σ n 1).toFinset.filter (fun l => l.getLast? = some c) =
      (first ∪ rest).image (· ++ [c]) := by
    ext l
    simp only [mem_filter, mem_words hpos, mem_image, mem_union, mem_rest]
    constructor
    · rintro ⟨⟨-, sum, pos, adj⟩, last⟩
      obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.mp last
      rw [adjacent_concat] at adj
      simp only [List.sum_append, List.sum_singleton] at sum
      refine ⟨t, ?_, rfl⟩
      rcases eq_or_ne t [] with rfl | ne
      · refine Or.inl ?_
        simp only [List.sum_nil, zero_add] at sum
        simp only [first]
        rw [ite_eq_left sum.symm]
        exact mem_singleton_self _
      · exact Or.inr ⟨⟨ne, by omega, fun x hx => pos x (List.mem_append_left _ hx), adj.1⟩, adj.2⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨by simp, ?_⟩, by simp⟩
      rcases ht with ht | ⟨⟨-, sum, pos, adj⟩, last⟩
      · simp only [first] at ht
        split at ht
        · rename_i e
          obtain rfl := mem_singleton.mp ht
          simpa [Adjacent, e] using hc
        · exact (notMem_empty t ht).elim
      · refine ⟨by simp only [List.sum_append, List.sum_singleton]; omega, fun x hx => ?_,
          (adjacent_concat σ t c).mpr ⟨adj, last⟩⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact pos x hx
        · rwa [List.mem_singleton.mp hx]
  rw [endCount, image, card_image_of_injective _ fun _ _ h => List.append_cancel_right h,
    card_union_of_disjoint disj, card_biUnion]
  · congr 1
    · simp only [first]
      split <;> rfl
    · refine sum_congr rfl fun p _ => ?_
      split <;> rfl
  · intro p _ p' _ ne
    refine disjoint_left.mpr fun t h1 h2 => ne ?_
    beta_reduce at h1 h2
    split at h1 <;> split at h2 <;> simp only [mem_filter, notMem_empty] at h1 h2
    exact Option.some.inj (h1.2.symm.trans h2.2)

/-! ## The identity -/

/-- W_a, with W_0 = 1 for the empty word. -/
noncomputable def ending (σ : ℕ → ℕ) (a : ℕ) : ℤ⟦X⟧ :=
  if a = 0 then 1 else PowerSeries.mk fun n => (endCount σ n a : ℤ)

/-- F(1) - 1 -/
noncomputable def nonempty (σ : ℕ → ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n => (IRC.C σ n 1 : ℤ)

/-- Reduction modulo q^(N+1). -/
noncomputable def cut (N : ℕ) : ℤ⟦X⟧ →+* ℤ⟦X⟧ ⧸ Ideal.span {(X : ℤ⟦X⟧) ^ (N + 1)} :=
  Ideal.Quotient.mk _

theorem cut_eq_iff {N : ℕ} {f g : ℤ⟦X⟧} : cut N f = cut N g ↔ ∀ n ≤ N, coeff n f = coeff n g := by
  rw [cut, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero, Nat.lt_succ_iff]

theorem cut_mul_X_pow {N k : ℕ} (h : N < k) (f : ℤ⟦X⟧) : cut N (X ^ k * f) = 0 := by
  rw [← map_zero (cut N), cut_eq_iff]
  intro n hn
  rw [coeff_X_pow_mul', ite_eq_right (by omega), map_zero]

/-- Raising the last part by one, or stepping exactly to σ of the last part, gives every word. -/
theorem ending_succ {σ : ℕ → ℕ} (hpos : ∀ x, 0 < x → 0 < σ x) (N a : ℕ) :
    cut N (ending σ (a + 1)) = cut N (X * ending σ a +
      X ^ (a + 1) * ∑ p ∈ range (N + 1), if σ (p + 1) = a + 1 then ending σ (p + 1) else 0) := by
  have recur : ∀ c, 0 < c → cut N (ending σ c) = cut N (X ^ c *
      (1 + ∑ p ∈ range (N + 1), if σ (p + 1) ≤ c then ending σ (p + 1) else 0)) := by
    intro c hc
    refine cut_eq_iff.mpr fun n hn => ?_
    rw [ending, ite_eq_right hc.ne', coeff_mk, coeff_X_pow_mul']
    split
    · rename_i hcn
      rw [endCount_eq hpos hc hcn (hn.trans (Nat.le_succ N)), map_add, map_sum, coeff_one,
        range_eq_Ico, sum_Ico_add' (fun p => coeff (n - c) (if σ p ≤ c then ending σ p else 0)) 0
          (N + 1) 1]
      push_cast
      congr 1
      · have e : n = c ↔ n - c = 0 := by omega
        simp only [e]
      · refine sum_congr ?_ fun p hp => ?_
        · ext p
          simp only [mem_Icc, mem_Ico]
          omega
        · have := (mem_Icc.mp hp).1
          split
          · rw [ending, ite_eq_right (by omega), coeff_mk]
          · simp
    · rw [endCount_of_lt hpos (by omega), Nat.cast_zero]
  have split : ∀ p, (if σ (p + 1) ≤ a + 1 then ending σ (p + 1) else 0) =
      (if σ (p + 1) ≤ a then ending σ (p + 1) else 0) +
        if σ (p + 1) = a + 1 then ending σ (p + 1) else 0 := fun p => by
    rcases lt_trichotomy (σ (p + 1)) (a + 1) with h | h | h
    · rw [ite_eq_left h.le, ite_eq_left (Nat.lt_succ_iff.mp h), ite_eq_right h.ne, add_zero]
    · rw [ite_eq_left h.le, ite_eq_right (by omega), ite_eq_left h, zero_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h.ne', add_zero]
  have raise : cut N (X ^ (a + 1) *
      (1 + ∑ p ∈ range (N + 1), if σ (p + 1) ≤ a then ending σ (p + 1) else 0)) =
        cut N (X * ending σ a) := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [sum_eq_zero fun p _ => ite_eq_right (by have := hpos (p + 1) (Nat.succ_pos p); omega)]
      simp [ending]
    · rw [map_mul (cut N) X, recur a ha, ← map_mul]
      congr 1
      ring
  rw [recur (a + 1) (Nat.succ_pos a), sum_congr rfl fun p _ => split p, sum_add_distrib, ← add_assoc,
    mul_add, map_add, raise, ← map_add]

/-- One round of the succession rule: sum over words with the last part c weighted by g(c). -/
theorem ending_round {σ : ℕ → ℕ} (hpos : ∀ x, 0 < x → 0 < σ x) (N : ℕ) (g : ℕ → ℤ⟦X⟧) :
    cut N (∑ a ∈ range (N + 1), ending σ (a + 1) * g (a + 1)) =
      cut N (X * ∑ a ∈ range (N + 1), ending σ a * g (a + 1)) +
        cut N (∑ a ∈ range (N + 1), ending σ (a + 1) * (X ^ σ (a + 1) * g (σ (a + 1)))) := by
  have collect : ∀ p, cut N (∑ a ∈ range (N + 1),
      (if σ (p + 1) = a + 1 then ending σ (p + 1) else 0) * (X ^ (a + 1) * g (a + 1))) =
        cut N (ending σ (p + 1) * (X ^ σ (p + 1) * g (σ (p + 1)))) := fun p => by
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (hpos (p + 1) (Nat.succ_pos p)).ne'
    by_cases h : s ∈ range (N + 1)
    · rw [sum_eq_single s, ite_eq_left hs, hs]
      · intro a _ ne
        rw [ite_eq_right (by omega), zero_mul]
      · exact fun h' => (h' h).elim
    · have h := mem_range.not.mp h
      rw [sum_eq_zero, map_zero, hs, mul_left_comm, cut_mul_X_pow (by omega)]
      intro a ha
      have := mem_range.mp ha
      rw [ite_eq_right (by omega), zero_mul]
  rw [map_sum, sum_congr rfl fun a _ => by rw [map_mul, ending_succ hpos, ← map_mul, add_mul, map_add],
    sum_add_distrib]
  congr 1
  · rw [← map_sum, mul_sum]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    ring
  · rw [← map_sum, map_sum (cut N) (fun a => ending σ (a + 1) * _), ← sum_congr rfl fun p _ => collect p,
      ← map_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    ring

theorem le_chainSum {σ : ℕ → ℕ} (hpos : ∀ x, 0 < x → 0 < σ x) (k : ℕ) {m : ℕ} (hm : 0 < m) :
    k ≤ PartitionTheory.chainSum σ m k := by
  induction k generalizing m with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [PartitionTheory.chainSum]
    have := ih (hpos m hm)
    omega

/-- The generating function of the succession rule, modulo q^(N+1). The terms left out of the sums
are divisible by q^(N+1). -/
theorem successor_identity {σ : ℕ → ℕ} (hpos : ∀ x, 0 < x → 0 < σ x) {n N : ℕ} (hn : n ≤ N) :
    coeff n ((1 - X) * nonempty σ) = coeff n (X + ∑ a ∈ range (N + 1), ending σ a *
      ∑ j ∈ Ico 2 (N + 2), X ^ (PartitionTheory.chainSum σ (a + 1) j - a)) := by
  let g : ℕ → ℕ → ℤ⟦X⟧ := fun j c => X ^ PartitionTheory.chainSum σ (σ c) j
  let L : ℕ → ℤ⟦X⟧ := fun j => ∑ a ∈ range (N + 1), ending σ (a + 1) * g j (a + 1)
  let E : ℕ → ℤ⟦X⟧ := fun j => X * ∑ a ∈ range (N + 1), ending σ a * g j (a + 1)
  have round : ∀ j, cut N (L j) = cut N (E j) + cut N (L (j + 1)) := fun j => by
    rw [ending_round hpos N (g j)]
    congr 2
    refine sum_congr rfl fun a _ => ?_
    simp only [g]
    rw [PartitionTheory.chainSum, pow_add]
  have rounds : ∀ J, cut N (L 0) = cut N (∑ j ∈ range J, E j) + cut N (L J) := fun J => by
    induction J with
    | zero => rw [sum_range_zero, map_zero, zero_add]
    | succ J ih => rw [ih, round J, sum_range_succ, map_add, add_assoc]
  have last : cut N (L (N + 1)) = 0 := by
    rw [map_sum]
    refine sum_eq_zero fun a _ => ?_
    have := le_chainSum hpos (N + 1) (hpos (a + 1) (Nat.succ_pos a))
    rw [mul_comm]
    exact cut_mul_X_pow (by omega) _
  have zero : L 0 = ∑ a ∈ range (N + 1), ending σ (a + 1) := by
    simp only [L, g, PartitionTheory.chainSum, pow_zero, mul_one]
  have all : cut N (nonempty σ) = cut N (L 0) := by
    rw [zero]
    refine cut_eq_iff.mpr fun m hm => ?_
    rw [nonempty, coeff_mk, C_eq_sum_endCount hpos (hm.trans (Nat.le_succ N)), map_sum,
      range_eq_Ico, sum_Ico_add' (fun p => coeff m (ending σ p)) 0 (N + 1) 1]
    push_cast
    refine sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [mem_Icc, mem_Ico]
      omega
    · have := (mem_Icc.mp hp).1
      rw [ending, ite_eq_right (by omega), coeff_mk]
  have first : cut N (E 0) = cut N (X + X * nonempty σ) := by
    have e0 : E 0 = X * (∑ a ∈ range N, ending σ (a + 1) + 1) := by
      simp only [E, g, PartitionTheory.chainSum, pow_zero, mul_one]
      rw [sum_range_succ' (fun a => ending σ a), ending, ite_eq_left rfl]
    have top : cut N (X * ending σ (N + 1)) = 0 := by
      rw [← map_zero (cut N), cut_eq_iff]
      intro m hm
      cases m with
      | zero => rw [coeff_zero_X_mul, map_zero]
      | succ m => rw [coeff_succ_X_mul, ending, ite_eq_right (Nat.succ_ne_zero N), coeff_mk,
          endCount_of_lt hpos (by omega), Nat.cast_zero, map_zero]
    rw [map_add, map_mul (cut N) X (nonempty σ), all, zero, sum_range_succ, ← map_mul, mul_add,
      map_add, top, add_zero, e0, ← map_add]
    congr 1
    ring
  have tail : ∑ j ∈ range N, E (j + 1) = ∑ a ∈ range (N + 1), ending σ a *
      ∑ j ∈ Ico 2 (N + 2), X ^ (PartitionTheory.chainSum σ (a + 1) j - a) := by
    simp only [E, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [show Ico 2 (N + 2) = Ico (0 + 2) (N + 2) from rfl, ← sum_Ico_add' _ 0 N 2, ← range_eq_Ico]
    refine sum_congr rfl fun j _ => ?_
    rw [PartitionTheory.chainSum,
      show a + 1 + PartitionTheory.chainSum σ (σ (a + 1)) (j + 1) - a =
        PartitionTheory.chainSum σ (σ (a + 1)) (j + 1) + 1 by omega, pow_succ]
    simp only [g]
    ring
  have main : cut N ((1 - X) * nonempty σ) = cut N (X + ∑ a ∈ range (N + 1), ending σ a *
      ∑ j ∈ Ico 2 (N + 2), X ^ (PartitionTheory.chainSum σ (a + 1) j - a)) := by
    have h := rounds (N + 1)
    rw [last, add_zero, ← all, sum_range_succ', map_add, first, tail] at h
    rw [sub_mul, one_mul, map_sub, h, ← map_add, ← map_sub]
    congr 1
    ring
  exact cut_eq_iff.mp main n hn

end Extensions.GeneratingFunction
