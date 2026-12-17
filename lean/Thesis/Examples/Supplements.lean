module

public import Thesis.Examples.Multiplicative
public import Thesis.Examples.Identities
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Supplements to the worked examples of Chapter 3

Source: `thesis/irc/irc.tex`, lines 451–794. This module sharpens four points which the
example modules leave implicit.

* **The maps.** `…Equiv_parts` states that each correspondence with a class of partitions
  forgets the order of the parts. For correspondences with a subtype of partitions and
  x ≤ σ(x) on positive inputs, `symm_val_eq_sort` states that the inverse sorts them.
* **The real quotient.** `printedRatio_nondecreasing` proves the monotonicity claimed for
  `eqn-minimum-real-quotient`. `printedRatio_class_iff` gives the exact domain of the formula
  as an equality of classes of composition.
* **The example for n = 16.** The printed list and feasible initial parts are stated for the
  printed ceiling formula.
* **Göllnitz partitions.** The gap condition in the text admits partitions outside the class
  of Göllnitz's big theorem, which also forbids the parts 1 and 3. The classes differ at
  n = 12. No single lower bound on the initial part gives the desired class for every n.

The big theorem is not proved here. The results below compare the two classes and evaluate
the congruence side at n = 12 only.
-/

namespace Thesis.Examples

open Thesis.IRC Thesis.PartitionTheory Thesis.IdentityTable Finset

/-! ## The equivalences forget order -/

theorem gapEquiv_parts {d : Nat} (hd : 0 < d) (n : Nat) (hn : 0 < n)
    (l : {l : List Nat // IsIRC (fun x => x + d) n l}) :
    (gapEquiv hd n hn l).val.parts = (l.val : Multiset Nat) := rfl

theorem conditionalEquiv_parts {d : Nat} (hd : 0 < d) (P : Nat → Prop) [DecidablePred P]
    (n : Nat) (hn : 0 < n)
    (l : {l : List Nat // IsIRC (fun x => x + d + (if P x then 1 else 0)) n l}) :
    (conditionalEquiv hd P n hn l).val.parts = (l.val : Multiset Nat) := rfl

theorem partitionsEquiv_parts (n : Nat) (hn : 0 < n) (l : {l : List Nat // IsIRC id n l}) :
    (partitionsEquiv n hn l).parts = (l.val : Multiset Nat) := rfl

theorem partitionsEquiv_symm_val (n : Nat) (hn : 0 < n) (p : Nat.Partition n) :
    ((partitionsEquiv n hn).symm p).val = p.parts.sort (· ≤ ·) := rfl

theorem distinctEquiv_parts (n : Nat) (hn : 0 < n)
    (l : {l : List Nat // IsIRC distinct n l}) :
    (distinctEquiv n hn l).val.parts = (l.val : Multiset Nat) := rfl

theorem rogersRamanujanEquiv_parts (n : Nat) (hn : 0 < n)
    (l : {l : List Nat // IsIRC rogersRamanujan n l}) :
    (rogersRamanujanEquiv n hn l).val.parts = (l.val : Multiset Nat) := rfl

theorem gollnitzGordonEquiv_parts (n : Nat) (hn : 0 < n)
    (l : {l : List Nat // IsIRC gollnitzGordon n l}) :
    (gollnitzGordonEquiv n hn l).val.parts = (l.val : Multiset Nat) := rfl

theorem schurEquiv_parts (n : Nat) (hn : 0 < n) (l : {l : List Nat // IsIRC schur n l}) :
    (schurEquiv n hn l).val.parts = (l.val : Multiset Nat) := rfl

theorem gollnitzEquiv_parts (n : Nat) (hn : 0 < n)
    (l : {l : List Nat // IsIRC gollnitz n l}) :
    (gollnitzEquiv n hn l).val.parts = (l.val : Multiset Nat) := rfl

theorem strictRatioEquiv_parts {γ : ℝ} (hγ : 1 ≤ γ) (n : Nat) (hn : 0 < n)
    (l : {l : List Nat // IsIRC (strictRatio γ) n l}) :
    (strictRatioEquiv hγ n hn l).val.parts = (l.val : Multiset Nat) := rfl

theorem multipleEquiv_parts {r : Nat} (hr : 0 < r) (n : Nat) (hn : 0 < n)
    (l : {l : List Nat // IsIRC (multiple r) n l}) :
    (multipleEquiv hr n hn l).val.parts = (l.val : Multiset Nat) := rfl

/-- Any correspondence which forgets order has sorting as its inverse. With the lemmas
above, this determines each of the equivalences onto a class of partitions. -/
theorem symm_val_eq_sort {σ : Nat → Nat} (hσ : ∀ x, 0 < x → x ≤ σ x) {n : Nat}
    {Q : Nat.Partition n → Prop} (e : {l : List Nat // IsIRC σ n l} ≃ {p // Q p})
    (he : ∀ l, (e l).val.parts = (l.val : Multiset Nat)) (p : {p // Q p}) :
    (e.symm p).val = p.val.parts.sort (· ≤ ·) := by
  have h := he (e.symm p)
  rw [e.apply_symm_apply] at h
  rw [h]
  exact (sort_coe_of_ascending
    ((isIRC_iff_ascending σ hσ n _).mp (e.symm p).property).1.2).symm

/-! ## The real quotient as a class of compositions -/

/-- The monotonicity stated after `eqn-minimum-real-quotient`. It holds for every γ ≥ 0,
including the rational numbers at which the formula defines the wrong class. -/
theorem printedRatio_nondecreasing {γ : ℝ} (hγ : 0 ≤ γ) : Nondecreasing (printedRatio γ) :=
  fun _ _ _ hab => Nat.add_le_add_right
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) hγ)) _

/-- A composition with two parts tests the restriction at a single pair. -/
theorem isIRC_pair (σ : Nat → Nat) {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    IsIRC σ (a + b) [a, b] ↔ σ a ≤ b := by
  simp [IsIRC, Adjacent, ha, hb]

theorem strictRatio_pair (γ : ℝ) (a b : Nat) : StrictRatio γ [a, b] ↔ γ * a < b := by
  constructor
  · exact fun h => h 0 (by simp)
  · intro h j hj
    obtain rfl : j = 0 := by simpa using hj
    exact h

/-- Representing γ on pairs of positive integers is the same as defining the class of
compositions given by γ a_j < a_{j+1}, for every total. -/
theorem represents_iff_class (σ : Nat → Nat) (γ : ℝ) :
    Represents σ γ ↔ ∀ n l, IsIRC σ n l ↔ IsComposition n l ∧ StrictRatio γ l := by
  refine ⟨fun h n l => represents_iff h n l, fun h a b ha hb => ?_⟩
  have hc : IsComposition (a + b) [a, b] := by simp [IsComposition, ha, hb]
  rw [← isIRC_pair σ ha hb, h, strictRatio_pair]
  exact and_iff_right hc

/-- For γ ≥ 0, `eqn-minimum-real-quotient` defines the intended compositions of every n
exactly when γ is an integer or irrational. The thesis claims this for every real γ ≥ 1. -/
theorem printedRatio_class_iff {γ : ℝ} (hγ : 0 ≤ γ) :
    (∀ n l, IsIRC (printedRatio γ) n l ↔ IsComposition n l ∧ StrictRatio γ l) ↔
      (∃ k : Nat, γ = k) ∨ Irrational γ := by
  rw [← represents_iff_class, printedRatio_represents_iff hγ]

/-! ## The printed example for n = 16 -/

/-- The enumeration evaluates σ only at positive integers. -/
theorem ircs_congr {σ τ : Nat → Nat} (h : ∀ x, 0 < x → σ x = τ x) (n m : Nat) :
    ircs σ n m = ircs τ n m := by
  rw [ircs, ircs.eq_def τ]
  by_cases hm : 0 < m ∧ m < n
  · rw [dite_eq_left hm, dite_eq_left hm, h m hm.1, ircs_congr h (n - m) (τ m),
      ircs_congr h n (m + 1)]
  · rw [dite_eq_right hm, dite_eq_right hm]
termination_by (n, n - m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-- At γ = (3 + √5)/2 the Iverson term of `eqn-minimum-real-quotient` vanishes, which leaves
the function ⌈x(3 + √5)/2⌉ used in the example. -/
theorem printedRatio_golden :
    printedRatio ((3 + √5) / 2) = fun x : Nat => ⌈(x : ℝ) * (3 + √5) / 2⌉₊ := by
  have hi : Irrational ((3 + √5) / 2) := eriksson_three ▸ eriksson_irrational (le_refl 3)
  have hc : ¬ ((⌈(3 + √5) / 2⌉ : ℤ) : ℝ) = (3 + √5) / 2 := fun he => hi.ne_int _ he.symm
  funext x
  rw [printedRatio, ite_eq_right hc, Nat.add_zero, mul_comm, mul_div_assoc]

/-- The printed and corrected functions agree on positive parts. -/
theorem printedRatio_golden_eq {x : Nat} (hx : 0 < x) :
    printedRatio ((3 + √5) / 2) x = strictRatio ((3 + √5) / 2) x := by
  rw [printedRatio_golden, strictRatio_golden]
  exact ceil_golden hx

/-- They differ at zero, so they are not equal as functions on the natural numbers. -/
theorem printedRatio_golden_zero :
    printedRatio ((3 + √5) / 2) 0 = 0 ∧ strictRatio ((3 + √5) / 2) 0 = 1 := by
  rw [printedRatio_golden, strictRatio]
  simp

/-- The printed list, generated by the printed function. -/
theorem printed_golden_sixteen :
    ircs (fun x : Nat => ⌈(x : ℝ) * (3 + √5) / 2⌉₊) 16 1 =
      [[1, 3, 12], [1, 4, 11], [1, 15], [2, 14], [3, 13], [4, 12], [16]] := by
  rw [← printedRatio_golden]
  exact (ircs_congr (fun _ => printedRatio_golden_eq) 16 1).trans golden_sixteen

/-- The printed list contains every composition of 16 in which each part is more than
(3 + √5)/2 times the one before it, and nothing else. -/
theorem printed_golden_complete (l : List Nat) :
    l ∈ [[1, 3, 12], [1, 4, 11], [1, 15], [2, 14], [3, 13], [4, 12], [16]] ↔
      IsComposition 16 l ∧ StrictRatio ((3 + √5) / 2) l := by
  rw [← golden_sixteen, ← strictRatio_iff]
  exact (ircs_generate_all _ (fun x _ => strictRatio_pos _ x) 16).2 l

/-- The condition printed for this example, at every total. -/
theorem printed_golden_feasible (n : Nat) {x : Nat} (hx : 0 < x) :
    Feasible (fun x : Nat => ⌈(x : ℝ) * (3 + √5) / 2⌉₊) n x ↔
      x + ⌈(x : ℝ) * (3 + √5) / 2⌉₊ ≤ n ∨ x = n :=
  feasible_general _ hx

/-- "1, …, 4 and 16 are the feasible initial parts", for the printed function. -/
theorem printed_golden_feasible_sixteen {x : Nat} (hx : 0 < x) :
    Feasible (fun x : Nat => ⌈(x : ℝ) * (3 + √5) / 2⌉₊) 16 x ↔ x ≤ 4 ∨ x = 16 := by
  rw [← golden_feasible_sixteen hx, feasible_general _ hx, feasible_general _ hx,
    strictRatio_golden, ceil_golden hx]

/-! ## Göllnitz partitions: the gap condition and the big theorem -/

/-- The compositions which represent the class of the big theorem. The parts 1 and 3 are
excluded by a separate condition, since the restriction function expresses only the gaps. -/
def gollnitzClassEquiv (n : Nat) (hn : 0 < n) :
    {l : List Nat // IsIRC gollnitz n l ∧ 1 ∉ l ∧ 3 ∉ l} ≃
      {p : Nat.Partition n // p ∈ gollnitzClass n} where
  toFun l := ⟨(gollnitzEquiv n hn ⟨l.val, l.property.1⟩).val, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (gollnitzEquiv n hn ⟨l.val, l.property.1⟩).property, l.property.2⟩⟩
  invFun p :=
    have hp := (Finset.mem_filter.mp p.property).2
    have hs := symm_val_eq_sort (fun _ _ => by unfold gollnitz; omega) (gollnitzEquiv n hn)
      (gollnitzEquiv_parts n hn) ⟨p.val, hp.1⟩
    ⟨((gollnitzEquiv n hn).symm ⟨p.val, hp.1⟩).val, ((gollnitzEquiv n hn).symm _).property,
      by rw [hs, Multiset.mem_sort]; exact hp.2.1, by rw [hs, Multiset.mem_sort]; exact hp.2.2⟩
  left_inv l := by
    have h := congrArg Subtype.val
      ((gollnitzEquiv n hn).symm_apply_apply ⟨l.val, l.property.1⟩)
    exact Subtype.ext h
  right_inv p := by
    have h := congrArg Subtype.val ((gollnitzEquiv n hn).apply_symm_apply
      ⟨p.val, (Finset.mem_filter.mp p.property).2.1⟩)
    exact Subtype.ext h

theorem gollnitzClassEquiv_parts (n : Nat) (hn : 0 < n)
    (l : {l : List Nat // IsIRC gollnitz n l ∧ 1 ∉ l ∧ 3 ∉ l}) :
    (gollnitzClassEquiv n hn l).val.parts = (l.val : Multiset Nat) := rfl

/-- The composition 1 + 11 satisfies the gap condition in the text and is excluded from the
class of the big theorem. -/
theorem gollnitz_gap_only_witness :
    IsIRC gollnitz 12 [1, 11] ∧
      ∀ p : Nat.Partition 12, p.parts = {1, 11} → p ∉ gollnitzClass 12 :=
  ⟨⟨by decide, rfl, by decide, by decide, trivial⟩, fun p hp h => (Finset.mem_filter.mp h).2.2.1 (by rw [hp]; decide)⟩

/-- The ordinary partition corresponding to [1,11] is a witness in the gap class. -/
theorem gollnitz_gap_only_partition :
    ∃ p : Nat.Partition 12, p.parts = {1, 11} ∧
      ConditionalGap 6 (· % 6 ∈ [0, 1, 3]) p.parts ∧ p ∉ gollnitzClass 12 := by
  let a : {l : List Nat // IsIRC gollnitz 12 l} := ⟨[1, 11], gollnitz_gap_only_witness.1⟩
  let p := gollnitzEquiv 12 (by decide) a
  have hp : p.val.parts = {1, 11} := rfl
  exact ⟨p.val, hp, p.property, gollnitz_gap_only_witness.2 p.val hp⟩

/-- Excluding the parts 1 and 3 from the three compositions of `gollnitz_twelve` removes
exactly 1 + 11. -/
theorem gollnitz_twelve_restricted :
    (ircs gollnitz 12 1).filter (fun l => 1 ∉ l ∧ 3 ∉ l) = [[2, 10], [12]] := by
  rw [gollnitz_twelve]
  decide

/-- The partitions of 12 into distinct parts ≡ 2, 4 or 5 (mod 6). -/
theorem gollnitz_twelve_congruence :
    (ircs distinct 12 1).filter (fun l => ∀ a ∈ l, a % 6 = 2 ∨ a % 6 = 4 ∨ a % 6 = 5) =
      [[2, 10], [4, 8]] := by
  have h : ircs distinct 12 1 = [[1, 2, 3, 6], [1, 2, 4, 5], [1, 2, 9], [1, 3, 8], [1, 4, 7],
      [1, 5, 6], [1, 11], [2, 3, 7], [2, 4, 6], [2, 10], [3, 4, 5], [3, 9], [4, 8], [5, 7],
      [12]] := by
    simp [ircs, distinct]
  rw [h]
  decide

/-- At n = 12 the gap condition alone gives three partitions. The class of the big theorem
and the congruence side of the table both give two. -/
theorem gollnitz_twelve_counts :
    #(gollnitzFrom 12 1) = 3 ∧ #(gollnitzClass 12) = 2 ∧ rhs .gollnitzBig 12 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gollnitzFrom_card (by decide) (by decide), C, gollnitz_twelve]
    decide
  · have h := gollnitz_lhs (n := 12) (by decide)
    have : lhs .gollnitzBig 12 = 2 := by simp [lhs, counter, restriction]
    omega
  · simp [rhs, ircs, permitted, requiresDistinct]

/-- No bound m on the initial part turns the gap condition into the class of the big theorem.
A bound m ≤ 3 admits the partition 3 of 3, and a bound m ≥ 4 loses the partition 2 of 2. -/
theorem gollnitz_no_initial_bound {m : Nat} (hm : 0 < m) :
    ∃ n, 0 < n ∧ C gollnitz n m ≠ #(gollnitzClass n) := by
  by_cases h : m ≤ 3
  · refine ⟨3, by decide, ?_⟩
    have hc := gollnitz_lhs (n := 3) (by decide)
    have h0 : lhs .gollnitzBig 3 = 0 := by simp [lhs, counter, restriction]
    have h1 : C gollnitz 3 m = 1 := by
      interval_cases m <;> simp [C, ircs, gollnitz]
    omega
  · refine ⟨2, by decide, ?_⟩
    have h0 : C gollnitz 2 m = 0 := by
      rw [C, ircs, dite_eq_right (by omega), ite_eq_right (by omega)]
      rfl
    rw [h0, gollnitz_printed_counterexample.2]
    decide

end Thesis.Examples
