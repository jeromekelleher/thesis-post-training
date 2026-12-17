module

public import Extensions.Background.Successor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

@[expose] public section

/-!
# A bijection behind the succession rule

Source: `thesis/gap/gap.tex`, lines 1238–1300, where `the-ak-pn` is read off the write count
of RuleAsc. This file gives a direct reason, for every interpart restriction σ.

The succession rule replaces the last two parts a, z of a composition by the greedy list for
the total a + z from a + 1. Stop that list after its first j chain parts and add up what is
left. As l runs over S(n, m) and j over 1, …, μ(l), where μ(l) + 1 is the number of parts the
rule writes, each member of S(n, m) other than [n] is obtained exactly once. The singleton
[n] is read as the pair (m - 1, n - m + 1), the seed of RuleGen.

To invert, find the maximal run x, σ(x), σ(σ(x)), … that ends at the second last part. Lower
its first part x by one and merge everything after it. If the run is the whole initial chain
from m, the source is [n].

| Statement | Declarations |
|---|---|
| the map and its inverse | `fill`, `unfill` |
| the bijection | `fillEquiv` |
| ∑ μ = C(n, m) - 1 and ∑ (μ + 1) = 2C(n, m) - 1 | `sum_inserted`, `sum_written` |
| the same without [n] | `sum_written_pairs` |
| the map is onto for all n, m exactly when σ(x) ≤ σ(x+1) + 1 | `surjective_iff_dipsByOne` |

The map is injective for every positive σ. A nondecreasing σ satisfies `DipsByOne`.
-/

namespace Extensions.SuccessorBijection

open Extensions.IRC

/-- The restriction never falls by more than one between consecutive positive parts. -/
def DipsByOne (σ : Nat → Nat) : Prop := ∀ x, 0 < x → σ x ≤ σ (x + 1) + 1

theorem dipsByOne_of_mono {σ : Nat → Nat} (h : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) :
    DipsByOne σ := fun x hx => Nat.le_succ_of_le (h x (x + 1) hx (Nat.le_succ x))

/-! ## Cutting the greedy list -/

/-- The first j parts of the chain m, σ(m), σ(σ(m)), … followed by the rest of n. -/
def cut (σ : Nat → Nat) : Nat → Nat → Nat → List Nat
  | n, _, 0 => [n]
  | n, m, j + 1 => m :: cut σ (n - m) (σ m) j

/-- The number of chain parts in the greedy list, which is μ in the thesis. -/
def chainParts (σ : Nat → Nat) (n m : Nat) : Nat := (LexMin.greedy σ n m).length - 1

theorem greedy_length (σ : Nat → Nat) (n m : Nat) :
    (LexMin.greedy σ n m).length = chainParts σ n m + 1 := by
  have : 0 < (LexMin.greedy σ n m).length := by
    rw [LexMin.greedy]
    split <;> simp
  rw [chainParts]
  omega

theorem chainParts_step {σ : Nat → Nat} {n m : Nat} (h : 0 < m ∧ m + σ m ≤ n) :
    chainParts σ n m = chainParts σ (n - m) (σ m) + 1 := by
  rw [chainParts, LexMin.greedy, dite_eq_left h, List.length_cons, greedy_length]
  omega

theorem chainParts_stop {σ : Nat → Nat} {n m : Nat} (h : ¬(0 < m ∧ m + σ m ≤ n)) :
    chainParts σ n m = 0 := by
  rw [chainParts, LexMin.greedy, dite_eq_right h]
  rfl

theorem lt_chainParts_iff {σ : Nat → Nat} {n m j : Nat} :
    j + 1 ≤ chainParts σ n m ↔
      (0 < m ∧ m + σ m ≤ n) ∧ j ≤ chainParts σ (n - m) (σ m) := by
  by_cases h : 0 < m ∧ m + σ m ≤ n
  · rw [chainParts_step h]
    simp [h]
  · rw [chainParts_stop h]
    simp [h]

/-- Cutting after every chain part gives the greedy list itself. -/
theorem cut_chainParts (σ : Nat → Nat) (n m : Nat) :
    cut σ n m (chainParts σ n m) = LexMin.greedy σ n m := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    by_cases h : 0 < m ∧ m + σ m ≤ n
    · rw [chainParts_step h, cut, ih (n - m) (by omega), LexMin.greedy.eq_def σ n m,
        dite_eq_left h]
    · rw [chainParts_stop h, cut, LexMin.greedy, dite_eq_right h]

theorem cut_length (σ : Nat → Nat) (n m j : Nat) : (cut σ n m j).length = j + 1 := by
  induction j generalizing n m with
  | zero => rfl
  | succ j ih => rw [cut, List.length_cons, ih]

theorem cut_sum (σ : Nat → Nat) {n m j : Nat} (h : j ≤ chainParts σ n m) :
    (cut σ n m j).sum = n := by
  induction j generalizing n m with
  | zero => simp [cut]
  | succ j ih =>
    obtain ⟨step, rest⟩ := lt_chainParts_iff.mp h
    rw [cut, List.sum_cons, ih rest]
    omega

/-! ## Compositions with at least two parts -/

/-- Admissibility of a composition whose tail is not empty. -/
theorem bounded_cons_iff (σ : Nat → Nat) {n m x y : Nat} {t : List Nat} (hm : 0 < m) :
    Bounded σ n m (x :: y :: t) ↔ m ≤ x ∧ x < n ∧ Bounded σ (n - x) (σ x) (y :: t) := by
  constructor
  · intro h
    have hx : 0 < x := h.1.2.2.1 x (by simp)
    have hy : 0 < y := h.1.2.2.1 y (by simp)
    have total := h.1.2.1
    simp only [List.sum_cons] at total
    exact ⟨h.2, by omega, (cons_iff σ hx (by omega) _).mp ⟨h.1, Nat.le_refl x⟩⟩
  · rintro ⟨hmx, hxn, h⟩
    exact ⟨((cons_iff σ (by omega) hxn _).mpr h).1, hmx⟩

theorem cut_bounded (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m j : Nat} (hm : 0 < m)
    (hmn : m ≤ n) (h : j ≤ chainParts σ n m) : Bounded σ n m (cut σ n m j) := by
  induction j generalizing n m with
  | zero => exact ⟨(bounded_singleton σ (show 0 < n by omega)).1, hmn⟩
  | succ j ih =>
    obtain ⟨step, rest⟩ := lt_chainParts_iff.mp h
    have hs := hpos m hm
    exact ⟨((cons_iff σ hm (by omega) _).mpr (ih hs (by omega) rest)).1, Nat.le_refl m⟩

/-- All parts except the last one follow the chain from m. -/
def Tight (σ : Nat → Nat) : Nat → List Nat → Prop
  | m, x :: y :: t => x = m ∧ Tight σ (σ m) (y :: t)
  | _, _ => True

instance tightDecidable (σ : Nat → Nat) : (m : Nat) → (l : List Nat) → Decidable (Tight σ m l)
  | _, [] | _, [_] => isTrue trivial
  | m, x :: y :: t =>
    letI := tightDecidable σ (σ m) (y :: t)
    inferInstanceAs (Decidable (x = m ∧ Tight σ (σ m) (y :: t)))

theorem cut_tight (σ : Nat → Nat) (n m j : Nat) : Tight σ m (cut σ n m j) := by
  induction j generalizing n m with
  | zero => trivial
  | succ j ih =>
    have tail := ih (n - m) (σ m)
    cases j with
    | zero => exact ⟨rfl, trivial⟩
    | succ j => exact ⟨rfl, tail⟩

/-- An admissible composition which follows the chain is a cut of the greedy list. -/
theorem tight_eq_cut (σ : Nat → Nat) {n m : Nat} (hm : 0 < m) {x : Nat} {t : List Nat}
    (hb : Bounded σ n m (x :: t)) (ht : Tight σ m (x :: t)) :
    t.length ≤ chainParts σ n m ∧ cut σ n m t.length = x :: t := by
  induction t generalizing n m x with
  | nil =>
    have : x = n := by simpa using hb.1.2.1
    exact ⟨Nat.zero_le _, by simp [cut, this]⟩
  | cons y t ih =>
    obtain ⟨rfl, tail⟩ := ht
    obtain ⟨-, hxn, hb'⟩ := (bounded_cons_iff σ hm).mp hb
    have low : σ x ≤ n - x := bounded_le σ hb'
    by_cases hs : 0 < σ x
    · obtain ⟨len, eq⟩ := ih hs hb' tail
      exact ⟨lt_chainParts_iff.mpr ⟨⟨hm, by omega⟩, len⟩, by rw [List.length_cons, cut, eq]⟩
    · have zero : σ x = 0 := by omega
      cases t with
      | nil =>
        have : y = n - x := by simpa using hb'.1.2.1
        exact ⟨lt_chainParts_iff.mpr ⟨⟨hm, by omega⟩, Nat.zero_le _⟩, by simp [cut, this]⟩
      | cons w t =>
        have : 0 < y := hb'.1.2.2.1 y (by simp)
        have : y = σ x := tail.1
        omega

/-! ## The two maps -/

/-- The number μ of chain parts that the succession rule inserts. A singleton [n] is read as
the seed, so it inserts the chain from m. -/
def inserted (σ : Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | m, [z] => chainParts σ z m
  | _, [a, z] => chainParts σ (a + z) (a + 1)
  | _, x :: y :: w :: t => inserted σ (σ x) (y :: w :: t)

/-- Apply the succession rule, but stop after j chain parts and add up the rest. -/
def fill (σ : Nat → Nat) : Nat → List Nat → Nat → List Nat
  | _, [], _ => []
  | m, [z], j => cut σ z m j
  | _, [a, z], j => cut σ (a + z) (a + 1) j
  | _, x :: y :: w :: t, j => x :: fill σ (σ x) (y :: w :: t) j

/-- Find the last chain that ends at the second last part, and undo it. -/
def unfill (σ : Nat → Nat) : Nat → List Nat → List Nat × Nat
  | m, x :: y :: t =>
    if Tight σ (σ x) (y :: t) then
      if x = m then ([(x :: y :: t).sum], t.length + 1)
      else ([x - 1, (y :: t).sum + 1], t.length + 1)
    else (x :: (unfill σ (σ x) (y :: t)).1, (unfill σ (σ x) (y :: t)).2)
  | _, l => (l, 0)

/-- On a composition with parts a and z at the end, the count is that of the greedy suffix. -/
theorem inserted_append_pair (σ : Nat → Nat) (m : Nat) (front : List Nat) (a z : Nat) :
    inserted σ m (front ++ [a, z]) = chainParts σ (a + z) (a + 1) := by
  induction front generalizing m with
  | nil => rfl
  | cons x front ih =>
    cases front with
    | nil => rfl
    | cons y front =>
      cases front <;> exact ih (σ x)

theorem fill_append_pair (σ : Nat → Nat) (m : Nat) (front : List Nat) (a z j : Nat) :
    fill σ m (front ++ [a, z]) j = front ++ cut σ (a + z) (a + 1) j := by
  induction front generalizing m with
  | nil => rfl
  | cons x front ih =>
    cases front with
    | nil => rfl
    | cons y front =>
      cases front <;> exact congrArg (x :: ·) (ih (σ x))

/-- With every chain part included, the map is the succession rule of the thesis. -/
theorem fill_isSuccessor (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m a z : Nat} (front : List Nat)
    (hp : Bounded σ n m (front ++ [a, z])) :
    LexSucc.IsSuccessor σ n m (front ++ [a, z])
      (fill σ m (front ++ [a, z]) (inserted σ m (front ++ [a, z]))) := by
  rw [inserted_append_pair, fill_append_pair, cut_chainParts]
  exact LexSucc.greedy_successor σ hpos hmono front hp

private theorem fill_cons {σ : Nat → Nat} {m x j : Nat} {l : List Nat} (h : 2 ≤ l.length) :
    fill σ m (x :: l) j = x :: fill σ (σ x) l j := by
  match l, h with
  | _ :: _ :: _, _ => rfl

private theorem inserted_cons {σ : Nat → Nat} {m x : Nat} {l : List Nat} (h : 2 ≤ l.length) :
    inserted σ m (x :: l) = inserted σ (σ x) l := by
  match l, h with
  | _ :: _ :: _, _ => rfl

/-- The image is admissible and has at least two parts. -/
theorem fill_bounded (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m j : Nat} (hm : 0 < m)
    {l : List Nat} (hl : Bounded σ n m l) (hj : 0 < j) (hji : j ≤ inserted σ m l) :
    Bounded σ n m (fill σ m l j) ∧ 2 ≤ (fill σ m l j).length := by
  match l with
  | [] => exact (hl.1.1 rfl).elim
  | [z] =>
    obtain rfl : z = n := by simpa using hl.1.2.1
    exact ⟨cut_bounded σ hpos hm hl.2 hji, by rw [fill, cut_length]; omega⟩
  | [a, z] =>
    have total : a + z = n := by simpa using hl.1.2.1
    have hz : 0 < z := hl.1.2.2.1 z (by simp)
    have low : m ≤ a := hl.2
    have h := cut_bounded σ hpos (Nat.succ_pos a) (show a + 1 ≤ a + z by omega) hji
    exact ⟨⟨total ▸ h.1, Nat.le_trans (by omega) h.2⟩, by rw [fill, cut_length]; omega⟩
  | x :: y :: w :: t =>
    obtain ⟨hmx, hxn, tail⟩ := (bounded_cons_iff σ hm).mp hl
    obtain ⟨h, len⟩ := fill_bounded σ hpos (hpos x (by omega)) tail hj hji
    rw [fill]
    refine ⟨?_, by rw [List.length_cons]; omega⟩
    match fill σ (σ x) (y :: w :: t) j, len, h with
    | _ :: _, _, h => exact (bounded_cons_iff σ hm).mpr ⟨hmx, hxn, h⟩

/-- The image of a composition with at least two parts leaves the chain from m. -/
private theorem fill_not_tight (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m j : Nat}
    (hm : 0 < m) {l : List Nat} (hl : Bounded σ n m l) (two : 2 ≤ l.length) (hj : 0 < j)
    (hji : j ≤ inserted σ m l) : ¬ Tight σ m (fill σ m l j) := by
  match l, two with
  | [a, z], _ =>
    have low : m ≤ a := hl.2
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [fill, cut]
    match hc : cut σ (a + z - (a + 1)) (σ (a + 1)) j with
    | [] => simpa [hc] using cut_length σ (a + z - (a + 1)) (σ (a + 1)) j
    | _ :: _ =>
      intro h
      have : a + 1 = m := h.1
      omega
  | x :: y :: w :: t, _ =>
    obtain ⟨hmx, -, tail⟩ := (bounded_cons_iff σ hm).mp hl
    have hx := hpos x (by omega)
    have ih := fill_not_tight σ hpos hx tail (by simp) hj hji
    have len := (fill_bounded σ hpos hx tail hj hji).2
    rw [fill]
    match hf : fill σ (σ x) (y :: w :: t) j, len with
    | _ :: _, _ =>
      rintro ⟨rfl, h⟩
      exact ih (hf ▸ h)

private theorem unfill_cut (σ : Nat → Nat) {n x m j : Nat} (hj : 0 < j)
    (hji : j ≤ chainParts σ n x) :
    unfill σ m (cut σ n x j) = if x = m then ([n], j) else ([x - 1, n - x + 1], j) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have total := cut_sum σ hji
  have rest := cut_sum σ (lt_chainParts_iff.mp hji).2
  have tight := cut_tight σ (n - x) (σ x) j
  have len := cut_length σ (n - x) (σ x) j
  rw [cut] at total ⊢
  match hc : cut σ (n - x) (σ x) j with
  | [] => simp [hc] at len
  | y :: t =>
    rw [hc] at total rest tight len
    have hl : t.length + 1 = j + 1 := by simpa using len
    rw [unfill, ite_eq_left tight, total, rest, hl]

/-- The inverse recovers the composition and the number of chain parts. This needs only
positivity of σ. -/
theorem unfill_fill (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m j : Nat} (hm : 0 < m)
    {l : List Nat} (hl : Bounded σ n m l) (hj : 0 < j) (hji : j ≤ inserted σ m l) :
    unfill σ m (fill σ m l j) = (l, j) := by
  match l with
  | [] => exact (hl.1.1 rfl).elim
  | [z] => rw [fill, unfill_cut σ hj hji, ite_eq_left rfl]
  | [a, z] =>
    have low : m ≤ a := hl.2
    have hz : 0 < z := hl.1.2.2.1 z (by simp)
    rw [fill, unfill_cut σ hj hji, ite_eq_right (by omega), Nat.add_sub_cancel,
      show a + z - (a + 1) + 1 = z by omega]
  | x :: y :: w :: t =>
    obtain ⟨hmx, -, tail⟩ := (bounded_cons_iff σ hm).mp hl
    have hx := hpos x (by omega)
    have ih := unfill_fill σ hpos hx tail hj hji
    have loose := fill_not_tight σ hpos hx tail (by simp) hj hji
    have len := (fill_bounded σ hpos hx tail hj hji).2
    rw [fill]
    match hf : fill σ (σ x) (y :: w :: t) j, len with
    | _ :: _, _ =>
      rw [hf] at ih loose
      rw [unfill, ite_eq_right loose, ih]

/-- Undoing an admissible composition gives an admissible pair, and the map returns the
original. The bound on the fall of σ is used once, for the lowered first part of the chain. -/
theorem fill_unfill (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (hdip : DipsByOne σ)
    {n m : Nat} (hm : 0 < m) {b : List Nat} (hb : Bounded σ n m b) (two : 2 ≤ b.length) :
    Bounded σ n m (unfill σ m b).1 ∧ 0 < (unfill σ m b).2 ∧
      (unfill σ m b).2 ≤ inserted σ m (unfill σ m b).1 ∧
      fill σ m (unfill σ m b).1 (unfill σ m b).2 = b := by
  match b, two with
  | x :: y :: t, _ =>
    obtain ⟨hmx, hxn, tail⟩ := (bounded_cons_iff σ hm).mp hb
    have hx : 0 < x := by omega
    have total : (x :: y :: t).sum = n := hb.1.2.1
    have rest : (y :: t).sum = n - x := tail.1.2.1
    by_cases ht : Tight σ (σ x) (y :: t)
    · have hbx : Bounded σ n x (x :: y :: t) := ⟨hb.1, Nat.le_refl x⟩
      obtain ⟨len, eq⟩ := tight_eq_cut σ hx hbx ⟨rfl, ht⟩
      rw [List.length_cons] at len eq
      by_cases hxm : x = m
      · subst hxm
        rw [unfill, ite_eq_left ht, ite_eq_left rfl, total]
        exact ⟨⟨(bounded_singleton σ (show 0 < n by omega)).1, show x ≤ n by omega⟩,
          Nat.succ_pos _, len, eq⟩
      · rw [unfill, ite_eq_left ht, ite_eq_right hxm, rest]
        have low : σ x ≤ n - x := bounded_le σ tail
        have dip := hdip (x - 1) (by omega)
        rw [Nat.sub_add_cancel hx] at dip
        have sum : x - 1 + (n - x + 1) = n := by omega
        refine ⟨(bounded_cons_iff σ hm).mpr ⟨by omega, by omega, ?_⟩, Nat.succ_pos _, ?_, ?_⟩
        · have e : n - (x - 1) = n - x + 1 := by omega
          rw [e]
          exact ⟨(bounded_singleton σ (Nat.succ_pos _)).1,
            show σ (x - 1) ≤ n - x + 1 by omega⟩
        · rw [inserted, sum, Nat.sub_add_cancel hx]
          exact len
        · rw [fill, sum, Nat.sub_add_cancel hx]
          exact eq
    · have more : 2 ≤ (y :: t).length := by
        cases t with
        | nil => exact (ht trivial).elim
        | cons => simp
      obtain ⟨hl, hj, hji, eq⟩ := fill_unfill σ hpos hdip (hpos x hx) tail more
      have two : 2 ≤ (unfill σ (σ x) (y :: t)).1.length := by
        match hu : (unfill σ (σ x) (y :: t)).1 with
        | [] => exact (hl.1.1 hu).elim
        | [z] =>
          rw [hu, fill] at eq
          exact (ht (eq ▸ cut_tight σ z (σ x) _)).elim
        | _ :: _ :: _ => simp
      rw [unfill, ite_eq_right ht]
      refine ⟨?_, hj, by rwa [inserted_cons two], by rw [fill_cons two, eq]⟩
      match hu : (unfill σ (σ x) (y :: t)).1, two with
      | _ :: _, _ => exact (bounded_cons_iff σ hm).mpr ⟨hmx, hxn, hu ▸ hl⟩

/-! ## The bijection -/

theorem two_le_length_iff {σ : Nat → Nat} {n m : Nat} {b : List Nat} (hb : Bounded σ n m b) :
    2 ≤ b.length ↔ b ≠ [n] := by
  match b with
  | [] => exact (hb.1.1 rfl).elim
  | [z] =>
    have : z = n := by simpa using hb.1.2.1
    simp [this]
  | _ :: _ :: _ => simp

/-- A composition together with a number of chain parts to keep. -/
abbrev Source (σ : Nat → Nat) (n m : Nat) : Type :=
  {p : List Nat × Nat // Bounded σ n m p.1 ∧ 0 < p.2 ∧ p.2 ≤ inserted σ m p.1}

/-- The compositions other than [n]. -/
abbrev Target (σ : Nat → Nat) (n m : Nat) : Type := {b : List Nat // Bounded σ n m b ∧ b ≠ [n]}

/-- The map between the two sets, for a positive restriction. -/
def fillMap (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (n : Nat) {m : Nat} (hm : 0 < m)
    (p : Source σ n m) : Target σ n m :=
  have h := fill_bounded σ hpos hm p.2.1 p.2.2.1 p.2.2.2
  ⟨fill σ m p.1.1 p.1.2, h.1, (two_le_length_iff h.1).mp h.2⟩

theorem fillMap_injective (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (n : Nat) {m : Nat}
    (hm : 0 < m) : Function.Injective (fillMap σ hpos n hm) := by
  intro p q h
  have e : fill σ m p.1.1 p.1.2 = fill σ m q.1.1 q.1.2 := congrArg Subtype.val h
  have hp := unfill_fill σ hpos hm p.2.1 p.2.2.1 p.2.2.2
  rw [e] at hp
  exact Subtype.ext (hp.symm.trans (unfill_fill σ hpos hm q.2.1 q.2.2.1 q.2.2.2))

/-- Every composition other than [n] comes from one pair (l, j). -/
def fillEquiv (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (hdip : DipsByOne σ) (n : Nat)
    {m : Nat} (hm : 0 < m) : Source σ n m ≃ Target σ n m where
  toFun := fillMap σ hpos n hm
  invFun b :=
    have h := fill_unfill σ hpos hdip hm b.2.1 ((two_le_length_iff b.2.1).mpr b.2.2)
    ⟨unfill σ m b.1, h.1, h.2.1, h.2.2.1⟩
  left_inv p := Subtype.ext (unfill_fill σ hpos hm p.2.1 p.2.2.1 p.2.2.2)
  right_inv b := Subtype.ext
    (fill_unfill σ hpos hdip hm b.2.1 ((two_le_length_iff b.2.1).mpr b.2.2)).2.2.2

/-- The condition on σ is exact. If σ(x) > σ(x+1) + 1 then [x+1, σ(x+1)] is missed. -/
theorem surjective_iff_dipsByOne (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) :
    (∀ (n m : Nat) (hm : 0 < m), Function.Surjective (fillMap σ hpos n hm)) ↔ DipsByOne σ := by
  refine ⟨fun h x hx => ?_, fun h n m hm => (fillEquiv σ hpos h n hm).surjective⟩
  have hs := hpos (x + 1) (Nat.succ_pos x)
  have valid : Bounded σ (x + 1 + σ (x + 1)) x [x + 1, σ (x + 1)] := by
    simp [Bounded, IsIRC, Adjacent, hs]
  obtain ⟨p, hp⟩ := h _ x hx ⟨_, valid, (two_le_length_iff valid).mp (by simp)⟩
  have e : fill σ x p.1.1 p.1.2 = [x + 1, σ (x + 1)] := congrArg Subtype.val hp
  have back := unfill_fill σ hpos hx p.2.1 p.2.2.1 p.2.2.2
  have undo : unfill σ x [x + 1, σ (x + 1)] = ([x, σ (x + 1) + 1], 1) := by
    simp [unfill, Tight]
  rw [e, undo] at back
  have first : [x, σ (x + 1) + 1] = p.1.1 := congrArg Prod.fst back
  have hl := p.2.1
  rw [← first] at hl
  exact hl.1.2.2.2.1

/-! ## Counting -/

/-- ∑ μ(l) = C(n, m) - 1, by counting both sides of the bijection. -/
theorem sum_inserted (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (hdip : DipsByOne σ)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ∑ l ∈ (ircs σ n m).toFinset, inserted σ m l + 1 = C σ n m := by
  have mem : ∀ l, l ∈ (ircs σ n m).toFinset ↔ Bounded σ n m l := fun l => by
    rw [List.mem_toFinset, mem_ircs_iff σ hpos n m hm]
  have single : [n] ∈ (ircs σ n m).toFinset :=
    (mem _).mpr ⟨(bounded_singleton σ (show 0 < n by omega)).1, hmn⟩
  have pairs : ((ircs σ n m).toFinset.sigma fun l => Finset.Icc 1 (inserted σ m l)).card =
      ((ircs σ n m).toFinset.erase [n]).card := by
    refine Finset.card_nbij' (fun p => fill σ m p.1 p.2)
      (fun b => ⟨(unfill σ m b).1, (unfill σ m b).2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨l, j⟩ h
      simp only [Finset.mem_coe, Finset.mem_sigma, mem, Finset.mem_Icc] at h
      have h' := fill_bounded σ hpos hm h.1 h.2.1 h.2.2
      exact Finset.mem_erase.mpr ⟨(two_le_length_iff h'.1).mp h'.2, (mem _).mpr h'.1⟩
    · intro b h
      obtain ⟨ne, hb⟩ := Finset.mem_erase.mp h
      rw [mem] at hb
      have h' := fill_unfill σ hpos hdip hm hb ((two_le_length_iff hb).mpr ne)
      simp only [Finset.mem_coe, Finset.mem_sigma, mem, Finset.mem_Icc]
      exact ⟨h'.1, h'.2.1, h'.2.2.1⟩
    · rintro ⟨l, j⟩ h
      simp only [Finset.mem_coe, Finset.mem_sigma, mem, Finset.mem_Icc] at h
      simp only [unfill_fill σ hpos hm h.1 h.2.1 h.2.2]
    · intro b h
      obtain ⟨ne, hb⟩ := Finset.mem_erase.mp h
      rw [mem] at hb
      exact (fill_unfill σ hpos hdip hm hb ((two_le_length_iff hb).mpr ne)).2.2.2
  rw [Finset.card_sigma] at pairs
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at pairs
  rw [pairs, Finset.card_erase_add_one single, C]

/-- The parts written by the rule, including the last one, sum to 2C(n, m) - 1. -/
theorem sum_written (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (hdip : DipsByOne σ)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ∑ l ∈ (ircs σ n m).toFinset, (inserted σ m l + 1) + 1 = 2 * C σ n m := by
  have h := sum_inserted σ hpos hdip hm hmn
  have card : (ircs σ n m).toFinset.card = C σ n m := rfl
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, card]
  omega

/-- The general form of `the-ak-pn`. The summand is the length of the greedy suffix that the
succession rule writes after a composition other than [n]. -/
theorem sum_written_pairs (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (hdip : DipsByOne σ)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    2 * C σ n m = 1 + (LexMin.greedy σ n m).length +
      ∑ l ∈ (ircs σ n m).toFinset \ {[n]}, (inserted σ m l + 1) := by
  have single : [n] ∈ (ircs σ n m).toFinset := by
    rw [List.mem_toFinset, mem_ircs_iff σ hpos n m hm]
    exact ⟨(bounded_singleton σ (show 0 < n by omega)).1, hmn⟩
  rw [← sum_written σ hpos hdip hm hmn, ← Finset.add_sum_erase _ _ single,
    Finset.sdiff_singleton_eq_erase, greedy_length, inserted]
  omega

end Extensions.SuccessorBijection
