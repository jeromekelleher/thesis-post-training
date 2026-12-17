module

public import Thesis.Examples.Basic
public import Thesis.IRC.IdentityTable
public import Mathlib.Combinatorics.Enumerative.Composition

@[expose] public section

/-!
# The additive worked examples of Chapter 3

Source: `thesis/irc/irc.tex`, lines 451–728. For each restriction function the results are

* `…_iff`: membership, as the printed system of inequalities;
* `…Equiv`: the correspondence with the partition class on multisets of parts, or with
  ordered compositions for the unrestricted composition example;
* `…_feasible`: the feasible initial parts, including the case `x = n`;
* `…_nondecreasing`: the monotonicity required by the generators of Chapter 4;
* `…_five`, `…_eight`, …: explicit enumerations, including the lists printed in the thesis.

| Source | Restriction |
|---|---|
| `example/unrestricted-compositions` | `unrestricted` |
| `example/unrestricted-partitions` | `id` |
| `example/distinct-parts` | `distinct` |
| `example/rogers-ramanujan` | `rogersRamanujan` |
| `example/gollnitz-gordon` | `gollnitzGordon` |
| `example/schur` | `schur` |
| `example/gollnitz` | `gollnitz` |

The multiplicative example is in `Thesis.Examples.Multiplicative`.
-/

namespace Thesis.Examples

open Thesis.IRC Thesis.PartitionTheory

/-! ## Tools shared by the examples -/

/-- The property the Chapter 4 generators need, on positive parts. -/
def Nondecreasing (σ : Nat → Nat) : Prop := ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b

/-- Definition 3.2 with the inequalities indexed from zero. -/
theorem isIRC_iff_getElem (σ : Nat → Nat) (n : Nat) (l : List Nat) :
    IsIRC σ n l ↔ IsComposition n l ∧
      ∀ (j : Nat) (h : j + 1 < l.length), σ l[j] ≤ l[j + 1] := by
  rw [isIRC_iff_composition, adjacent_iff_getElem]

/-- The parts are different and the difference between any two is at least d. -/
def GapAtLeast (d : Nat) (s : Multiset Nat) : Prop :=
  s.Nodup ∧ ∀ a ∈ s, ∀ b ∈ s, a < b → a + d ≤ b

instance (d : Nat) (s : Multiset Nat) : Decidable (GapAtLeast d s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The difference between parts is at least d, and it is not exactly d above a part
satisfying P. -/
def ConditionalGap (d : Nat) (P : Nat → Prop) (s : Multiset Nat) : Prop :=
  GapAtLeast d s ∧ ∀ a ∈ s, P a → a + d ∉ s

instance (d : Nat) (P : Nat → Prop) [DecidablePred P] (s : Multiset Nat) :
    Decidable (ConditionalGap d P s) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem separated_gap {d : Nat} (hd : 0 < d) {s : Multiset Nat} (hs : ∀ x ∈ s, 0 < x) :
    Separated (fun x => x + d) s ↔ GapAtLeast d s :=
  separated_iff_of_lt _ (fun _ _ => by omega) hs

theorem separated_conditional {d : Nat} (hd : 0 < d) (P : Nat → Prop) [DecidablePred P]
    {s : Multiset Nat} (hs : ∀ x ∈ s, 0 < x) :
    Separated (fun x => x + d + (if P x then 1 else 0)) s ↔ ConditionalGap d P s := by
  rw [separated_iff_of_lt _ (fun _ _ => by omega) hs, ConditionalGap, GapAtLeast, and_assoc]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    refine ⟨fun a ha b hb hab => ?_, fun a ha hP hb => ?_⟩
    · exact le_trans (by omega) (h a ha b hb hab)
    · have := h a ha _ hb (by omega)
      rw [ite_eq_left hP] at this
      omega
  · rintro ⟨h, hP⟩ a ha b hb hab
    have := h a ha b hb hab
    split
    · rename_i ha'
      have hne : b ≠ a + d := fun he => hP a ha ha' (he ▸ hb)
      omega
    · omega

/-- The correspondence for an unconditional gap. -/
def gapEquiv {d : Nat} (hd : 0 < d) (n : Nat) (hn : 0 < n) :
    {l : List Nat // IsIRC (fun x => x + d) n l} ≃
      {p : Nat.Partition n // GapAtLeast d p.parts} :=
  (classEquiv _ (fun _ _ => by omega) n hn).trans
    (Equiv.subtypeEquivRight fun p => separated_gap hd fun _ h => p.parts_pos h)

/-- The correspondence for a conditional gap. -/
def conditionalEquiv {d : Nat} (hd : 0 < d) (P : Nat → Prop) [DecidablePred P] (n : Nat)
    (hn : 0 < n) :
    {l : List Nat // IsIRC (fun x => x + d + (if P x then 1 else 0)) n l} ≃
      {p : Nat.Partition n // ConditionalGap d P p.parts} :=
  (classEquiv _ (fun _ _ => by omega) n hn).trans
    (Equiv.subtypeEquivRight fun p => separated_conditional hd P fun _ h => p.parts_pos h)

theorem conditional_nondecreasing' (d : Nat) (P : Nat → Prop) [DecidablePred P] :
    Nondecreasing fun x => x + d + (if P x then 1 else 0) := fun _ _ ha hab =>
  conditional_nondecreasing (fun x => x + d) P (fun _ _ _ h => by omega) ha hab

/-! ## Unrestricted compositions, lines 451–469 -/

/-- σ(x) = 1 -/
def unrestricted (_ : Nat) : Nat := 1

/-- Every composition of n is admissible, and nothing else is. -/
theorem unrestricted_iff (n : Nat) (l : List Nat) :
    IsIRC unrestricted n l ↔ IsComposition n l := by
  rw [isIRC_iff_getElem]
  exact ⟨And.left, fun h => ⟨h, fun j hj => h.2.2 _ (List.getElem_mem hj)⟩⟩

/-- For positive n the admissible lists are exactly Mathlib's compositions of n. -/
def unrestrictedEquiv (n : Nat) (hn : 0 < n) :
    {l : List Nat // IsIRC unrestricted n l} ≃ Composition n where
  toFun l := ⟨l.val, fun h => l.property.2.2.1 _ h, l.property.2.1⟩
  invFun c := ⟨c.blocks, (unrestricted_iff n _).mpr
    ⟨fun h => by have := c.blocks_eq_nil.mp h; omega, c.blocks_sum, fun _ h => c.blocks_pos h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem unrestrictedEquiv_blocks (n : Nat) (hn : 0 < n)
    (l : {l : List Nat // IsIRC unrestricted n l}) :
    (unrestrictedEquiv n hn l).blocks = l.val := rfl

/-- The hypothesis `0 < n` is needed. Mathlib has the empty composition of zero, and
Definition 3.1 admits only positive totals. -/
theorem unrestricted_zero :
    (∀ l, ¬ IsIRC unrestricted 0 l) ∧ Fintype.card (Composition 0) = 1 :=
  ⟨fun l h => absurd (pos_of_composition ((unrestricted_iff 0 l).mp h)) (by decide),
    by simp [composition_card]⟩

/-- There are 2^(n-1) compositions of positive n. -/
theorem unrestricted_count {n : Nat} (hn : 0 < n) : C unrestricted n 1 = 2 ^ (n - 1) := by
  have h : ((ircs unrestricted n 1).toFinset : Set (List Nat)) =
      {l | IsIRC unrestricted n l} := by
    ext l
    rw [Finset.mem_coe, List.mem_toFinset]
    exact (ircs_generate_all unrestricted (fun _ _ => Nat.one_pos) n).2 l
  rw [C, ← Set.ncard_coe_finset, h, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (unrestrictedEquiv n hn)).trans
    (by rw [Nat.card_eq_fintype_card, composition_card])

/-- All values 1 ≤ x ≤ n are feasible initial parts. -/
theorem unrestricted_feasible {n x : Nat} (hx : 0 < x) :
    Feasible unrestricted n x ↔ x ≤ n := by
  rw [feasible_general _ hx, unrestricted]
  omega

theorem unrestricted_nondecreasing : Nondecreasing unrestricted := fun _ _ _ _ => Nat.le_refl 1

/-- The compositions of 3. The thesis prints no list for this example. -/
theorem unrestricted_three : ircs unrestricted 3 1 = [[1, 1, 1], [1, 2], [2, 1], [3]] := by
  simp [ircs, unrestricted]

/-! ## Unrestricted partitions, lines 471–508 -/

/-- σ(x) = x gives a_1 ≤ a_2, …, a_{k-1} ≤ a_k. -/
theorem partitions_iff (n : Nat) (l : List Nat) :
    IsIRC id n l ↔ IsComposition n l ∧
      ∀ (j : Nat) (h : j + 1 < l.length), l[j] ≤ l[j + 1] :=
  isIRC_iff_getElem id n l

/-- Ascending compositions represent every partition, with no further condition. -/
def partitionsEquiv (n : Nat) (hn : 0 < n) : {l : List Nat // IsIRC id n l} ≃ Nat.Partition n :=
  (Equiv.subtypeEquivRight fun l => (isAscending_iff_isIRC n l).symm).trans (ascendingEquiv n hn)

theorem partitions_feasible {n x : Nat} (hx : 0 < x) :
    Feasible id n x ↔ 2 * x ≤ n ∨ x = n := by
  rw [feasible_general _ hx, id]
  omega

theorem partitions_nondecreasing : Nondecreasing id := fun _ _ _ h => h

/-- The partitions of 5. -/
theorem partitions_five : ircs id 5 1 =
    [[1, 1, 1, 1, 1], [1, 1, 1, 2], [1, 1, 3], [1, 2, 2], [1, 4], [2, 3], [5]] :=
  ascending_five

/-- "1, 2 and 5 are the only initial parts", so 3 and 4 are infeasible. -/
theorem partitions_feasible_five {x : Nat} (hx : 0 < x) :
    Feasible id 5 x ↔ x = 1 ∨ x = 2 ∨ x = 5 := by
  rw [partitions_feasible hx]
  omega

/-! ## Partitions into distinct parts, lines 510–550 -/

/-- σ(x) = x + 1 -/
def distinct (x : Nat) : Nat := x + 1

theorem distinct_iff (n : Nat) (l : List Nat) :
    IsIRC distinct n l ↔ IsComposition n l ∧
      ∀ (j : Nat) (h : j + 1 < l.length), l[j] < l[j + 1] :=
  isIRC_iff_getElem distinct n l

theorem gapAtLeast_one (s : Multiset Nat) : GapAtLeast 1 s ↔ s.Nodup :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ hab => hab⟩⟩

/-- Strictly increasing compositions represent the partitions with all parts different. -/
def distinctEquiv (n : Nat) (hn : 0 < n) :
    {l : List Nat // IsIRC distinct n l} ≃ {p : Nat.Partition n // p.parts.Nodup} :=
  (gapEquiv (by decide : 0 < 1) n hn).trans (Equiv.subtypeEquivRight fun _ => gapAtLeast_one _)

theorem distinct_feasible {n x : Nat} (hx : 0 < x) :
    Feasible distinct n x ↔ 2 * x + 1 ≤ n ∨ x = n :=
  feasible_gap (fun _ => 1) hx

theorem distinct_nondecreasing : Nondecreasing distinct := fun _ _ _ h => Nat.succ_le_succ h

/-- The distinct partitions of 8. -/
theorem distinct_eight : ircs distinct 8 1 =
    [[1, 2, 5], [1, 3, 4], [1, 7], [2, 6], [3, 5], [8]] := by
  simp [ircs, distinct]

theorem distinct_four_infeasible : ¬ Feasible distinct 8 4 := by
  rw [distinct_feasible (by decide)]
  decide

/-! ## Rogers–Ramanujan partitions, lines 552–616 -/

/-- σ(x) = x + 2 -/
def rogersRamanujan (x : Nat) : Nat := x + 2

theorem rogersRamanujan_iff (n : Nat) (l : List Nat) :
    IsIRC rogersRamanujan n l ↔ IsComposition n l ∧
      ∀ (j : Nat) (h : j + 1 < l.length), l[j] + 2 ≤ l[j + 1] :=
  isIRC_iff_getElem rogersRamanujan n l

/-- The difference between any two parts is at least 2. -/
def rogersRamanujanEquiv (n : Nat) (hn : 0 < n) :
    {l : List Nat // IsIRC rogersRamanujan n l} ≃
      {p : Nat.Partition n // GapAtLeast 2 p.parts} :=
  gapEquiv (by decide) n hn

theorem rogersRamanujan_feasible {n x : Nat} (hx : 0 < x) :
    Feasible rogersRamanujan n x ↔ 2 * x + 2 ≤ n ∨ x = n :=
  feasible_gap (fun _ => 2) hx

theorem rogersRamanujan_nondecreasing : Nondecreasing rogersRamanujan :=
  fun _ _ _ h => Nat.add_le_add_right h 2

/-- The Rogers–Ramanujan partitions of 12. -/
theorem rogersRamanujan_twelve : ircs rogersRamanujan 12 1 =
    [[1, 3, 8], [1, 4, 7], [1, 11], [2, 4, 6], [2, 10], [3, 9], [4, 8], [5, 7], [12]] := by
  simp [ircs, rogersRamanujan]

/-- "6, …, 11 are all infeasible initial parts." The other values up to 12 are feasible. -/
theorem rogersRamanujan_feasible_twelve {x : Nat} (hx : 0 < x) (hn : x ≤ 12) :
    ¬ Feasible rogersRamanujan 12 x ↔ 6 ≤ x ∧ x ≤ 11 := by
  rw [rogersRamanujan_feasible hx]
  omega

/-! ## Göllnitz–Gordon partitions, lines 618–660 -/

/-- σ(x) = x + 2 + [x even] -/
def gollnitzGordon (x : Nat) : Nat := x + 2 + (if x % 2 = 0 then 1 else 0)

theorem gollnitzGordon_iff (n : Nat) (l : List Nat) :
    IsIRC gollnitzGordon n l ↔ IsComposition n l ∧
      ∀ (j : Nat) (h : j + 1 < l.length),
        l[j] + 2 + (if l[j] % 2 = 0 then 1 else 0) ≤ l[j + 1] :=
  isIRC_iff_getElem gollnitzGordon n l

/-- The difference between parts is at least 2 and no part 2j occurs with 2j + 2. -/
def gollnitzGordonEquiv (n : Nat) (hn : 0 < n) :
    {l : List Nat // IsIRC gollnitzGordon n l} ≃
      {p : Nat.Partition n // ConditionalGap 2 (· % 2 = 0) p.parts} :=
  conditionalEquiv (by decide) _ n hn

/-- The printed condition omits the disjunct `x = n` of Theorem 3.1. -/
theorem gollnitzGordon_feasible {n x : Nat} (hx : 0 < x) :
    Feasible gollnitzGordon n x ↔
      2 * x + 2 + (if x % 2 = 0 then 1 else 0) ≤ n ∨ x = n := by
  rw [feasible_general _ hx, gollnitzGordon]
  omega

/-- Without that disjunct the condition rejects 13, the first part of the last printed
composition. -/
theorem gollnitzGordon_printed_feasibility :
    Feasible gollnitzGordon 13 13 ∧ ¬ 2 * 13 + 2 + (if 13 % 2 = 0 then 1 else 0) ≤ 13 :=
  ⟨(gollnitzGordon_feasible (by decide)).mpr (Or.inr rfl), by decide⟩

theorem gollnitzGordon_nondecreasing : Nondecreasing gollnitzGordon :=
  conditional_nondecreasing' 2 _

/-- The Göllnitz–Gordon partitions of 13. -/
theorem gollnitzGordon_thirteen : ircs gollnitzGordon 13 1 =
    [[1, 3, 9], [1, 4, 8], [1, 5, 7], [1, 12], [2, 11], [3, 10], [4, 9], [5, 8], [13]] := by
  simp [ircs, gollnitzGordon]

/-- "5 is a feasible initial part" of 13 and "6 is not". -/
theorem gollnitzGordon_feasible_thirteen :
    Feasible gollnitzGordon 13 5 ∧ ¬ Feasible gollnitzGordon 13 6 := by
  rw [gollnitzGordon_feasible (by decide), gollnitzGordon_feasible (by decide)]
  decide

/-! ## Schur partitions, lines 662–666 -/

/-- σ(x) = x + 3 + [x ≡ 0 (mod 3)] -/
def schur (x : Nat) : Nat := x + 3 + (if x % 3 = 0 then 1 else 0)

theorem schur_iff (n : Nat) (l : List Nat) :
    IsIRC schur n l ↔ IsComposition n l ∧
      ∀ (j : Nat) (h : j + 1 < l.length),
        l[j] + 3 + (if l[j] % 3 = 0 then 1 else 0) ≤ l[j + 1] :=
  isIRC_iff_getElem schur n l

/-- The difference between parts is at least 3 and no part 3j occurs with 3j + 3. -/
def schurEquiv (n : Nat) (hn : 0 < n) :
    {l : List Nat // IsIRC schur n l} ≃
      {p : Nat.Partition n // ConditionalGap 3 (· % 3 = 0) p.parts} :=
  conditionalEquiv (by decide) _ n hn

theorem schur_feasible {n x : Nat} (hx : 0 < x) :
    Feasible schur n x ↔ 2 * x + 3 + (if x % 3 = 0 then 1 else 0) ≤ n ∨ x = n := by
  rw [feasible_general _ hx, schur]
  omega

theorem schur_nondecreasing : Nondecreasing schur := conditional_nondecreasing' 3 _

/-- The Schur partitions of 9. The pair 3 + 6 is excluded although its difference is 3.
The thesis prints no list for this example. -/
theorem schur_nine : ircs schur 9 1 = [[1, 8], [2, 7], [9]] := by
  simp [ircs, schur]

/-! ## Göllnitz partitions, lines 667–671 -/

/-- σ(x) = x + 6 + [x ≡ 0, 1, 3 (mod 6)] -/
def gollnitz (x : Nat) : Nat := x + 6 + (if x % 6 ∈ [0, 1, 3] then 1 else 0)

theorem gollnitz_iff (n : Nat) (l : List Nat) :
    IsIRC gollnitz n l ↔ IsComposition n l ∧
      ∀ (j : Nat) (h : j + 1 < l.length),
        l[j] + 6 + (if l[j] % 6 ∈ [0, 1, 3] then 1 else 0) ≤ l[j + 1] :=
  isIRC_iff_getElem gollnitz n l

/-- The difference between parts is at least 6, or 7 above a part ≡ 0, 1 or 3 (mod 6). -/
def gollnitzEquiv (n : Nat) (hn : 0 < n) :
    {l : List Nat // IsIRC gollnitz n l} ≃
      {p : Nat.Partition n // ConditionalGap 6 (· % 6 ∈ [0, 1, 3]) p.parts} :=
  conditionalEquiv (by decide) _ n hn

theorem gollnitz_feasible {n x : Nat} (hx : 0 < x) :
    Feasible gollnitz n x ↔
      2 * x + 6 + (if x % 6 ∈ [0, 1, 3] then 1 else 0) ≤ n ∨ x = n := by
  rw [feasible_general _ hx, gollnitz]
  omega

theorem gollnitz_nondecreasing : Nondecreasing gollnitz := conditional_nondecreasing' 6 _

/-- The gap-only class at 12. The final signed table row additionally excludes 1 and 3.
The pair 3 + 9 is excluded although its difference is 6.
The thesis prints no list for this example. -/
theorem gollnitz_twelve : ircs gollnitz 12 1 = [[1, 11], [2, 10], [12]] := by
  simp [ircs, gollnitz]

/-! ## Agreement with the identity table -/

/-- These are the restriction functions evaluated by `Thesis.IRC.IdentityTable`. The row-specific
lower bounds and signed exclusions are additional conditions. -/
theorem restriction_agrees :
    IdentityTable.restriction .distinct = distinct ∧
    IdentityTable.restriction .rogersRamanujan1 = rogersRamanujan ∧
    IdentityTable.restriction .rogersRamanujan2 = rogersRamanujan ∧
    IdentityTable.restriction .gollnitzGordon1 = gollnitzGordon ∧
    IdentityTable.restriction .gollnitzGordon2 = gollnitzGordon ∧
    IdentityTable.restriction .schur1 = schur ∧
    IdentityTable.restriction .schur2 = schur ∧
    IdentityTable.restriction .gollnitzBig = gollnitz :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Thesis.Examples
