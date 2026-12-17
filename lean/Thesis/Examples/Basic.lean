module

public import Thesis.PartitionTheory.Basic
public import Mathlib.Data.List.Pairwise

@[expose] public section

/-!
# From restriction functions to classes of partition

Source: `thesis/irc/irc.tex`, lines 439–795. Each worked example names a class of partition
in terms that ignore order ("the difference between parts is at least 2") and then encodes
it by a condition on adjacent parts of an ascending composition. The results here justify
that step for every restriction with `x ≤ σ x`.
-/

namespace Thesis.Examples

open Thesis.IRC Thesis.PartitionTheory

/-- `eqn-inequalities`: the system σ(a_j) ≤ a_{j+1}, indexed from zero. -/
theorem adjacent_iff_getElem (σ : Nat → Nat) (l : List Nat) :
    Adjacent σ l ↔ ∀ (j : Nat) (h : j + 1 < l.length), σ l[j] ≤ l[j + 1] := by
  induction l with
  | nil => simp [Adjacent]
  | cons a t ih =>
    cases t with
    | nil => simp [Adjacent]
    | cons b bs =>
      change (σ a ≤ b ∧ Adjacent σ (b :: bs)) ↔ _
      rw [ih]
      constructor
      · rintro ⟨hab, h⟩ j hj
        cases j with
        | zero => exact hab
        | succ j => exact h j (by simpa using hj)
      · intro h
        exact ⟨h 0 (by simp), fun j hj => h (j + 1) (by simpa using hj)⟩

/-- A bound between neighbours extends to all ordered pairs when `x ≤ σ x`. -/
theorem adjacent_iff_pairwise (σ : Nat → Nat) (hσ : ∀ x, 0 < x → x ≤ σ x) {l : List Nat}
    (hl : ∀ x ∈ l, 0 < x) : Adjacent σ l ↔ l.Pairwise (fun a b => σ a ≤ b) := by
  induction l with
  | nil => simp [Adjacent]
  | cons a t ih =>
    cases t with
    | nil => simp [Adjacent]
    | cons b bs =>
      change (σ a ≤ b ∧ Adjacent σ (b :: bs)) ↔ _
      rw [ih fun x hx => hl x (List.mem_cons_of_mem _ hx), List.pairwise_cons (a := a)]
      constructor
      · rintro ⟨hab, h⟩
        refine ⟨fun x hx => ?_, h⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hab
        · exact hab.trans ((hσ b (hl b (by simp))).trans ((List.pairwise_cons.mp h).1 x hx))
      · exact fun h => ⟨h.1 b (by simp), h.2⟩

/-- Every two parts, taken in either order, are separated by the restriction. This is a
property of the multiset of parts. -/
def Separated (σ : Nat → Nat) (parts : Multiset Nat) : Prop :=
  parts.Pairwise fun a b => σ a ≤ b ∨ σ b ≤ a

theorem separated_coe (σ : Nat → Nat) (l : List Nat) :
    Separated σ l ↔ l.Pairwise fun a b => σ a ≤ b ∨ σ b ≤ a := by
  have : Std.Symm fun a b => σ a ≤ b ∨ σ b ≤ a := ⟨fun _ _ h => h.symm⟩
  exact Multiset.pairwise_coe_iff_pairwise

/-- The compositions restricted by σ are the ascending forms of the separated partitions. -/
theorem isIRC_iff_ascending (σ : Nat → Nat) (hσ : ∀ x, 0 < x → x ≤ σ x) (n : Nat)
    (l : List Nat) : IsIRC σ n l ↔ IsAscending n l ∧ Separated σ l := by
  rw [isIRC_iff_composition, IsAscending, and_assoc]
  refine and_congr_right fun hc => ?_
  rw [adjacent_iff_pairwise σ hσ hc.2.2, separated_coe, ← List.pairwise_and_iff]
  constructor <;> intro h <;> refine List.Pairwise.imp_of_mem ?_ h
  · intro a b ha _ hab
    exact ⟨(hσ a (hc.2.2 a ha)).trans hab, Or.inl hab⟩
  · rintro a b _ hb ⟨hle, h | h⟩
    · exact h
    · have := hσ b (hc.2.2 b hb)
      have hab : a = b := by omega
      subst hab
      exact h

/-- Forgetting order is a one-to-one correspondence between the compositions restricted by σ
and the partitions whose parts are separated by σ. -/
def classEquiv (σ : Nat → Nat) (hσ : ∀ x, 0 < x → x ≤ σ x) (n : Nat) (hn : 0 < n) :
    {l : List Nat // IsIRC σ n l} ≃ {p : Nat.Partition n // Separated σ p.parts} where
  toFun l := ⟨toPartition ((isIRC_iff_ascending σ hσ n l).mp l.property).1.1,
    ((isIRC_iff_ascending σ hσ n l).mp l.property).2⟩
  invFun p := ⟨p.val.parts.sort (· ≤ ·), (isIRC_iff_ascending σ hσ n _).mpr
    ⟨isAscending_sort hn p.val, by rw [Multiset.sort_eq]; exact p.property⟩⟩
  left_inv l := Subtype.ext
    (sort_coe_of_ascending ((isIRC_iff_ascending σ hσ n l).mp l.property).1.2)
  right_inv _ := Subtype.ext (Nat.Partition.ext (Multiset.sort_eq ..))

theorem classEquiv_parts (σ : Nat → Nat) (hσ : ∀ x, 0 < x → x ≤ σ x) (n : Nat) (hn : 0 < n)
    (l : {l : List Nat // IsIRC σ n l}) :
    (classEquiv σ hσ n hn l).val.parts = (l.val : Multiset Nat) := rfl

/-- In an ascending list the first part is the least. -/
theorem head_bound_iff {n m : Nat} {l : List Nat} (h : IsAscending n l) :
    m ≤ l.headD 0 ↔ ∀ x ∈ l, m ≤ x := by
  cases l with
  | nil => exact (h.1.1 rfl).elim
  | cons a t =>
    constructor
    · intro hm x hx
      change m ≤ a at hm
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hm
      · exact hm.trans ((List.pairwise_cons.mp h.2).1 x hx)
    · exact fun hm => hm a (by simp)

theorem bounded_iff_ascending (σ : Nat → Nat) (hσ : ∀ x, 0 < x → x ≤ σ x) (n m : Nat)
    (l : List Nat) :
    Bounded σ n m l ↔ IsAscending n l ∧ Separated σ l ∧ ∀ x ∈ l, m ≤ x := by
  rw [Bounded, isIRC_iff_ascending σ hσ, and_assoc]
  exact and_congr_right fun h => and_congr_right fun _ => head_bound_iff h

/-- Count compositions by an order-free property of partitions. -/
theorem C_eq_card_partitions (σ : Nat → Nat) (hσ : ∀ x, 0 < x → x ≤ σ x) {n m : Nat}
    (hn : 0 < n) (hm : 0 < m) (P : Multiset Nat → Prop) [DecidablePred P]
    (hP : ∀ s : Multiset Nat, (∀ x ∈ s, 0 < x) → (P s ↔ Separated σ s ∧ ∀ x ∈ s, m ≤ x)) :
    C σ n m = (Finset.univ.filter fun p : Nat.Partition n => P p.parts).card := by
  unfold C
  symm
  refine Finset.card_bij (fun p _ => p.parts.sort (· ≤ ·)) ?_ ?_ ?_
  · intro p hp
    have h := (hP p.parts fun _ hx => p.parts_pos hx).mp (Finset.mem_filter.mp hp).2
    rw [List.mem_toFinset, mem_ircs_iff σ (fun x hx => hx.trans_le (hσ x hx)) n m hm,
      bounded_iff_ascending σ hσ, Multiset.sort_eq]
    exact ⟨isAscending_sort hn p, h.1, fun x hx => h.2 x ((Multiset.mem_sort _).mp hx)⟩
  · intro p _ q _ h
    apply Nat.Partition.ext
    rw [← Multiset.sort_eq p.parts (· ≤ ·), ← Multiset.sort_eq q.parts (· ≤ ·), h]
  · intro l hl
    rw [List.mem_toFinset, mem_ircs_iff σ (fun x hx => hx.trans_le (hσ x hx)) n m hm,
      bounded_iff_ascending σ hσ] at hl
    obtain ⟨ha, hs, hb⟩ := hl
    refine ⟨toPartition ha.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      sort_coe_of_ascending ha.2⟩
    exact (hP _ fun x hx => ha.1.2.2 x hx).mpr ⟨hs, hb⟩

/-- When σ strictly increases every part, separation says that the parts are distinct and
that every pair of them is far enough apart. -/
theorem separated_iff_of_lt (σ : Nat → Nat) (hσ : ∀ x, 0 < x → x < σ x) {s : Multiset Nat}
    (hs : ∀ x ∈ s, 0 < x) :
    Separated σ s ↔ s.Nodup ∧ ∀ a ∈ s, ∀ b ∈ s, a < b → σ a ≤ b := by
  induction s using Quotient.inductionOn with
  | h l =>
    change Separated σ (l : Multiset Nat) ↔ (l : Multiset Nat).Nodup ∧ _
    rw [separated_coe, Multiset.coe_nodup]
    have hl : ∀ x ∈ l, 0 < x := hs
    constructor
    · intro h
      have nd : l.Nodup := h.imp_of_mem fun {a b} ha hb hab he => by
        subst he
        have := hσ a (hl a ha)
        omega
      have : Std.Symm fun a b => σ a ≤ b ∨ σ b ≤ a := ⟨fun _ _ h => h.symm⟩
      refine ⟨nd, fun a ha b hb hab => ?_⟩
      rcases h.forall ha hb (Nat.ne_of_lt hab) with h | h
      · exact h
      · have := hσ b (hl b hb)
        omega
    · rintro ⟨nd, h⟩
      refine nd.imp_of_mem fun {a b} ha hb hab => ?_
      rcases Nat.lt_or_gt_of_ne hab with lt | gt
      · exact Or.inl (h a ha b hb lt)
      · exact Or.inr (h b hb a ha gt)

/-- The thesis's feasibility condition when σ(x) = x + d(x). -/
theorem feasible_gap (d : Nat → Nat) {n x : Nat} (hx : 0 < x) :
    Feasible (fun x => x + d x) n x ↔ 2 * x + d x ≤ n ∨ x = n := by
  rw [feasible_general _ hx]
  omega

end Thesis.Examples
