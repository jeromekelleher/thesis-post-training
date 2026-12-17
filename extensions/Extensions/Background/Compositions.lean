module

public import Mathlib.Data.List.Lex
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Common

@[expose] public section

/-!
# Interpart restricted compositions

Copied from the thesis library at commit c2d415c, keeping only what the extensions use. The
statements and proofs are unchanged. The root namespace is `Extensions` in place of `Thesis`.
-/

/-! ### From `lean/Thesis/IRC/Basic.lean` -/

namespace Extensions

/-- Adjacent parts are in the order specified by the restriction function. -/
def Adjacent (σ : Nat → Nat) : List Nat → Prop
  | a :: b :: rest => σ a ≤ b ∧ Adjacent σ (b :: rest)
  | _ => True

def IsIRC (σ : Nat → Nat) (n : Nat) (parts : List Nat) : Prop :=
  parts ≠ [] ∧ parts.sum = n ∧ (∀ x ∈ parts, 0 < x) ∧ Adjacent σ parts

end Extensions

/-! ### From `lean/Thesis/IRC/Feasibility.lean` -/

namespace Extensions.IRC

/-- Definition 3.1, including the positive-total convention. -/
def IsComposition (n : Nat) (l : List Nat) : Prop :=
  l ≠ [] ∧ l.sum = n ∧ ∀ x ∈ l, 0 < x

theorem isIRC_iff_composition (σ : Nat → Nat) (n : Nat) (l : List Nat) :
    IsIRC σ n l ↔ IsComposition n l ∧ Adjacent σ l := by
  simp only [IsComposition, IsIRC]
  tauto

end Extensions.IRC

/-! ### From `lean/Thesis/IRC/Bijection.lean` -/

namespace Extensions.IRC

/-- An IRC of `n` whose first part is at least `m`. -/
def Bounded (σ : Nat → Nat) (n m : Nat) (l : List Nat) : Prop :=
  IsIRC σ n l ∧ m ≤ l.headD 0

/-- The singleton base case. -/
theorem bounded_singleton (σ : Nat → Nat) {n : Nat} (hn : 0 < n) :
    Bounded σ n n [n] :=
  ⟨⟨by simp, by simp, by simpa using hn, trivial⟩, Nat.le_refl n⟩

theorem cons_iff (σ : Nat → Nat) {n x : Nat} (hx : 0 < x) (hxn : x < n)
    (t : List Nat) :
    Bounded σ n x (x :: t) ↔ Bounded σ (n - x) (σ x) t := by
  cases t with
  | nil =>
    constructor
    · rintro ⟨⟨_, hsum, _, _⟩, _⟩
      simp at hsum
      omega
    · rintro ⟨⟨hne, _⟩, _⟩
      exact absurd rfl hne
  | cons y ys =>
    constructor
    · rintro ⟨⟨_, hsum, hpos, hadj⟩, _⟩
      refine ⟨⟨by simp, ?_, ?_, hadj.2⟩, hadj.1⟩
      · rw [List.sum_cons] at hsum
        omega
      · intro z hz
        exact hpos z (List.mem_cons_of_mem x hz)
    · rintro ⟨⟨_, hsum, hpos, hadj⟩, hhead⟩
      refine ⟨⟨by simp, ?_, ?_, ?_⟩, Nat.le_refl x⟩
      · rw [List.sum_cons, hsum]
        omega
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hx
        · exact hpos z hz
      · show σ x ≤ y ∧ Adjacent σ (y :: ys)
        exact ⟨hhead, hadj⟩

end Extensions.IRC

/-! ### From `lean/Thesis/IRC/Enumeration.lean` -/

namespace Extensions.IRC

/-- All IRCs of `n` with first part at least `m`, in lexicographic order. -/
def ircs (σ : Nat → Nat) (n m : Nat) : List (List Nat) :=
  if _h : 0 < m ∧ m < n then
    (ircs σ (n - m) (σ m)).map (m :: ·) ++ ircs σ n (m + 1)
  else if 0 < m ∧ m = n then [[n]]
  else []
termination_by (n, n - m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-- The first part of a list of naturals is at most its sum. -/
theorem headD_le_sum (l : List Nat) : l.headD 0 ≤ l.sum := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons x t =>
    show x ≤ (x :: t).sum
    rw [List.sum_cons]
    exact Nat.le_add_right _ _

theorem bounded_le (σ : Nat → Nat) {n m : Nat} {l : List Nat}
    (h : Bounded σ n m l) : m ≤ n := by
  have hsum : l.sum = n := h.1.2.1
  have hhead : m ≤ l.headD 0 := h.2
  have := headD_le_sum l
  omega

theorem bounded_self_iff (σ : Nat → Nat) {n : Nat} (hn : 0 < n) (l : List Nat) :
    Bounded σ n n l ↔ l = [n] := by
  constructor
  · rintro ⟨⟨hne, hsum, hpos, _⟩, hhead⟩
    cases l with
    | nil => exact absurd rfl hne
    | cons x t =>
      simp only [List.headD_cons] at hhead
      rw [List.sum_cons] at hsum
      cases t with
      | nil =>
        simp only [List.sum_nil] at hsum
        have hx : x = n := by omega
        rw [hx]
      | cons y ys =>
        have hy : 0 < y := hpos y (by simp)
        rw [List.sum_cons] at hsum
        omega
  · rintro rfl
    exact bounded_singleton σ hn

theorem bounded_split (σ : Nat → Nat) {n m : Nat} (hm : 0 < m) (hmn : m < n)
    (l : List Nat) :
    Bounded σ n m l ↔
      (∃ t, Bounded σ (n - m) (σ m) t ∧ m :: t = l) ∨ Bounded σ n (m + 1) l := by
  constructor
  · intro h
    cases l with
    | nil => exact absurd rfl h.1.1
    | cons x t =>
      have hhead : m ≤ x := by simpa using h.2
      by_cases hx : x = m
      · subst x
        exact Or.inl ⟨t, (cons_iff σ hm hmn t).mp ⟨h.1, Nat.le_refl m⟩, rfl⟩
      · refine Or.inr ⟨h.1, ?_⟩
        show m + 1 ≤ x
        omega
  · rintro (⟨t, ht, rfl⟩ | h)
    · exact (cons_iff σ hm hmn t).mpr ht
    · exact ⟨h.1, Nat.le_trans (Nat.le_succ m) h.2⟩

theorem mem_ircs_iff (σ : Nat → Nat) (hσ : ∀ a, 0 < a → 0 < σ a)
    (n m : Nat) (hm : 0 < m) (l : List Nat) :
    l ∈ ircs σ n m ↔ Bounded σ n m l := by
  rw [ircs]
  split
  · rename_i h
    rw [List.mem_append, List.mem_map, bounded_split σ hm h.2]
    have ih1 : ∀ t, t ∈ ircs σ (n - m) (σ m) ↔ Bounded σ (n - m) (σ m) t :=
      fun t => mem_ircs_iff σ hσ (n - m) (σ m) (hσ m hm) t
    have ih2 : l ∈ ircs σ n (m + 1) ↔ Bounded σ n (m + 1) l :=
      mem_ircs_iff σ hσ n (m + 1) (Nat.succ_pos m) l
    simp only [ih1, ih2]
  · rename_i h
    split
    · rename_i h'
      obtain ⟨_, rfl⟩ := h'
      rw [List.mem_singleton, bounded_self_iff σ hm]
    · rename_i h'
      simp only [List.not_mem_nil, false_iff]
      intro hb
      have := bounded_le σ hb
      omega
termination_by (n, n - m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-- The output is strictly increasing in the lexicographic order. -/
theorem ircs_pairwise_lex (σ : Nat → Nat) (hσ : ∀ a, 0 < a → 0 < σ a)
    (n m : Nat) (hm : 0 < m) :
    (ircs σ n m).Pairwise (List.Lex (· < ·)) := by
  rw [ircs]
  split
  · rename_i h
    rw [List.pairwise_append, List.pairwise_map]
    refine ⟨?_, ircs_pairwise_lex σ hσ n (m + 1) (Nat.succ_pos m), ?_⟩
    · exact (ircs_pairwise_lex σ hσ (n - m) (σ m) (hσ m hm)).imp
        (fun hab => List.Lex.cons hab)
    · intro a ha b hb
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
      have hb' := (mem_ircs_iff σ hσ n (m + 1) (Nat.succ_pos m) b).mp hb
      cases b with
      | nil => exact absurd rfl hb'.1.1
      | cons x xs =>
        have hx : m + 1 ≤ x := by simpa using hb'.2
        exact List.Lex.rel (show m < x by omega)
  · split
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
termination_by (n, n - m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

end Extensions.IRC

/-! ### From `lean/Thesis/IRC/Counting.lean` -/

namespace Extensions.IRC

/-- Cardinality of the enumeration. For positive minimum part and positive restrictions,
`C_eq_card` identifies this with the cardinality of the set specified by `Bounded`. -/
def C (σ : Nat → Nat) (n m : Nat) : Nat :=
  (ircs σ n m).toFinset.card

end Extensions.IRC

/-! ### From `lean/Thesis/Algorithms/RecGen.lean` -/

namespace Extensions.RecGen

open Extensions.IRC

theorem recgen_ircs_branch (σ : Nat → Nat) (n m : Nat) (h : 0 < m ∧ m < n) :
    ircs σ n m =
      (ircs σ (n - m) (σ m)).map (m :: ·) ++ ircs σ n (m + 1) := by
  rw [ircs]
  simp [h.1, h.2]

theorem recgen_ircs_empty (σ : Nat → Nat) (n m : Nat) (h : n < m) :
    ircs σ n m = [] := by
  rw [ircs]
  simp [show ¬(0 < m ∧ m < n) by omega, show ¬(0 < m ∧ m = n) by omega]

theorem recgen_ircs_stop (σ : Nat → Nat)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n)
    (h : ¬(0 < m ∧ m < n ∧ m + σ m ≤ n)) :
    ircs σ n m = [[n]] := by
  by_cases hlt : m < n
  · have hs : n - m < σ m := by omega
    have hstep : σ m ≤ σ (m + 1) := hmono m (m + 1) hm (by omega)
    have ih : ircs σ n (m + 1) = [[n]] :=
      recgen_ircs_stop σ hmono n (m + 1) (by omega) (by omega) (by omega)
    rw [recgen_ircs_branch σ n m ⟨hm, hlt⟩]
    simp [recgen_ircs_empty σ (n - m) (σ m) hs, ih]
  · have heq : m = n := by omega
    subst n
    rw [ircs]
    simp [hm]
termination_by n - m

end Extensions.RecGen

/-! ### From `lean/Thesis/Generation/Terminal.lean` -/

namespace Extensions.Terminal

open Extensions.IRC

theorem exists_last_pair {l : List Nat} (h : 2 ≤ l.length) :
    ∃ front a z, l = front ++ [a, z] := by
  cases e : l.reverse with
  | nil =>
    have := congrArg List.length e
    simp at this
    simp [this] at h
  | cons z r =>
    cases r with
    | nil =>
      have := congrArg List.length e
      simp at this
      omega
    | cons a r => exact ⟨r.reverse, a, z, by simpa using congrArg List.reverse e⟩

/-- `def-terminal-compositions`, lines 1300–1308. With k the length of l, the thesis parts
a_{k-1} and a_k are the zero-based entries k-2 and k-1. -/
def IsTerminal (σ : Nat → Nat) (l : List Nat) : Prop :=
  l.length = 1 ∨ ∃ _ : 2 ≤ l.length,
    σ l[l.length - 2] + σ (σ l[l.length - 2]) ≤ l[l.length - 1]

/-- The terminal compositions in S(n, m), lines 1305–1306. -/
def terminalSet (σ : Nat → Nat) (n m : Nat) : Set (List Nat) :=
  {l | Bounded σ n m l ∧ IsTerminal σ l}

/-- The number of terminal compositions, lines 1306–1307. -/
noncomputable def T (σ : Nat → Nat) (n m : Nat) : Nat := (terminalSet σ n m).ncard

theorem isTerminal_append_pair (σ : Nat → Nat) (front : List Nat) (a z : Nat) :
    IsTerminal σ (front ++ [a, z]) ↔ σ a + σ (σ a) ≤ z := by
  simp [IsTerminal]

/-- A new first part does not affect terminality when at least two parts follow it. -/
theorem isTerminal_cons (σ : Nat → Nat) (x : Nat) {t : List Nat} (h : 2 ≤ t.length) :
    IsTerminal σ (x :: t) ↔ IsTerminal σ t := by
  obtain ⟨front, a, z, rfl⟩ := exists_last_pair h
  rw [← List.cons_append, isTerminal_append_pair, isTerminal_append_pair]

end Extensions.Terminal

/-! ### From `lean/Thesis/IRC/IdentityTable.lean` -/

namespace Extensions.IdentityTable

/-- The thirteen rows of the Chapter 3 table, in print order. -/
inductive Row where
  | distinct | rogersRamanujan1 | rogersRamanujan2 | evenNoRepeat | oddNoRepeat
  | gollnitzGordon1 | gollnitzGordon2 | gollnitz1 | gollnitz2 | schur1 | schur2
  | alladi | gollnitzBig
  deriving Repr, DecidableEq

def restriction : Row → Nat → Nat
  | .distinct, x => x + 1
  | .rogersRamanujan1, x | .rogersRamanujan2, x => x + 2
  | .evenNoRepeat, x => x + (if x % 2 = 0 then 1 else 0)
  | .oddNoRepeat, x => x + (if x % 2 = 1 then 1 else 0)
  | .gollnitzGordon1, x | .gollnitzGordon2, x => x + 2 + (if x % 2 = 0 then 1 else 0)
  | .gollnitz1, x | .gollnitz2, x => x + 2 + (if x % 2 = 1 then 1 else 0)
  | .schur1, x | .schur2, x => x + 3 + (if x % 3 = 0 then 1 else 0)
  | .alladi, x => x + 6 + (if x % 2 = 0 then 1 else 0)
  | .gollnitzBig, x => x + 6 + (if x % 6 ∈ [0, 1, 3] then 1 else 0)

end Extensions.IdentityTable
