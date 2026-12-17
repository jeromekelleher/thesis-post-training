module

public import Extensions.Background.Compositions

@[expose] public section

/-!
# The lexicographic minimum and the succession rule

Copied from the thesis library at commit c2d415c, keeping only what the extensions use. The
statements and proofs are unchanged. The root namespace is `Extensions` in place of `Thesis`.
-/

/-! ### From `lean/Thesis/Algorithms/LexMin.lean` -/

namespace Extensions.LexMin

open Extensions.IRC

/-- The lexicographic minimum uses the first differing part, including the final
position of the shorter composition (the corrected order in thesis erratum 4). -/
def IsMinimum (σ : Nat → Nat) (n m : Nat) (l : List Nat) : Prop :=
  Bounded σ n m l ∧ ∀ r, Bounded σ n m r → l = r ∨ List.Lex (· < ·) l r

/-- The Chapter 4 recurrence. The positivity check makes the recursion total on Nat. -/
def greedy (σ : Nat → Nat) (n m : Nat) : List Nat :=
  if _h : 0 < m ∧ m + σ m ≤ n then
    m :: greedy σ (n - m) (σ m)
  else [n]
termination_by n
decreasing_by omega

theorem greedy_first (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n) :
    ∃ rest, ircs σ n m = greedy σ n m :: rest := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    by_cases hc : 0 < m ∧ m < n ∧ m + σ m ≤ n
    · obtain ⟨h0, h1, h2⟩ := hc
      have hs := hpos m h0
      obtain ⟨rest, hr⟩ := ih (n - m) (by omega) (σ m) hs (by omega)
      refine ⟨rest.map (m :: ·) ++ ircs σ n (m+1), ?_⟩
      have this : 0 < m ∧ m + σ m ≤ n := ⟨h0, h2⟩
      have hg : greedy σ n m = m :: greedy σ (n - m) (σ m) := by
        conv_lhs => rw [greedy]
        rw [dite_eq_left this]
      rw [RecGen.recgen_ircs_branch σ n m ⟨h0, h1⟩, hg, hr]
      simp
    · have this : ¬(0 < m ∧ m + σ m ≤ n) := by
        intro ⟨a, b⟩
        have := hpos m a
        exact hc ⟨a, by omega, b⟩
      have hg : greedy σ n m = [n] := by
        conv_lhs => rw [greedy]
        rw [dite_eq_right this]
      rw [RecGen.recgen_ircs_stop σ hmono n m hm hmn hc, hg]
      exact ⟨[], rfl⟩

private theorem first_isMinimum (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    {n m : Nat} (hm : 0 < m) {l : List Nat} {rest : List (List Nat)}
    (hr : ircs σ n m = l :: rest) : IsMinimum σ n m l := by
  have sorted := ircs_pairwise_lex σ hpos n m hm
  rw [hr] at sorted
  refine ⟨(mem_ircs_iff σ hpos n m hm _).mp (by rw [hr]; exact List.mem_cons_self), ?_⟩
  intro r hb
  have member := (mem_ircs_iff σ hpos n m hm r).mpr hb
  rw [hr, List.mem_cons] at member
  exact member.elim (fun h => Or.inl h.symm) (fun h => Or.inr ((List.pairwise_cons.mp sorted).1 r h))

/-- The greedy recurrence satisfies the mathematical minimum specification. -/
theorem greedy_minimum (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n) : IsMinimum σ n m (greedy σ n m) := by
  obtain ⟨rest, hr⟩ := greedy_first σ hpos hmono n m hm hmn
  exact first_isMinimum σ hpos hm hr

end Extensions.LexMin

/-! ### From `lean/Thesis/Generation/LexSucc.lean` -/

namespace Extensions.LexSucc

open Extensions.IRC

/-- Both compositions belong to the bounded set, and the successor is its least
member strictly above the input in lexicographic order. -/
def IsSuccessor (σ : Nat → Nat) (n m : Nat) (p q : List Nat) : Prop :=
  Bounded σ n m p ∧ Bounded σ n m q ∧ List.Lex (· < ·) p q ∧
    ∀ r, Bounded σ n m r → List.Lex (· < ·) p r → q = r ∨ List.Lex (· < ·) q r

/-- The singleton [n] has no strictly larger admissible composition of total n. -/
theorem singleton_last (σ : Nat → Nat) {n m : Nat} {r : List Nat} (hr : Bounded σ n m r) :
    ¬ [n] < r := by
  cases r with
  | nil => exact (hr.1.1 rfl).elim
  | cons x xs =>
    by_cases h : n ≤ x
    · have hn := hr.1.2.2.1 x (by simp)
      have hs := hr.1.2.1
      simp only [List.sum_cons] at hs
      have eq := (bounded_self_iff σ (show 0 < n by omega) _).mp ⟨hr.1, h⟩
      rw [eq]
      exact List.lt_irrefl _
    · intro lt
      rcases List.cons_lt_cons_iff.mp lt with lt | ⟨eq, _⟩ <;> omega

/-- Removing the first part of a composition with a nonempty tail gives the
restricted tail set used by the prefix induction. -/
private theorem split_head {σ : Nat → Nat} {n m x : Nat} {xs : List Nat}
    (h : Bounded σ n m (x :: xs)) (hne : xs ≠ []) :
    0 < x ∧ x < n ∧ m ≤ x ∧ Bounded σ (n-x) (σ x) xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons y ys =>
    have hx := h.1.2.2.1 x (by simp)
    have hy := h.1.2.2.1 y (by simp)
    have hs := h.1.2.1
    simp only [List.sum_cons] at hs
    exact ⟨hx, by omega, h.2, (cons_iff σ hx (by omega) _).mp ⟨h.1, Nat.le_refl x⟩⟩

/-- An admissible suffix starting above a can replace the last pair, even with
a first-part bound on the whole composition and an arbitrary restriction. -/
theorem replace_pair {σ : Nat → Nat} {n m a z : Nat} (front : List Nat)
    {s : List Nat} (hp : Bounded σ n m (front ++ [a,z]))
    (hs : Bounded σ (a+z) (a+1) s) :
    Bounded σ n m (front ++ s) ∧ front ++ [a,z] < front ++ s := by
  induction front generalizing n m with
  | nil =>
    cases s with
    | nil => exact (hs.1.1 rfl).elim
    | cons b bs =>
      have hab : a+1 ≤ b := hs.2
      have hma : m ≤ a := hp.2
      have total : a+z = n := by simpa using hp.1.2.1
      exact ⟨⟨total ▸ hs.1, show m ≤ b by omega⟩, List.Lex.rel (by omega : a < b)⟩
  | cons x xs ih =>
    obtain ⟨hx, hxn, hm, ht⟩ := split_head hp (by simp)
    obtain ⟨valid, lt⟩ := ih ht
    exact ⟨⟨((cons_iff σ hx hxn _).mpr valid).1, hm⟩, List.Lex.cons lt⟩

/-- For any admissible list above the input, the proposed successor either
precedes it at an earlier part or shares the front and wins by suffix minimality. -/
theorem least_above {σ : Nat → Nat} {n m a z : Nat} (front : List Nat)
    {s : List Nat} (hs : LexMin.IsMinimum σ (a+z) (a+1) s)
    (hp : Bounded σ n m (front ++ [a,z])) {r : List Nat}
    (hr : Bounded σ n m r) (lt : front ++ [a,z] < r) :
    front ++ s = r ∨ front ++ s < r := by
  induction front generalizing n m r with
  | nil =>
    cases r with
    | nil => exact (hr.1.1 rfl).elim
    | cons b bs =>
      have total : a+z = n := by simpa using hp.1.2.1
      have hab : a < b := by
        rcases List.cons_lt_cons_iff.mp lt with gt | ⟨rfl, tailLt⟩
        · exact gt
        · have ha := hp.1.2.2.1 a (by simp)
          have hz := hp.1.2.2.1 z (by simp)
          have ht := (cons_iff σ ha (show a < n by omega) bs).mp ⟨hr.1, Nat.le_refl a⟩
          rw [show n-a = z by omega] at ht
          exact (singleton_last σ ht tailLt).elim
      exact hs.2 _ ⟨total.symm ▸ hr.1, hab⟩
  | cons x xs ih =>
    cases r with
    | nil => exact (hr.1.1 rfl).elim
    | cons b bs =>
      rcases List.cons_lt_cons_iff.mp lt with gt | ⟨rfl, tailLt⟩
      · exact Or.inr (List.Lex.rel gt)
      · obtain ⟨hx, hxn, _, ht⟩ := split_head hp (by simp)
        have tail := (cons_iff σ hx hxn bs).mp ⟨hr.1, Nat.le_refl x⟩
        rcases ih ht tail tailLt with eq | less
        · exact Or.inl (congrArg (x :: ·) eq)
        · exact Or.inr (List.Lex.cons less)

/-- Thesis succession rule, using the mathematical suffix minimum. -/
theorem successor_of_minimum (σ : Nat → Nat) {n m a z : Nat} (front : List Nat)
    {s : List Nat} (hp : Bounded σ n m (front ++ [a,z]))
    (hs : LexMin.IsMinimum σ (a+z) (a+1) s) :
    IsSuccessor σ n m (front ++ [a,z]) (front ++ s) := by
  obtain ⟨hq, lt⟩ := replace_pair front hp hs.1
  exact ⟨hp, hq, lt, fun _ hr above => least_above front hs hp hr above⟩

/-- Under monotonicity the greedy suffix used in the RuleGen listing suffices. -/
theorem greedy_successor (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m a z : Nat} (front : List Nat) (hp : Bounded σ n m (front ++ [a,z])) :
    IsSuccessor σ n m (front ++ [a,z]) (front ++ LexMin.greedy σ (a+z) (a+1)) := by
  have hz := hp.1.2.2.1 z (by simp)
  exact successor_of_minimum σ front hp (LexMin.greedy_minimum σ hpos hmono _ _ (by omega) (by omega))

end Extensions.LexSucc
