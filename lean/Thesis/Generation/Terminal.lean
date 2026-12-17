module

public import Thesis.Generation.LexSucc
public import Thesis.IRC.Counting
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Terminal and nonterminal compositions (Chapter 4)

Source: `thesis/girc/girc.tex`. The thesis takes σ from positive integers to positive
integers. Here σ has type `Nat → Nat`, `hpos` states that codomain condition on positive
inputs, and `hmono` states that σ is nondecreasing on positive inputs.

| Source | Lines | Declarations |
|---|---|---|
| `def-terminal-compositions` | 1300–1308 | `IsTerminal`, `terminalSet`, `T` |
| `def-nonterminal-compositions` | 1309–1317 | `IsNonterminal`, `nonterminalSet`, `N` |
| T ∪ N = S, disjoint | 1294–1295, 1319–1321 | `terminalSet_union_nonterminalSet`, `terminalSet_disjoint` |
| `lem-nonterminal-lexmin-two-parts` | 1337–1354 | `lexmin_two_parts` (corrected), `lexmin_two_parts_printed_false` |
| `the-nonterminal-lexsucc` | 1365–1407 | `nonterminal_successor`, `nonterminal_lexsucc` |
| N = C − T | 1420–1423 | `C_eq_T_add_N`, `N_eq_C_sub_T` |
| `the-ntirc`, recursive case | 1438–1450 | `T_step` |
| `the-ntirc`, base case | 1444, 1450–1463 | `T_base` |
| `the-ntirc`, combined | 1438–1445 | `T_recurrence` |
| `fig-composition-blocks` | 1277–1291 | `distinct_twelve`, `distinct_twelve_terminals` |

Errata.

* Line 1341 (repeated on line 1352) prints `M(m, m) = ⟨m, n - m⟩`. The minimum meant is
  `M(n, m)`. The set S(m, m) contains only `[m]`, so the printed equation never holds.
  `lexmin_two_parts_printed_false` uses σ = 1, n = 2, m = 1, where `M(1, 1) = [1]`.
* Lines 1439–1444 use the displayed base case before the recursive case.
  `T_step_fails_at_base` checks this precedence at n = 2, m = 1.
* The forward reference at lines 1475–1479 calls p(n) − p(n−2) the nonterminal
  count. Chapter 5 assigns it to terminal partitions. At n = 3 the two counts differ.
* The half-terminal observation for unrestricted compositions needs n ≥ 2.
  The greedy suffix of a terminal composition may also have only two parts.
* The proof on lines 1452–1460 considers only two-part compositions. `T_base` also
  excludes longer ones, since their first three parts already sum to more than n.
-/

namespace Thesis.Terminal

open Thesis.IRC

/-! ## Definitions -/

/-- `def-terminal-compositions`, lines 1300–1308. With k the length of l, the thesis parts
a_{k-1} and a_k are the zero-based entries k-2 and k-1. -/
def IsTerminal (σ : Nat → Nat) (l : List Nat) : Prop :=
  l.length = 1 ∨ ∃ _ : 2 ≤ l.length,
    σ l[l.length - 2] + σ (σ l[l.length - 2]) ≤ l[l.length - 1]

/-- `def-nonterminal-compositions`, lines 1309–1317. A composition is nonempty, so the
condition k ≠ 1 is the same as 2 ≤ k. -/
def IsNonterminal (σ : Nat → Nat) (l : List Nat) : Prop :=
  ∃ _ : 2 ≤ l.length, σ l[l.length - 2] + σ (σ l[l.length - 2]) > l[l.length - 1]

instance (σ : Nat → Nat) : DecidablePred (IsTerminal σ) := fun l =>
  inferInstanceAs (Decidable (l.length = 1 ∨ ∃ _ : 2 ≤ l.length,
    σ l[l.length - 2] + σ (σ l[l.length - 2]) ≤ l[l.length - 1]))

instance (σ : Nat → Nat) : DecidablePred (IsNonterminal σ) := fun l =>
  inferInstanceAs (Decidable (∃ _ : 2 ≤ l.length,
    σ l[l.length - 2] + σ (σ l[l.length - 2]) > l[l.length - 1]))

/-- The terminal compositions in S(n, m), lines 1305–1306. -/
def terminalSet (σ : Nat → Nat) (n m : Nat) : Set (List Nat) :=
  {l | Bounded σ n m l ∧ IsTerminal σ l}

/-- The nonterminal compositions in S(n, m), lines 1314–1315. -/
def nonterminalSet (σ : Nat → Nat) (n m : Nat) : Set (List Nat) :=
  {l | Bounded σ n m l ∧ IsNonterminal σ l}

/-- The number of terminal compositions, lines 1306–1307. -/
noncomputable def T (σ : Nat → Nat) (n m : Nat) : Nat := (terminalSet σ n m).ncard

/-- The number of nonterminal compositions, lines 1315–1316. -/
noncomputable def N (σ : Nat → Nat) (n m : Nat) : Nat := (nonterminalSet σ n m).ncard

/-! ## Shape lemmas -/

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

theorem isTerminal_append_pair (σ : Nat → Nat) (front : List Nat) (a z : Nat) :
    IsTerminal σ (front ++ [a, z]) ↔ σ a + σ (σ a) ≤ z := by
  simp [IsTerminal]

theorem isNonterminal_append_pair (σ : Nat → Nat) (front : List Nat) (a z : Nat) :
    IsNonterminal σ (front ++ [a, z]) ↔ z < σ a + σ (σ a) := by
  simp [IsNonterminal]

/-- A new first part does not affect terminality when at least two parts follow it. -/
theorem isTerminal_cons (σ : Nat → Nat) (x : Nat) {t : List Nat} (h : 2 ≤ t.length) :
    IsTerminal σ (x :: t) ↔ IsTerminal σ t := by
  obtain ⟨front, a, z, rfl⟩ := exists_last_pair h
  rw [← List.cons_append, isTerminal_append_pair, isTerminal_append_pair]

/-- On nonempty lists the two definitions are complementary. -/
theorem isNonterminal_iff_not_isTerminal (σ : Nat → Nat) {l : List Nat} (hne : l ≠ []) :
    IsNonterminal σ l ↔ ¬ IsTerminal σ l := by
  have hl := List.length_pos_iff.mpr hne
  by_cases h : 2 ≤ l.length
  · obtain ⟨front, a, z, rfl⟩ := exists_last_pair h
    rw [isNonterminal_append_pair, isTerminal_append_pair, Nat.not_le]
  · have h1 : l.length = 1 := by omega
    simp [IsNonterminal, IsTerminal, h1]

/-- Lines 1319–1321. -/
theorem terminalSet_union_nonterminalSet (σ : Nat → Nat) (n m : Nat) :
    terminalSet σ n m ∪ nonterminalSet σ n m = {l | Bounded σ n m l} := by
  ext l
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    by_cases ht : IsTerminal σ l
    · exact Or.inl ⟨h, ht⟩
    · exact Or.inr ⟨h, (isNonterminal_iff_not_isTerminal σ h.1.1).mpr ht⟩

/-- Lines 1294–1295. -/
theorem terminalSet_disjoint (σ : Nat → Nat) (n m : Nat) :
    Disjoint (terminalSet σ n m) (nonterminalSet σ n m) := by
  rw [Set.disjoint_left]
  intro l ht hn
  exact (isNonterminal_iff_not_isTerminal σ ht.1.1.1).mp hn.2 ht.2

/-! ## Two-part minimum -/

private theorem greedy_step (σ : Nat → Nat) {n m : Nat} (h : 0 < m ∧ m + σ m ≤ n) :
    LexMin.greedy σ n m = m :: LexMin.greedy σ (n - m) (σ m) := by
  conv_lhs => rw [LexMin.greedy]
  rw [dite_eq_left h]

private theorem greedy_stop (σ : Nat → Nat) {n m : Nat} (h : ¬(0 < m ∧ m + σ m ≤ n)) :
    LexMin.greedy σ n m = [n] := by
  rw [LexMin.greedy, dite_eq_right h]

/-- The two-part case of the recurrence. The guard passes at m and fails at σ m. -/
theorem greedy_two_parts (σ : Nat → Nat) {n m : Nat} (hm : 0 < m)
    (h1 : m + σ m ≤ n) (h2 : m + σ m + σ (σ m) > n) :
    LexMin.greedy σ n m = [m, n - m] := by
  rw [greedy_step σ ⟨hm, h1⟩, greedy_stop σ (by omega)]

/-- `lem-nonterminal-lexmin-two-parts`, lines 1337–1354, with the left-hand side corrected
to M(n, m). The computed minimum and the mathematical specification are both given.
Positivity of n follows from `hm` and `h1`. -/
theorem lexmin_two_parts (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m)
    (h1 : m + σ m ≤ n) (h2 : m + σ m + σ (σ m) > n) :
    LexMin.minimum? σ n m = some [m, n - m] ∧ LexMin.IsMinimum σ n m [m, n - m] := by
  have hmn : m ≤ n := by omega
  rw [← greedy_two_parts σ hm h1 h2]
  exact ⟨by rw [← LexMin.run_eq_minimum σ hpos hmono n m hm hmn,
      LexMin.run_eq_greedy σ hpos n m hm hmn],
    LexMin.greedy_minimum σ hpos hmono n m hm hmn⟩

/-- The value of M(m, m) printed on line 1341 is always the singleton. -/
theorem isMinimum_self_iff (σ : Nat → Nat) {m : Nat} (hm : 0 < m) (l : List Nat) :
    LexMin.IsMinimum σ m m l ↔ l = [m] := by
  constructor
  · exact fun h => (bounded_self_iff σ hm l).mp h.1
  · rintro rfl
    exact ⟨bounded_singleton σ hm, fun r hr => Or.inl ((bounded_self_iff σ hm r).mp hr).symm⟩

/-- Erratum witness for line 1341. With σ = 1, n = 2 and m = 1 every hypothesis holds,
but M(1, 1) is [1] and the printed right-hand side is [1, 1]. -/
theorem lexmin_two_parts_printed_false :
    ¬ ∀ σ : Nat → Nat, (∀ x, 0 < x → 0 < σ x) → (∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) →
      ∀ n m, 0 < n → 0 < m → m + σ m ≤ n → m + σ m + σ (σ m) > n →
        LexMin.IsMinimum σ m m [m, n - m] := by
  intro h
  have bad := h (fun _ => 1) (by simp) (by simp) 2 1 (by omega) (by omega) (by simp) (by simp)
  simpa using (isMinimum_self_iff _ (by omega) _).mp bad

/-! ## Nonterminal successor -/

/-- The suffix computation in the proof on lines 1387–1406. -/
theorem greedy_of_nonterminal (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {a z : Nat} (ha : 0 < a) (hz : 0 < z)
    (h : z < σ a + σ (σ a)) :
    LexMin.greedy σ (a + z) (a + 1) =
      if σ (a + 1) ≤ z - 1 then [a + 1, z - 1] else [a + z] := by
  have mono1 := hmono a (a + 1) ha (by omega)
  have mono2 := hmono (σ a) (σ (a + 1)) (hpos a ha) mono1
  have pos := hpos (a + 1) (by omega)
  split
  · rename_i hle
    rw [greedy_two_parts σ (by omega) (by omega) (by omega)]
    congr 2
    omega
  · exact greedy_stop σ (by omega)

/-- `the-nonterminal-lexsucc`, lines 1365–1407, for a composition written as its first
k-2 parts followed by a = a_{k-1} and z = a_k. The bound m on the first part is arbitrary.
The thesis statement is the case m = 1. -/
theorem nonterminal_successor (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m a z : Nat} (front : List Nat)
    (hp : Bounded σ n m (front ++ [a, z])) (hN : IsNonterminal σ (front ++ [a, z])) :
    LexSucc.IsSuccessor σ n m (front ++ [a, z])
      (if σ (a + 1) ≤ z - 1 then front ++ [a + 1, z - 1] else front ++ [a + z]) := by
  have ha := hp.1.2.2.1 a (by simp)
  have hz := hp.1.2.2.1 z (by simp)
  have succ := LexSucc.greedy_successor σ hpos hmono front hp
  rw [greedy_of_nonterminal σ hpos hmono ha hz
    ((isNonterminal_append_pair σ front a z).mp hN)] at succ
  split at succ <;> rename_i h <;> simpa [h] using succ

/-- S(n) is S(n, 1), since all parts are positive. -/
theorem isIRC_iff_bounded_one (σ : Nat → Nat) (n : Nat) (l : List Nat) :
    IsIRC σ n l ↔ Bounded σ n 1 l := by
  constructor
  · intro h
    refine ⟨h, ?_⟩
    cases l with
    | nil => exact (h.1 rfl).elim
    | cons x xs => exact h.2.2.1 x (by simp)
  · exact fun h => h.1

/-- `the-nonterminal-lexsucc` for an arbitrary nonterminal composition of n, as printed on
lines 1366–1376. The case expression is the value of the abstract successor function and
is the least composition of n above p. -/
theorem nonterminal_lexsucc (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n : Nat} {p : List Nat}
    (hp : IsIRC σ n p) (hN : IsNonterminal σ p) :
    ∃ front a z q, p = front ++ [a, z] ∧
      q = (if σ (a + 1) ≤ z - 1 then front ++ [a + 1, z - 1] else front ++ [a + z]) ∧
      LexSucc.successor? σ p = some q ∧ LexSucc.IsSuccessor σ n 1 p q := by
  obtain ⟨front, a, z, rfl⟩ := exists_last_pair hN.1
  have hb := (isIRC_iff_bounded_one σ n _).mp hp
  have succ := nonterminal_successor σ hpos hmono front hb hN
  obtain ⟨s, eq, hs⟩ := LexSucc.successor_exists σ hpos front hb
  refine ⟨front, a, z, _, rfl, rfl, ?_, succ⟩
  rw [LexSucc.isSuccessor_unique succ hs]
  simp [LexSucc.successor?, eq]

/-! ## Counting -/

/-- The terminal members of the ordered enumeration. -/
def terminals (σ : Nat → Nat) (n m : Nat) : List (List Nat) :=
  (ircs σ n m).filter (IsTerminal σ ·)

/-- The nonterminal members of the ordered enumeration. -/
def nonterminals (σ : Nat → Nat) (n m : Nat) : List (List Nat) :=
  (ircs σ n m).filter (IsNonterminal σ ·)

theorem mem_terminals_iff (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) (l : List Nat) :
    l ∈ terminals σ n m ↔ l ∈ terminalSet σ n m := by
  simp [terminals, terminalSet, mem_ircs_iff σ hpos n m hm]

theorem mem_nonterminals_iff (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) (l : List Nat) :
    l ∈ nonterminals σ n m ↔ l ∈ nonterminalSet σ n m := by
  simp [nonterminals, nonterminalSet, mem_ircs_iff σ hpos n m hm]

private theorem ncard_eq_length {S : Set (List Nat)} {L : List (List Nat)}
    (hL : L.Nodup) (h : ∀ l, l ∈ L ↔ l ∈ S) : S.ncard = L.length := by
  have e : S = (L.toFinset : Set (List Nat)) := by
    ext l
    simp [h]
  rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup hL]

/-- The cardinality T(n, m) is the length of the filtered enumeration. -/
theorem T_eq_length (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) : T σ n m = (terminals σ n m).length :=
  ncard_eq_length ((ircs_nodup σ hpos n m hm).filter _) (mem_terminals_iff σ hpos n m hm)

theorem N_eq_length (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) : N σ n m = (nonterminals σ n m).length :=
  ncard_eq_length ((ircs_nodup σ hpos n m hm).filter _) (mem_nonterminals_iff σ hpos n m hm)

/-- Both sets are finite, so `ncard` is their cardinality and never a default value. -/
theorem terminalSet_finite (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) : (terminalSet σ n m).Finite :=
  (terminals σ n m).finite_toSet.subset fun l => (mem_terminals_iff σ hpos n m hm l).mpr

theorem nonterminalSet_finite (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) : (nonterminalSet σ n m).Finite :=
  (nonterminals σ n m).finite_toSet.subset fun l => (mem_nonterminals_iff σ hpos n m hm l).mpr

/-- Every composition is counted once, as terminal or as nonterminal. -/
theorem C_eq_T_add_N (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) : C σ n m = T σ n m + N σ n m := by
  rw [← counter_eq_C σ hpos n m hm, ← length_ircs, T_eq_length σ hpos n m hm,
    N_eq_length σ hpos n m hm, List.length_eq_length_filter_add (IsTerminal σ ·)]
  congr 2
  refine List.filter_congr fun l hl => ?_
  have hne := ((mem_ircs_iff σ hpos n m hm l).mp hl).1.1
  simp [isNonterminal_iff_not_isTerminal σ hne]

/-- Lines 1420–1423. -/
theorem N_eq_C_sub_T (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (n m : Nat) (hm : 0 < m) : N σ n m = C σ n m - T σ n m := by
  have := C_eq_T_add_N σ hpos n m hm
  omega

/-- In the recursive case, prefixing m preserves terminality in both directions. The
singleton tail [n-m] is where the guard is used: [m, n-m] is terminal because
σ m + σ (σ m) ≤ n-m. -/
theorem isTerminal_cons_of_bounded (σ : Nat → Nat) {n m : Nat}
    (hc : m + σ m + σ (σ m) ≤ n) {t : List Nat} (ht : Bounded σ (n - m) (σ m) t) :
    IsTerminal σ (m :: t) ↔ IsTerminal σ t := by
  match t, ht with
  | [], ht => exact (ht.1.1 rfl).elim
  | [y], ht =>
    have hy : y = n - m := by simpa using ht.1.2.1
    have pair : IsTerminal σ [m, y] := (isTerminal_append_pair σ [] m y).mpr (by omega)
    exact iff_of_true pair (Or.inl rfl)
  | _ :: _ :: _, _ => exact isTerminal_cons σ m (by simp)

/-- `the-ntirc`, recursive case, lines 1441–1450. This case needs no monotonicity. -/
theorem T_step (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m : Nat} (hm : 0 < m)
    (hc : m + σ m + σ (σ m) ≤ n) :
    T σ n m = T σ (n - m) (σ m) + T σ n (m + 1) := by
  have hs := hpos m hm
  have enum : ircs σ n m = (ircs σ (n - m) (σ m)).map (m :: ·) ++ ircs σ n (m + 1) := by
    conv_lhs => rw [ircs]
    rw [dite_eq_left (show 0 < m ∧ m < n by omega)]
  rw [T_eq_length σ hpos n m hm, T_eq_length σ hpos (n - m) (σ m) hs,
    T_eq_length σ hpos n (m + 1) (by omega)]
  unfold terminals
  rw [enum, List.filter_append, List.length_append, List.filter_map, List.length_map]
  congr 2
  refine List.filter_congr fun t ht => ?_
  have hb := (mem_ircs_iff σ hpos (n - m) (σ m) hs t).mp ht
  simp [isTerminal_cons_of_bounded σ hc hb]

/-- In the base case [n] is the only terminal composition. A longer one has either two
parts, as in the thesis proof, or at least three, whose first three already exceed n. -/
theorem terminalSet_base (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n)
    (hc : m + σ m + σ (σ m) > n) : terminalSet σ n m = {[n]} := by
  ext l
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨hne, hsum, _, hadj⟩, hhead⟩, hterm⟩
    match l with
    | [] => exact (hne rfl).elim
    | [x] => simpa using hsum
    | x :: y :: rest =>
      exfalso
      have hx : m ≤ x := hhead
      have h1 := hmono m x hm hx
      have h2 := hmono (σ m) (σ x) (hpos m hm) h1
      match rest with
      | [] =>
        have := (isTerminal_append_pair σ [] x y).mp hterm
        simp at hsum
        omega
      | w :: ws =>
        have h3 : σ x ≤ y := hadj.1
        have h4 : σ y ≤ w := hadj.2.1
        have h5 := hmono (σ x) y (hpos x (by omega)) h3
        simp at hsum
        omega
  · rintro rfl
    exact ⟨⟨(bounded_singleton σ (show 0 < n by omega)).1, hmn⟩, Or.inl rfl⟩

/-- `the-ntirc`, base case, lines 1444 and 1450–1463. -/
theorem T_base (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n)
    (hc : m + σ m + σ (σ m) > n) : T σ n m = 1 := by
  rw [T, terminalSet_base σ hpos hmono hm hmn hc, Set.ncard_singleton]

/-- `the-ntirc`, lines 1438–1445, for all positive m ≤ n and nondecreasing σ. -/
theorem T_recurrence (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    T σ n m = if m + σ m + σ (σ m) > n then 1
      else T σ (n - m) (σ m) + T σ n (m + 1) := by
  split
  · rename_i h
    exact T_base σ hpos hmono hm hmn h
  · rename_i h
    exact T_step σ hpos hm (by omega)

/-- The recursive arguments of `T_recurrence` stay in the domain 0 < m ≤ n. -/
theorem T_recurrence_domain (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m : Nat}
    (hm : 0 < m) (hc : m + σ m + σ (σ m) ≤ n) :
    (0 < σ m ∧ σ m ≤ n - m) ∧ (0 < m + 1 ∧ m + 1 ≤ n) := by
  have := hpos m hm
  omega

/-- Boundary witness for lines 1439–1444. At σ = 1, n = 2, m = 1 the base case gives 1
while the recursive sum is 2, so the equation applies only outside the base case. -/
theorem T_step_fails_at_base :
    T (fun _ => 1) 2 1 = 1 ∧ T (fun _ => 1) (2 - 1) 1 + T (fun _ => 1) 2 (1 + 1) = 2 := by
  have base {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (hc : m + 1 + 1 > n) :
      T (fun _ => 1) n m = 1 := T_base _ (by simp) (by simp) hm hmn hc
  rw [base (by omega) (by omega) (by omega), base (by omega) (by omega) (by omega),
    base (by omega) (by omega) (by omega)]
  exact ⟨rfl, rfl⟩

/-- The 15 compositions in `fig-composition-blocks` (a), lines 1277–1291, in order. -/
theorem distinct_twelve : ircs (· + 1) 12 1 =
    [[1, 2, 3, 6], [1, 2, 4, 5], [1, 2, 9], [1, 3, 8], [1, 4, 7], [1, 5, 6], [1, 11],
      [2, 3, 7], [2, 4, 6], [2, 10], [3, 4, 5], [3, 9], [4, 8], [5, 7], [12]] := by
  simp [ircs]

/-- The five terminal compositions in `fig-composition-blocks` (b). -/
theorem distinct_twelve_terminals :
    terminals (· + 1) 12 1 = [[1, 2, 9], [1, 11], [2, 10], [3, 9], [12]] := by
  rw [terminals, distinct_twelve]
  decide

/-- The counts for the figure, stated for the cardinalities of the two sets. -/
theorem distinct_twelve_counts : T (· + 1) 12 1 = 5 ∧ N (· + 1) 12 1 = 10 := by
  rw [T_eq_length _ (by simp) _ _ (by omega), N_eq_length _ (by simp) _ _ (by omega),
    terminals, nonterminals, distinct_twelve]
  decide

/-- Chapter 4's forward reference can be distinguished at the first unequal counts. -/
theorem partitions_three_counts : T id 3 1 = 2 ∧ N id 3 1 = 1 := by
  rw [T_eq_length _ (by simp) _ _ (by omega), N_eq_length _ (by simp) _ _ (by omega)]
  have parts : ircs id 3 1 = [[1, 1, 1], [1, 2], [3]] := by simp [ircs]
  rw [terminals, nonterminals, parts]
  decide

/-- The smallest unrestricted composition is terminal. -/
theorem unrestricted_one_counts : T (fun _ => 1) 1 1 = 1 ∧ N (fun _ => 1) 1 1 = 0 := by
  rw [T_eq_length _ (by simp) _ _ (by omega), N_eq_length _ (by simp) _ _ (by omega)]
  have parts : ircs (fun _ => 1) 1 1 = [[1]] := by simp [ircs]
  rw [terminals, nonterminals, parts]
  decide

theorem terminal_with_two_part_suffix :
    IsTerminal (· + 1) [3, 9] ∧ LexMin.greedy (· + 1) 12 4 = [4, 8] :=
  ⟨by decide, greedy_two_parts _ (by decide) (by decide) (by decide)⟩

end Thesis.Terminal
