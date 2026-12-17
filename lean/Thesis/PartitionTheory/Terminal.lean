module

public import Thesis.PartitionTheory.Basic
public import Thesis.PartitionTheory.Floor
public import Thesis.Generation.Terminal

@[expose] public section

/-!
# Terminal and nonterminal ascending compositions (Chapter 5)

Source: `thesis/gap/gap.tex`, lines 1895–2250. The Chapter 4 recurrence is used at σ = id.

| Source | Declarations |
|---|---|
| `def-terminal-ascending-compositions` | `IsTerminal`, `terminalFrom`, `TFrom` |
| `def-nonterminal-ascending-compositions` | `IsNonterminal`, `nonterminalFrom`, `NFrom` |
| `the-nac-iter` | `nac_iter` |
| `eqn-ntac` | `TFrom_step`, `TFrom_base` |
| `the-ntac-iter` | `ntac_iter` |
| `lem-ascending-tail-ones` | `ascending_tail_ones`, `ascending_tail_ones_iff` |
| `the-ntac` | `ntac`, `ntac_sub`, `ntac_iff` |
| `cor-ntac` | `cor_ntac` |
| `cor-nnac` | `cor_nnac` |

Errata. The numbered theorems, lemmas and corollaries in this section hold as stated.

* Lines 2109–2111 state A(n-x, x) = 1 for ⌊n/3⌋ < x < n. At n = 3, x = 2 the value is
  A(1, 2) = 0 (`printed_one_range_false`). The correct range is ⌊n/3⌋ < x ≤ ⌊n/2⌋
  (`AFrom_sub_eq_one`).
* Lines 2131–2134 and 2141–2147 evaluate both sides of `eqn-ascending-tail-ones` as
  ⌊n/2⌋ - ⌊n/3⌋ - 1. At n = 4 the sum is 1 and the printed value is 0
  (`printed_tail_value_false`). Both sides equal ⌊n/2⌋ - ⌊n/3⌋
  (`tail_left`, `tail_right`), so the lemma still follows.
* Lines 2176–2177 assume the inductive hypothesis for 3 < n' < n. The step at n = 4
  uses n' = 3.
* Lines 2196–2208 join two pairs of ranges. Joining either pair separately
  needs a side condition, as `separate_join_false` shows at n = 8, m = 4.
  In the displayed difference the surplus terms cancel. The proof of `ntac`
  instead treats 3m > n separately through `AFrom_of_lt_three_mul`.
* Line 2209 cites the terminal recurrence where `eqn-nac-iter` is used, and the proof of
  `the-ntac-iter` cites itself instead of the Chapter 4 recurrence.
-/

namespace Thesis.PartitionTheory

open Thesis.IRC

/-! ## Definitions -/

/-- `def-terminal-ascending-compositions`: k = 1 or 2a_{k-1} ≤ a_k. -/
def IsTerminal (l : List Nat) : Prop :=
  l.length = 1 ∨ ∃ _ : 2 ≤ l.length, 2 * l[l.length - 2] ≤ l[l.length - 1]

/-- `def-nonterminal-ascending-compositions`: k > 1 and 2a_{k-1} > a_k. -/
def IsNonterminal (l : List Nat) : Prop :=
  ∃ _ : 1 < l.length, 2 * l[l.length - 2] > l[l.length - 1]

theorem isTerminal_iff (l : List Nat) : IsTerminal l ↔ Terminal.IsTerminal id l := by
  simp only [IsTerminal, Terminal.IsTerminal, id, Nat.two_mul]

theorem isNonterminal_iff (l : List Nat) : IsNonterminal l ↔ Terminal.IsNonterminal id l := by
  simp only [IsNonterminal, Terminal.IsNonterminal, id, Nat.two_mul]
  rfl

/-- The terminal compositions in S(n, m). -/
def terminalFrom (n m : Nat) : Set (List Nat) := {l | l ∈ ascendingFrom n m ∧ IsTerminal l}

/-- The nonterminal compositions in S(n, m). -/
def nonterminalFrom (n m : Nat) : Set (List Nat) :=
  {l | l ∈ ascendingFrom n m ∧ IsNonterminal l}

/-- The number of terminal compositions in S(n, m). -/
noncomputable def TFrom (n m : Nat) : Nat := (terminalFrom n m).ncard

/-- The number of nonterminal compositions in S(n, m). -/
noncomputable def NFrom (n m : Nat) : Nat := (nonterminalFrom n m).ncard

theorem terminalFrom_eq (n m : Nat) : terminalFrom n m = Terminal.terminalSet id n m := by
  ext l
  exact and_congr (mem_ascendingFrom_iff n m l) (isTerminal_iff l)

theorem nonterminalFrom_eq (n m : Nat) :
    nonterminalFrom n m = Terminal.nonterminalSet id n m := by
  ext l
  exact and_congr (mem_ascendingFrom_iff n m l) (isNonterminal_iff l)

theorem TFrom_eq_T (n m : Nat) : TFrom n m = Terminal.T id n m := by
  rw [TFrom, terminalFrom_eq, Terminal.T]

theorem NFrom_eq_N (n m : Nat) : NFrom n m = Terminal.N id n m := by
  rw [NFrom, nonterminalFrom_eq, Terminal.N]

/-- Every ascending composition is counted once, as terminal or nonterminal. -/
theorem AFrom_eq_add (n : Nat) {m : Nat} (hm : 0 < m) : AFrom n m = TFrom n m + NFrom n m := by
  rw [AFrom_eq_C n hm, TFrom_eq_T, NFrom_eq_N, Terminal.C_eq_T_add_N id (fun _ h => h) n m hm]

/-! ## Iterated recurrences -/

private theorem sum_Icc_head {a b : Nat} (h : a ≤ b) (f : Nat → Nat) :
    ∑ x ∈ Finset.Icc a b, f x = f a + ∑ x ∈ Finset.Icc (a + 1) b, f x := by
  have e (c : Nat) : Finset.Icc c b = Finset.Ico c (b + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [e, e, Finset.sum_eq_sum_Ico_succ_bot (by omega)]

theorem AFrom_step {n m : Nat} (hm : 0 < m) (hmn : m < n) :
    AFrom n m = AFrom (n - m) m + AFrom n (m + 1) := by
  rw [AFrom_eq_C n hm, AFrom_eq_C (n - m) hm, AFrom_eq_C n (Nat.succ_pos m)]
  exact C_two_term id (fun _ h => h) n m hm hmn

theorem AFrom_self {n : Nat} (hn : 0 < n) : AFrom n n = 1 := by
  rw [AFrom_eq_C n hn, C_diagonal id n hn]

theorem AFrom_above {n m : Nat} (h : n < m) : AFrom n m = 0 := by
  rw [AFrom_eq_C n (by omega), C_above id n m h]

/-- Lines 2124–2126: the summation in `nac_iter` is empty. The bound m ≤ n is needed. -/
theorem AFrom_eq_one {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (h : n < 2 * m) :
    AFrom n m = 1 := by
  have e : ascendingFrom n m = {[n]} := by
    ext l
    rw [mem_ascendingFrom_iff, Set.mem_singleton_iff]
    exact only_singleton id (fun _ _ _ h => h) hm hmn (by simp only [id]; omega) l
  rw [AFrom, e, Set.ncard_singleton]

/-- `the-nac-iter` -/
theorem nac_iter {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    AFrom n m = 1 + ∑ x ∈ Finset.Icc m (n / 2), AFrom (n - x) x := by
  by_cases h : 2 * m ≤ n
  · rw [AFrom_step hm (by omega), nac_iter (show 0 < m + 1 by omega) (by omega),
      sum_Icc_head ((mul_le_iff_le_div (by decide) m n).mp h)]
    omega
  · rw [AFrom_eq_one hm hmn (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty,
      Nat.add_zero]
termination_by n - m
decreasing_by omega

/-- The base case of `eqn-ntac`. -/
theorem TFrom_base {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (h : n < 3 * m) :
    TFrom n m = 1 := by
  rw [TFrom_eq_T]
  exact Terminal.T_base id (fun _ h => h) (fun _ _ _ h => h) hm hmn (by simp only [id]; omega)

/-- The recursive case of `eqn-ntac`. -/
theorem TFrom_step {n m : Nat} (hm : 0 < m) (h : 3 * m ≤ n) :
    TFrom n m = TFrom (n - m) m + TFrom n (m + 1) := by
  rw [TFrom_eq_T, TFrom_eq_T, TFrom_eq_T]
  exact Terminal.T_step id (fun _ h => h) hm (by simp only [id]; omega)

/-- `the-ntac-iter` -/
theorem ntac_iter {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    TFrom n m = 1 + ∑ x ∈ Finset.Icc m (n / 3), TFrom (n - x) x := by
  by_cases h : 3 * m ≤ n
  · rw [TFrom_step hm h, ntac_iter (show 0 < m + 1 by omega) (by omega),
      sum_Icc_head ((mul_le_iff_le_div (by decide) m n).mp h)]
    omega
  · rw [TFrom_base hm hmn (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty,
      Nat.add_zero]
termination_by n - m
decreasing_by omega

/-! ## The tails of the recurrences -/

/-- Lines 2109–2111 with the range on which the claim holds. -/
theorem AFrom_sub_eq_one {n x : Nat} (h : n / 3 < x) (hx : x ≤ n / 2) : AFrom (n - x) x = 1 :=
  AFrom_eq_one (by omega) (by omega) (by omega)

/-- The range x < n printed on line 2110 is too large: A(1, 2) = 0. -/
theorem printed_one_range_false :
    ¬ ∀ n x : Nat, 0 < n → 0 < x → n / 3 < x → x < n → AFrom (n - x) x = 1 := by
  intro h
  have bad := h 3 2 (by decide) (by decide) (by decide) (by decide)
  rw [AFrom_above (by decide)] at bad
  exact absurd bad (by decide)

/-- The left-hand side of `eqn-ascending-tail-ones` has ⌊n/2⌋ - ⌊n/3⌋ terms, all equal to 1.
The printed value on line 2133 is one smaller. -/
theorem tail_left (n : Nat) :
    ∑ x ∈ Finset.Icc (n / 3 + 1) (n / 2), AFrom (n - x) x = n / 2 - n / 3 := by
  rw [Finset.sum_congr rfl fun x hx =>
    AFrom_sub_eq_one (by have := Finset.mem_Icc.mp hx; omega) (Finset.mem_Icc.mp hx).2]
  simp

/-- The sum on the right-hand side of `eqn-ascending-tail-ones`. -/
theorem tail_right (n : Nat) :
    ∑ x ∈ Finset.Icc (n / 3 + 1) ((n - 2) / 2), AFrom (n - 2 - x) x = (n - 2) / 2 - n / 3 := by
  rw [Finset.sum_congr rfl fun x hx => by
    have := Finset.mem_Icc.mp hx
    exact AFrom_eq_one (n := n - 2 - x) (m := x) (by omega) (by omega) (by omega)]
  simp

/-- Counterexample to the intermediate value on line 2133. At n = 4 the sum has the single
term A(2, 2) = 1, and ⌊4/2⌋ - ⌊4/3⌋ - 1 = 0. -/
theorem printed_tail_value_false :
    ¬ ∀ n : Nat, 3 < n →
      ((∑ x ∈ Finset.Icc (n / 3 + 1) (n / 2), AFrom (n - x) x : Nat) : Int) =
        (n / 2 : Nat) - (n / 3 : Nat) - 1 := by
  intro h
  have bad := h 4 (by decide)
  rw [tail_left] at bad
  exact absurd bad (by decide)

/-- `lem-ascending-tail-ones` -/
theorem ascending_tail_ones {n : Nat} (hn : 3 < n) :
    ∑ x ∈ Finset.Icc (n / 3 + 1) (n / 2), AFrom (n - x) x =
      1 + ∑ x ∈ Finset.Icc (n / 3 + 1) ((n - 2) / 2), AFrom (n - 2 - x) x := by
  rw [tail_left, tail_right]
  omega

/-- Among positive n the lemma fails exactly at 1 and 3. This is why n = 3 is a separate
base case for `the-ntac`. -/
theorem ascending_tail_ones_iff {n : Nat} (hn : 0 < n) :
    (∑ x ∈ Finset.Icc (n / 3 + 1) (n / 2), AFrom (n - x) x =
      1 + ∑ x ∈ Finset.Icc (n / 3 + 1) ((n - 2) / 2), AFrom (n - 2 - x) x) ↔
        n ≠ 1 ∧ n ≠ 3 := by
  rw [tail_left, tail_right]
  omega

/-- Above n/3 the count is linear. -/
theorem AFrom_of_lt_three_mul {n m : Nat} (hmn : m ≤ n) (h : n < 3 * m) :
    AFrom n m = 1 + (n / 2 + 1 - m) := by
  rw [nac_iter (by omega) hmn, Finset.sum_congr rfl fun x hx =>
    AFrom_sub_eq_one (by have := Finset.mem_Icc.mp hx; omega) (Finset.mem_Icc.mp hx).2]
  simp

/-- Joining the first pair of ranges separately on lines 2196–2208 fails for m > ⌊n/3⌋ + 1. At n = 8 and
m = 4 the two ranges contribute A(5, 3) + A(4, 4) = 2, while the joined range gives 1. -/
theorem separate_join_false :
    ¬ ∀ n m : Nat, 3 ≤ n → 0 < m → m ≤ n / 2 →
      ∑ x ∈ Finset.Icc m (n / 3), AFrom (n - x) x +
        ∑ x ∈ Finset.Icc (n / 3 + 1) (n / 2), AFrom (n - x) x =
          ∑ x ∈ Finset.Icc m (n / 2), AFrom (n - x) x := by
  intro h
  have bad := h 8 4 (by decide) (by decide) (by decide)
  rw [tail_left, Finset.Icc_eq_empty (by decide), Finset.sum_empty,
    show 8 / 2 = 4 from rfl, Finset.Icc_self, Finset.sum_singleton,
    AFrom_self (by decide)] at bad
  exact absurd bad (by decide)

/-! ## The number of terminal compositions -/

/-- `the-ntac`, without subtraction. -/
theorem ntac {n m : Nat} (hn : 3 ≤ n) (hm : 0 < m) (h : m ≤ n / 2) :
    TFrom n m + AFrom (n - 2) m = AFrom n m := by
  by_cases h3 : 3 * m ≤ n
  · by_cases hn3 : n = 3
    · obtain rfl : m = 1 := by omega
      subst hn3
      rw [TFrom_step (by decide) (by decide), TFrom_base (by decide) (by decide) (by decide),
        TFrom_base (by decide) (by decide) (by decide), AFrom_self (by decide),
        AFrom_step (by decide) (by decide), AFrom_of_lt_three_mul (by decide) (by decide),
        AFrom_eq_one (by decide) (by decide) (by decide)]
    · have first := ntac (n := n - m) (m := m) (by omega) hm (by omega)
      have second := ntac (n := n) (m := m + 1) hn (by omega) (by omega)
      rw [TFrom_step hm h3, AFrom_step hm (show m < n by omega),
        AFrom_step hm (show m < n - 2 by omega), show n - 2 - m = n - m - 2 by omega]
      omega
  · rw [TFrom_base hm (by omega) (by omega), AFrom_of_lt_three_mul (by omega) (by omega),
      AFrom_of_lt_three_mul (by omega) (by omega)]
    omega
termination_by (n, n - m)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

/-- `the-ntac` as printed. -/
theorem ntac_sub {n m : Nat} (hn : 3 ≤ n) (hm : 0 < m) (h : m ≤ n / 2) :
    (TFrom n m : Int) = AFrom n m - AFrom (n - 2) m := by
  have := ntac hn hm h
  omega

/-- The exact range of first parts for `the-ntac`. The printed bound m ≤ ⌊n/2⌋ omits only
m = n - 1 and m = n, where S(n-2, m) is empty. -/
theorem ntac_iff {n m : Nat} (hn : 3 ≤ n) (hm : 0 < m) (hmn : m ≤ n) :
    (TFrom n m : Int) = AFrom n m - AFrom (n - 2) m ↔ m ≤ n / 2 ∨ n - 2 < m := by
  by_cases h : m ≤ n / 2
  · exact iff_of_true (ntac_sub hn hm h) (Or.inl h)
  · rw [TFrom_base hm hmn (by omega), AFrom_eq_one hm hmn (by omega)]
    by_cases h2 : n - 2 < m
    · rw [AFrom_above h2]
      exact iff_of_true (by decide) (Or.inr h2)
    · rw [AFrom_eq_one hm (by omega) (by omega)]
      exact iff_of_false (by decide) (by omega)

private theorem partitionCount_sub_two {n : Nat} (hn : 2 ≤ n) :
    partitionCount ((n : Int) - 2) = partitionCount ((n - 2 : Nat) : Int) := by
  congr 1
  omega

theorem AFrom_one_one : AFrom 1 1 = 1 := AFrom_self (by decide)

theorem AFrom_two_one : AFrom 2 1 = 2 := by
  rw [AFrom_step (by decide) (by decide), AFrom_one_one, AFrom_self (by decide)]

/-- `cor-ntac` for every positive n, with p(0) = 1 and p(-1) = 0. The subtraction in the
argument of p is taken in the integers. -/
theorem cor_ntac {n : Nat} (hn : 0 < n) :
    (TFrom n 1 : Int) = partitionCount n - partitionCount ((n : Int) - 2) := by
  rw [← AFrom_one_eq_partitionCount hn]
  by_cases h : 3 ≤ n
  · rw [partitionCount_sub_two (by omega), ← AFrom_one_eq_partitionCount (by omega)]
    exact ntac_sub h (by decide) (by omega)
  · rw [TFrom_base (by decide) hn (by omega)]
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · rw [AFrom_one_one]
      rfl
    · rw [AFrom_two_one, show (((2 : Nat) : Int) - 2) = 0 from rfl, A_zero.2]
      rfl

/-- `cor-nnac` -/
theorem cor_nnac {n : Nat} (hn : 0 < n) : NFrom n 1 = partitionCount ((n : Int) - 2) := by
  have h := cor_ntac hn
  have total := AFrom_eq_add n (m := 1) (by decide)
  rw [AFrom_one_eq_partitionCount hn] at total
  omega

end Thesis.PartitionTheory
