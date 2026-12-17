module

public import Thesis.Algorithms.AccelGen
public import Thesis.Algorithms.RuleGenCost

@[expose] public section

/-!
# Line frequencies and read and write counts of AccelGen (Chapter 4)

Source: `thesis/girc/girc.tex`. All counts are taken from the log of an actual run of the
listing in `AccelGen`. Line numbers are listed there.

| Source | Lines | Declarations |
|---|---|---|
| `lem-freq-alg-accel-gen-visit-v` | 1830–1847 | `freq_visit_nonterminal` |
| `lem-freq-alg-accel-gen-k=k-1` | 1861–1873 | `freq_decrement` |
| `lem-freq-alg-accel-gen-k=k+1` | 1875–1883 | `freq_increment` |
| `the-trs-alg-accel-gen` | 1894–1900 | `total_reads` |
| `the-tws-alg-accel-gen` | 1902–1916 | `total_writes` |
| comparison with RuleGen | 1935–1956 | `comparison` |
| σ(x) = 1: half are terminal | 1470–1473 | `half_terminal`, `half_terminal_fails_at_one` |

Errata and gaps.

* Lines 1485–1488 announce that the number of reads is "exactly" T(n, m). The theorem on
  lines 1894–1900, and the listing, give 2T(n, m). `announced_reads_false` is the witness.
* Lines 1840–1842 cite `lem-lexmin-terminal-nonterminal` for the claim that line 23 visits
  only terminal compositions. The claim is true, but the lemma is about M(n, m) on its own.
  The composition visited is an unchanged prefix followed by such a minimum. When the minimum
  is a singleton, terminality also depends on the last part of the prefix. The missing
  invariant is the hypothesis `hT` of `AccelGen.block_run`.
* Line 1691 prints the suffix computed by RuleGen as M(a_{k-1} + a_k, a_{k-1}). The second
  argument should be a_{k-1} + 1, as on lines 994–999. `printed_suffix_is_input` shows that
  the printed value can reproduce the input instead of its successor. The corrected suffix is
  `LexSucc.greedy_successor`.
* Lines 1470–1473 say that exactly half of the compositions are terminal for σ(x) = 1. This
  holds for n ≥ 2 and fails at n = 1, where [1] is the only composition.
* Lines 1885–1916 charge loop writes. The two seed assignments add two indexed writes.

The time measurements on lines 2158–2161 concern a different quantity. The
read saving is 2N(n,m), with zero saving on the diagonal as one example.
`run_exact` identifies the actual line 18 and line 23 visits with the two
filtered reference enumerations.
-/

namespace Thesis.AccelGen

open Thesis.IRC Thesis.Listing Thesis.Terminal

/-- The frequency of every executed line and the read and write totals, for a run which visits
t terminal and nt nonterminal compositions. The equations with `+ 1` on the left avoid
truncated subtraction. Lines 13, 21 and 24 are the ends of loops and execute nothing. -/
structure Frequencies (log : List Op) (t nt : Nat) : Prop where
  initialise : freq log 1 = 1 ∧ freq log 2 = 1 ∧ freq log 3 = 1
  mainTest : freq log 4 = t + 1
  readLast : freq log 5 = t
  decrement : freq log 6 = t
  readPrevious : freq log 7 = t
  descendTest : freq log 8 + 1 = 2 * t
  descendWrite : freq log 9 + 1 = t
  descendAssign : freq log 10 + 1 = t ∧ freq log 11 + 1 = t
  increment : freq log 12 + 1 = t
  setEll : freq log 14 = t
  slideTest : freq log 15 = nt + t
  slideWrite : freq log 16 = nt ∧ freq log 17 = nt
  visitNonterminal : freq log 18 = nt
  slideAssign : freq log 19 = nt ∧ freq log 20 = nt
  finalWrite : freq log 22 = t
  visitTerminal : freq log 23 = t
  reads : reads log = 2 * t
  chargedWrites : chargedWrites log + 1 = 2 * (nt + t)
  writes : writes log = 2 * (nt + t) + 1

/-- Kirchhoff's law for the whole run. Adding the prologue and the last test of line 4 to a
block turns its relations into exact frequencies, once the two visit counts are known. -/
theorem BlockCounts.frequencies {n m t nt : Nat} {ops : List Op} (c : BlockCounts ops)
    (hT : freq ops 23 = t) (hN : freq ops 18 = nt) :
    Frequencies (prologue n m ++ ops ++ [Op.test 4 false]) t nt := by
  have down : freq ops 6 + 1 = t := c.iterations.trans hT
  have up : freq ops 12 + 1 = t := by rw [c.cursor, down]
  have w9 : freq ops 9 + 1 = t := by rw [c.inner.1, up]
  have w16 : freq ops 16 = nt := c.slideBody.1.trans hN
  have w17 : freq ops 17 = nt := c.slideBody.2.1.trans hN
  have w22 : freq ops 22 = t := c.final.2.trans hT
  have charged : chargedWrites ops + 1 = 2 * (nt + t) := by rw [c.writes]; omega
  exact {
    initialise := by simp [prologue, Op.line, c.initialise]
    mainTest := by simp [prologue, Op.line, c.head]; omega
    readLast := by simp [prologue, Op.line, c.head]; omega
    decrement := by simp [prologue, Op.line]; omega
    readPrevious := by simp [prologue, Op.line, c.head]; omega
    descendTest := by simp [prologue, Op.line, c.innerTest]; omega
    descendWrite := by simp [prologue, Op.line]; omega
    descendAssign := by simp [prologue, Op.line, c.inner]; omega
    increment := by simp [prologue, Op.line]; omega
    setEll := by simp [prologue, Op.line, c.final]; omega
    slideTest := by simp [prologue, Op.line, c.slideTest]; omega
    slideWrite := by simp [prologue, Op.line]; omega
    visitNonterminal := by simp [prologue, Op.line]; omega
    slideAssign := by simp [prologue, Op.line, c.slideBody]; omega
    finalWrite := by simp [prologue, Op.line]; omega
    visitTerminal := by simp [prologue, Op.line]; omega
    reads := by simp [prologue, Op.isRead, c.reads, c.head]; omega
    chargedWrites := by simp [prologue, Op.line, Op.isWrite]; omega
    writes := by simp [prologue, Op.isWrite, c.raw]; omega }

/-- Correctness and the complete cost table for one and the same run. -/
theorem run_frequencies (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n)
    (cells : Array Nat) (hsize : max 2 n ≤ cells.size) :
    ∃ final, run σ n m cells = some final ∧ outputs final.log = ircs σ n m ∧
      Frequencies final.log (T σ n m) (N σ n m) := by
  obtain ⟨spare, ops, eq, _, vis, cnt⟩ := run_block σ hpos hmono hm hmn cells hsize
  have hN : freq ops 18 = N σ n m := by
    rw [vis.freq_nonterminal, vis.nonterminal, N_eq_length σ hpos n m hm, nonterminals]
  have hT : freq ops 23 = T σ n m := by
    rw [vis.freq_terminal, vis.terminal, T_eq_length σ hpos n m hm, terminals]
  refine ⟨_, eq, ?_, ?_⟩
  · rw [← vis.all]; simp [Memory.log, prologue, outputs]
  · rw [Memory.log, List.reverse_reverse]
    exact cnt.frequencies hT hN

section
variable (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
  (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n)
  (cells : Array Nat) (hsize : max 2 n ≤ cells.size)
include hpos hmono hm hmn hsize

/-- `lem-freq-alg-accel-gen-visit-v`, lines 1830–1847. Line 18 is the visit in the inner
loop. -/
theorem freq_visit_nonterminal :
    ∃ final, run σ n m cells = some final ∧ freq final.log 18 = N σ n m := by
  obtain ⟨final, eq, _, f⟩ := run_frequencies σ hpos hmono hm hmn cells hsize
  exact ⟨final, eq, f.visitNonterminal⟩

/-- `lem-freq-alg-accel-gen-k=k-1`, lines 1861–1873. Line 6 is `k ← k - 1`. -/
theorem freq_decrement :
    ∃ final, run σ n m cells = some final ∧ freq final.log 6 = T σ n m := by
  obtain ⟨final, eq, _, f⟩ := run_frequencies σ hpos hmono hm hmn cells hsize
  exact ⟨final, eq, f.decrement⟩

/-- `lem-freq-alg-accel-gen-k=k+1`, lines 1875–1883. Line 12 is `k ← k + 1`. -/
theorem freq_increment :
    ∃ final, run σ n m cells = some final ∧ freq final.log 12 = T σ n m - 1 := by
  obtain ⟨final, eq, _, f⟩ := run_frequencies σ hpos hmono hm hmn cells hsize
  exact ⟨final, eq, by have := f.increment; omega⟩

/-- `the-trs-alg-accel-gen`, lines 1894–1900. -/
theorem total_reads :
    ∃ final, run σ n m cells = some final ∧ reads final.log = 2 * T σ n m := by
  obtain ⟨final, eq, _, f⟩ := run_frequencies σ hpos hmono hm hmn cells hsize
  exact ⟨final, eq, f.reads⟩

/-- `the-tws-alg-accel-gen`, lines 1902–1916, excluding initialisation. The second count
includes the two writes on lines 2 and 3. -/
theorem total_writes :
    ∃ final, run σ n m cells = some final ∧ chargedWrites final.log = 2 * C σ n m - 1 ∧
      writes final.log = 2 * C σ n m + 1 := by
  obtain ⟨final, eq, _, f⟩ := run_frequencies σ hpos hmono hm hmn cells hsize
  have c := C_eq_T_add_N σ hpos n m hm
  exact ⟨final, eq, by have := f.chargedWrites; omega, by have := f.writes; omega⟩

/-- Lines 1935–1956. Compare the accelerated trace with the verified fixed-buffer
RuleGen log from its seed. AccelGen saves exactly two reads per nonterminal
composition. Both traces visit the same compositions and have equal charged writes. -/
theorem comparison :
    ∃ accel rule, run σ n m cells = some accel ∧
      RuleGen.logRun σ n m (C σ n m - 1) = some rule ∧
      outputs accel.log = rule.map RuleGen.Iteration.visited ∧
      chargedWrites accel.log = RuleGen.loopWrites (RuleGen.operations rule) ∧
      (RuleGen.operations rule).count .read = reads accel.log + 2 * N σ n m := by
  obtain ⟨accel, e1, v1, f1⟩ := run_frequencies σ hpos hmono hm hmn cells hsize
  obtain ⟨rule, e2, v2, _, _, _, rr, rw', _⟩ := RuleGen.exact_cost σ hpos hmono hm hmn
  have c := C_eq_T_add_N σ hpos n m hm
  refine ⟨accel, rule, e1, e2, v1.trans v2.symm, ?_, ?_⟩
  · have := f1.chargedWrites
    omega
  · have := f1.reads
    omega

end

/-! ## Claims in the surrounding prose -/

/-- When n = m the only composition is [n], so AccelGen saves nothing. -/
theorem no_saving_on_diagonal (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n : Nat} (hn : 0 < n) : N σ n n = 0 := by
  have h := hpos n hn
  rw [N_eq_C_sub_T σ hpos n n hn, C_diagonal σ n hn,
    T_base σ hpos hmono hn (Nat.le_refl n) (by omega)]

/-- Erratum witness for lines 1485–1488. The number of reads is not T(n, m), even for
n = m = 1 and σ(x) = 1, where the run makes two reads and T(1, 1) = 1. -/
theorem announced_reads_false :
    ¬ ∀ σ : Nat → Nat, (∀ x, 0 < x → 0 < σ x) → (∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) →
      ∀ n m, 0 < m → m ≤ n → ∀ cells : Array Nat, max 2 n ≤ cells.size →
        ∀ final, run σ n m cells = some final → reads final.log = T σ n m := by
  intro h
  obtain ⟨final, eq, r⟩ := total_reads (fun _ => 1) (by simp) (by simp) (n := 1) (m := 1)
    (by omega) (by omega) #[0, 0] (by simp)
  have bad := h (fun _ => 1) (by simp) (by simp) 1 1 (by omega) (by omega) #[0, 0] (by simp)
    final eq
  have one : T (fun _ => 1) 1 1 = 1 :=
    T_base _ (by simp) (by simp) (by omega) (by omega) (by omega)
  omega

/-- Erratum witness for line 1691. With σ(x) = 1 and the input [1, 1], the printed suffix
M(1 + 1, 1) is the input itself. The corrected suffix M(1 + 1, 1 + 1) is [2]. -/
theorem printed_suffix_is_input :
    LexMin.IsMinimum (fun _ => 1) (1 + 1) 1 [1, 1] ∧
      LexMin.IsMinimum (fun _ => 1) (1 + 1) (1 + 1) [2] :=
  ⟨(lexmin_two_parts (fun _ => 1) (by simp) (by simp) (n := 2) (m := 1) (by omega) (by simp)
    (by simp)).2, (isMinimum_self_iff _ (by omega) _).mpr rfl⟩

/-- Lines 1470–1473 for a general first-part bound. With σ(x) = 1, exactly half of the
compositions in S(n, m) are terminal whenever m < n. -/
theorem half_terminal (n m : Nat) (hm : 0 < m) (hmn : m < n) :
    2 * T (fun _ => 1) n m = C (fun _ => 1) n m := by
  rw [C_two_term _ (by simp) n m hm hmn]
  by_cases h : m + 1 < n
  · rw [T_step _ (by simp) hm (by omega), ← half_terminal (n - m) 1 (by omega) (by omega),
      ← half_terminal n (m + 1) (by omega) h]
    omega
  · obtain rfl : n = m + 1 := by omega
    rw [T_base _ (by simp) (by simp) hm (by omega) (by omega), show m + 1 - m = 1 by omega,
      C_diagonal _ 1 (by omega), C_diagonal _ (m + 1) (by omega)]
termination_by (n, n - m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-- The hypothesis m < n is needed. For n = 1 the single composition [1] is terminal. -/
theorem half_terminal_fails_at_one :
    T (fun _ => 1) 1 1 = 1 ∧ C (fun _ => 1) 1 1 = 1 :=
  ⟨T_base _ (by simp) (by simp) (by omega) (by omega) (by omega), C_diagonal _ 1 (by omega)⟩

end Thesis.AccelGen
