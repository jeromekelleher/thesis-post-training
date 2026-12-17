module

public import Thesis.Algorithms.ListingMachine
public import Thesis.Generation.Terminal

@[expose] public section

/-!
# LexMin′ (Chapter 4)

Source: `thesis/girc/girc.tex`.

| Source | Lines | Declarations |
|---|---|---|
| `alg-lexmin'` | 1552–1575 | `descend`, `listing`, `run` |
| `the-alg-lexmin'-correctness` | 1577–1646 | `run_exact`, `correct` |
| `lem-lexmin-terminal-nonterminal` | 1656–1679 | `return_line` |

Listing line numbers: 1 `k ← 1`, 2 `x ← m`, 3 `y ← n - m`, 4 while test, 5 `a_k ← x`,
6 `x ← σ(x)`, 7 `y ← y - x`, 8 `k ← k + 1`, 9 end while, 10 if test, 11 `a_k ← x`,
12 `a_{k+1} ← y`, 13 return, 14 end if, 15 `a_k ← x + y`, 16 return.
-/

namespace Thesis.LexMinPrime

open Thesis.IRC Thesis.Listing Thesis.Terminal

/-- The loop on lines 4–9. The result holds the final values of x, y and k. -/
def descend (σ : Nat → Nat) (x y k : Nat) : Machine (Nat × Nat × Nat) := do
  if ← test 4 (σ x + σ (σ x) ≤ y) then
    writeCell 5 k x
    let x ← assign 6 (σ x)
    let y ← assign 7 (← minus y x)
    let k ← assign 8 (k + 1)
    descend σ x y k
  else return (x, y, k)
partial_fixpoint

/-- The listing. The result is the line of the executed return statement and the
returned sequence. -/
def listing (σ : Nat → Nat) (n m : Nat) : Machine (Nat × List Nat) := do
  let k ← assign 1 1
  let x ← assign 2 m
  let y ← assign 3 (← minus n m)
  let (x, y, k) ← descend σ x y k
  if ← test 10 (σ x ≤ y) then
    writeCell 11 k x
    writeCell 12 (k + 1) y
    return (13, ← output 13 (k + 1))
  writeCell 15 k (x + y)
  return (16, ← output 16 k)

/-- Run the listing on an array with arbitrary initial contents. -/
def run (σ : Nat → Nat) (n m : Nat) (cells : Array Nat) : Option ((Nat × List Nat) × Memory) :=
  listing σ n m ⟨cells, []⟩

/-- The statements after the initialisation. -/
def body (σ : Nat → Nat) (x y k : Nat) : Machine (Nat × List Nat) := do
  let (x, y, k) ← descend σ x y k
  if ← test 10 (σ x ≤ y) then
    writeCell 11 k x
    writeCell 12 (k + 1) y
    return (13, ← output 13 (k + 1))
  writeCell 15 k (x + y)
  return (16, ← output 16 k)

/-- A block of the recurrence whose minimum is the singleton. -/
theorem greedy_stop (σ : Nat → Nat) {x y : Nat} (h : y < σ x) :
    LexMin.greedy σ (x + y) x = [x + y] := by
  rw [LexMin.greedy, dite_eq_right (by omega)]

/-- A block whose minimum starts with x. -/
theorem greedy_push (σ : Nat → Nat) {x y : Nat} (hx : 0 < x) (h : σ x ≤ y) :
    LexMin.greedy σ (x + y) x = x :: LexMin.greedy σ y (σ x) := by
  conv_lhs => rw [LexMin.greedy]
  rw [dite_eq_left (by omega), show x + y - x = y by omega]

/-- The main invariant. The parts already written are `front`, the cursor is the next cell and
x + y is the remaining total. Room for x + y further cells suffices, and the old contents of
those cells are irrelevant. The hypothesis `hT` holds trivially at the start, where `front` is
empty, and afterwards restates the loop condition which was last true. -/
theorem body_run (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (y : Nat) :
    ∀ (x : Nat) (front spare : List Nat) (log : List Op), 0 < x → x + y ≤ spare.length →
      IsTerminal σ (front ++ [x + y]) →
      ∃ line spare' ops,
        body σ x y (front.length + 1) ⟨(front ++ spare).toArray, log⟩ =
          some ((line, front ++ LexMin.greedy σ (x + y) x),
            ⟨(front ++ LexMin.greedy σ (x + y) x ++ spare').toArray, ops.reverse ++ log⟩) ∧
        (LexMin.greedy σ (x + y) x ++ spare').length = spare.length ∧
        (line = 13 ∧ IsNonterminal σ (front ++ LexMin.greedy σ (x + y) x) ∨
          line = 16 ∧ IsTerminal σ (front ++ LexMin.greedy σ (x + y) x)) ∧
        reads ops = 0 ∧ writes ops = (LexMin.greedy σ (x + y) x).length := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x front spare log hx hroom hT
    have hs := hpos x hx
    obtain ⟨c, spare, rfl⟩ : ∃ c rest, spare = c :: rest :=
      List.exists_cons_of_length_pos (by omega)
    simp only [List.length_cons] at hroom
    by_cases h : σ x + σ (σ x) ≤ y
    · have hss := hpos (σ x) hs
      have total : σ x + (y - σ x) = y := by omega
      have hT' : IsTerminal σ ((front ++ [x]) ++ [σ x + (y - σ x)]) := by
        rw [total, List.append_assoc]
        exact (isTerminal_append_pair σ front x y).mpr h
      obtain ⟨line, spare', ops, run, len, kind, hr, hw⟩ := ih (y - σ x) (by omega) (σ x)
        (front ++ [x]) spare
        (.assign 8 :: .assign 7 :: .assign 6 :: .write 5 (front.length + 1) x ::
          .test 4 true :: log) hs (by omega) hT'
      rw [total] at run len kind hw
      rw [greedy_push σ hx (by omega)]
      refine ⟨line, spare', .test 4 true :: .write 5 (front.length + 1) x :: .assign 6 ::
        .assign 7 :: .assign 8 :: ops, ?_, by simpa using len, by simpa using kind,
        by simp [hr, Op.isRead], by simp [hw, Op.isWrite]⟩
      rw [body, descend]
      rw [body] at run
      simp [h, write_at, minus_run (show σ x ≤ y by omega)]
      simpa using run
    · by_cases h1 : σ x ≤ y
      · obtain ⟨d, spare, rfl⟩ : ∃ d rest, spare = d :: rest :=
          List.exists_cons_of_length_pos (by omega)
        rw [greedy_push σ hx h1, LexMin.greedy, dite_eq_right (by omega)]
        refine ⟨13, spare, [.test 4 false, .test 10 true, .write 11 (front.length + 1) x,
          .write 12 (front.length + 2) y, .output 13 (front ++ [x, y])], ?_, by simp,
          Or.inl ⟨rfl, (isNonterminal_append_pair σ front x y).mpr (by omega)⟩, rfl, rfl⟩
        have w2 := write_at 12 y d (front ++ [x]) spare
        have out := output_at 13 (front ++ [x, y]) spare
        simp at w2 out
        rw [body, descend]
        simp [h, h1, write_at, w2, out]
      · rw [greedy_stop σ (by omega)]
        refine ⟨16, spare, [.test 4 false, .test 10 false, .write 15 (front.length + 1) (x + y),
          .output 16 (front ++ [x + y])], ?_, by simp, Or.inr ⟨rfl, hT⟩, rfl, rfl⟩
        have out := output_at 16 (front ++ [x + y]) spare
        simp at out
        rw [body, descend]
        simp [h, h1, write_at, out]

/-- Termination, the returned value, the return line and the cost of LexMin′, on every
positive m ≤ n. Any array with at least n cells will do. This statement needs no
monotonicity. The recurrence is the greedy one, which `correct` identifies with M(n, m). -/
theorem run_exact (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m : Nat}
    (hm : 0 < m) (hmn : m ≤ n) (cells : Array Nat) (hsize : n ≤ cells.size) :
    ∃ line final, run σ n m cells = some ((line, LexMin.greedy σ n m), final) ∧
      final.cells.size = cells.size ∧
      (line = 13 ∧ IsNonterminal σ (LexMin.greedy σ n m) ∨
        line = 16 ∧ IsTerminal σ (LexMin.greedy σ n m)) ∧
      reads final.log = 0 ∧ writes final.log = (LexMin.greedy σ n m).length := by
  have total : m + (n - m) = n := by omega
  obtain ⟨line, spare, ops, eq, len, kind, hr, hw⟩ := body_run σ hpos (n - m) m []
    cells.toList [.assign 3, .assign 2, .assign 1] hm (by simpa [total] using hsize)
    (Or.inl rfl)
  rw [total] at eq len kind hw
  have halted : run σ n m cells = some ((line, LexMin.greedy σ n m),
      ⟨(LexMin.greedy σ n m ++ spare).toArray,
        ops.reverse ++ [.assign 3, .assign 2, .assign 1]⟩) := by
    rw [body] at eq
    simpa [run, listing, minus_run hmn] using eq
  exact ⟨line, _, halted, by simpa using len, by simpa using kind,
    by simpa [Memory.log, Op.isRead] using hr, by simpa [Memory.log, Op.isWrite] using hw⟩

/-- `the-alg-lexmin'-correctness`, lines 1577–1646. LexMin′ halts and returns M(n, m), the
least member of S(n, m). The value is also that of the abstract function `minimum?` and of
LexMin. -/
theorem correct (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n)
    (cells : Array Nat) (hsize : n ≤ cells.size) :
    ∃ line parts final, run σ n m cells = some ((line, parts), final) ∧
      LexMin.IsMinimum σ n m parts ∧ LexMin.minimum? σ n m = some parts ∧
      LexMin.run σ n m = some parts := by
  obtain ⟨line, final, eq, _⟩ := run_exact σ hpos hm hmn cells hsize
  have old := LexMin.run_eq_greedy σ hpos n m hm hmn
  exact ⟨line, _, final, eq, LexMin.greedy_minimum σ hpos hmono n m hm hmn,
    (LexMin.run_eq_minimum σ hpos hmono n m hm hmn).symm.trans old, old⟩

/-- `lem-lexmin-terminal-nonterminal`, lines 1656–1679, on the stated capacity bound. One of the two
return statements is executed. Line 13 is executed exactly when the returned composition is
nonterminal, and line 16 exactly when it is terminal. Monotonicity is not needed. -/
theorem return_line (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m : Nat}
    (hm : 0 < m) (hmn : m ≤ n) (cells : Array Nat) (hsize : n ≤ cells.size)
    {line : Nat} {parts : List Nat} {final : Memory}
    (h : run σ n m cells = some ((line, parts), final)) :
    (line = 13 ∨ line = 16) ∧ (line = 13 ↔ IsNonterminal σ parts) ∧
      (line = 16 ↔ IsTerminal σ parts) := by
  obtain ⟨line', final', eq, _, kind, _⟩ := run_exact σ hpos hm hmn cells hsize
  rw [h] at eq
  simp only [Option.some.injEq, Prod.mk.injEq] at eq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := eq
  have ne : LexMin.greedy σ n m ≠ [] := by
    rw [LexMin.greedy]
    split <;> simp
  have compl := isNonterminal_iff_not_isTerminal σ ne
  rcases kind with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · exact ⟨Or.inl rfl, iff_of_true rfl hk, iff_of_false (by decide) (compl.mp hk)⟩
  · exact ⟨Or.inr rfl, iff_of_false (by decide) (fun hn => compl.mp hn hk), iff_of_true rfl hk⟩

end Thesis.LexMinPrime
