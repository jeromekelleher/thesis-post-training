module

public import Thesis.Algorithms.AccelGenCost
public import Thesis.PartitionAlgorithms.Enumeration
public import Thesis.PartitionAlgorithms.LogCosts

@[expose] public section

/-!
# AccelAsc (Chapter 5)

Source: `thesis/gap/gap.tex`. All counts are read off the log of an actual run.

| Source | Lines | Declarations |
|---|---|---|
| `alg-accel-asc` | 2292–2321 | `descend`, `slide`, `mainLoop`, `listing`, `run` |
| correctness, used at 2404–2406 | 2404–2406 | `correct` |
| `lem-freq-alg-accel-asc-visit-v` | 2379–2413 | `freq_visit_nonterminal` |
| `lem-freq-alg-accel-asc-k=k-1` | 2415–2426 | `freq_decrement` |
| `lem-freq-alg-accel-asc-k=k+1` | 2428–2439 | `freq_increment` |
| `the-trs-alg-accel-asc` | 2449–2458 | `total_reads` |
| `the-tws-alg-accel-asc` | 2460–2474 | `total_writes` |
| the last two totals without subtraction | 2449–2474 | `cost_equations` |
| the two visit statements | 2324–2333, 2390–2413 | `visits_by_line` |
| derivation from AccelGen | 2275–2278 | `comparison` |

Listing line numbers: 1 `k ← 2`, 2 `a_1 ← 0`, 3 `y ← n - 1`, 4 while `k ≠ 1`, 5 `k ← k - 1`,
6 `x ← a_k + 1`, 7 while `2x ≤ y`, 8 `a_k ← x`, 9 `y ← y - x`, 10 `k ← k + 1`, 11 end while,
12 `ℓ ← k + 1`, 13 while `x ≤ y`, 14 `a_k ← x`, 15 `a_ℓ ← y`, 16 visit `a_1 … a_ℓ`,
17 `x ← x + 1`, 18 `y ← y - 1`, 19 end while, 20 `y ← y + x - 1`, 21 `a_k ← y + 1`,
22 visit `a_1 … a_k`, 23 end while.

The listing is not AccelGen with σ(x) = x. AccelGen reads `a_k` at the head of every iteration
and writes `n - m + 1` to `a_2` first, while this listing carries `y` over in a local variable.
Hence its run is analysed directly, and `comparison` relates the two.

The thesis states the totals for every n ≥ 1 with p(-1) = 0, and they hold there.

Conventions and errata.

* The write total excludes initialisation, as the theorem environment `totalWritesTheorem` in
  `thesis/definitions.tex` states. The proof on lines 2462–2464 accordingly lists only listing
  lines 8, 14, 15 and 21. Line 2 also writes a cell, so the physical total is 2p(n).
  `total_writes` gives both counts.
* Lines 2390–2402 argue that every composition visited on listing line 22 is terminal, by
  adding the last two parts of the composition visited before and comparing the sum with
  `a_{k-2}`. For the final visit, of the single part n, there is no `a_{k-2}`, and for n = 1
  there is no earlier visit either. That composition is terminal by the clause k = 1 of the
  definition. The invariant `block_run` covers this case.
-/

namespace Thesis.AccelAsc

open Thesis.IRC Thesis.Listing Thesis.Terminal Thesis.PartitionAlgorithms

/-- The loop on lines 7–11. The result holds the final values of y and k. -/
def descend (x y k : Nat) : Machine (Nat × Nat) := do
  if ← test 7 (2 * x ≤ y) then
    writeCell 8 k x
    let y ← assign 9 (← minus y x)
    let k ← assign 10 (k + 1)
    descend x y k
  else return (y, k)
partial_fixpoint

/-- The loop on lines 13–19. The result holds the final values of x and y. -/
def slide (x y k l : Nat) : Machine (Nat × Nat) := do
  if ← test 13 (x ≤ y) then
    writeCell 14 k x
    writeCell 15 l y
    let _ ← output 16 l
    let x ← assign 17 (x + 1)
    let y ← assign 18 (← minus y 1)
    slide x y k l
  else return (x, y)
partial_fixpoint

/-- The main loop, lines 4–23. The value of y survives from one iteration to the next. -/
def mainLoop (k y : Nat) : Machine Unit := do
  if ← test 4 (k ≠ 1) then
    let k ← assign 5 (← minus k 1)
    let x := (← readCell 6 k) + 1
    let (y, k) ← descend x y k
    let l ← assign 12 (k + 1)
    let (x, y) ← slide x y k l
    let y ← assign 20 (← minus (y + x) 1)
    writeCell 21 k (y + 1)
    let _ ← output 22 k
    mainLoop k y
  else return ()
partial_fixpoint

/-- The listing. -/
def listing (n : Nat) : Machine Unit := do
  let k ← assign 1 2
  writeCell 2 1 0
  let y ← assign 3 (← minus n 1)
  mainLoop k y

/-- Run the listing on an array with arbitrary initial contents. -/
def run (n : Nat) (cells : Array Nat) : Option Memory :=
  (listing n ⟨cells, []⟩).map (·.2)

/-- The rest of an iteration from line 7 onwards, followed by the rest of the main loop. -/
def resume (x y k : Nat) : Machine Unit := do
  let (y, k) ← descend x y k
  let l ← assign 12 (k + 1)
  let (x, y) ← slide x y k l
  let y ← assign 20 (← minus (y + x) 1)
  writeCell 21 k (y + 1)
  let _ ← output 22 k
  mainLoop k y

theorem mainLoop_enter (a y : Nat) (front spare : List Nat) (log : List Op) :
    mainLoop (front.length + 2) y ⟨(front ++ a :: spare).toArray, log⟩ =
      resume (a + 1) y (front.length + 1) ⟨(front ++ a :: spare).toArray,
        .read 6 (front.length + 1) a :: .assign 5 :: .test 4 true :: log⟩ := by
  rw [mainLoop, resume]
  simp [read_at, minus_run (show 1 ≤ front.length + 2 by omega)]

theorem mainLoop_halt (y : Nat) (s : Memory) :
    mainLoop 1 y s = some ((), ⟨s.cells, .test 4 false :: s.newest⟩) := by
  rw [mainLoop]
  simp

theorem push {x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    ircs id (x + y) x = (ircs id y x).map (x :: ·) ++ ircs id (x + y) (x + 1) :=
  ircs_push id hx hy

theorem stop {x y : Nat} (hx : 0 < x) (h : y < x) : ircs id (x + y) x = [[x + y]] :=
  ircs_stop id id_mono hx h

theorem terminal_pair (front : List Nat) (a z : Nat) :
    IsTerminal id (front ++ [a, z]) ↔ 2 * a ≤ z := by
  rw [isTerminal_append_pair]; simp only [id]; omega

theorem nonterminal_pair (front : List Nat) (a z : Nat) :
    IsNonterminal id (front ++ [a, z]) ↔ z < 2 * a := by
  rw [isNonterminal_append_pair]; simp only [id]; omega

/-! ## The nonterminal loop -/

/-- Relations between the line frequencies of the loop on lines 13–19. -/
structure SlideCounts (ops : List Op) : Prop where
  test : freq ops 13 = freq ops 16 + 1
  body : freq ops 14 = freq ops 16 ∧ freq ops 15 = freq ops 16 ∧ freq ops 17 = freq ops 16 ∧
    freq ops 18 = freq ops 16
  other : freq ops 4 = 0 ∧ freq ops 5 = 0 ∧ freq ops 6 = 0 ∧ freq ops 7 = 0 ∧ freq ops 8 = 0 ∧
    freq ops 9 = 0 ∧ freq ops 10 = 0 ∧ freq ops 12 = 0 ∧ freq ops 20 = 0 ∧ freq ops 21 = 0 ∧
    freq ops 22 = 0
  initialise : freq ops 1 = 0 ∧ freq ops 2 = 0 ∧ freq ops 3 = 0
  raw : writes ops = chargedWrites ops
  reads : reads ops = 0
  writes : chargedWrites ops = freq ops 14 + freq ops 15

/-- The loop on lines 13–19 visits every composition of the block except the last one. -/
theorem slide_run (y : Nat) :
    ∀ (x c : Nat) (front spare : List Nat) (log : List Op), 0 < x →
      x + y ≤ spare.length + 1 → y < 2 * x →
      ∃ x' y' c' spare' ops,
        slide x y (front.length + 1) (front.length + 2) ⟨(front ++ c :: spare).toArray, log⟩ =
          some ((x', y'), ⟨(front ++ c' :: spare').toArray, ops.reverse ++ log⟩) ∧
        x' + y' = x + y ∧ spare'.length = spare.length ∧
        outputs ops ++ [front ++ [x + y]] = (ircs id (x + y) x).map (front ++ ·) ∧
        outputsAt 16 ops = outputs ops ∧ outputsAt 22 ops = [] ∧
        (∀ p ∈ outputs ops, IsNonterminal id p) ∧ freq ops 16 = (outputs ops).length ∧
        SlideCounts ops := by
  induction y with
  | zero =>
    intro x c front spare log hx hroom hstop
    refine ⟨x, 0, c, spare, [.test 13 false], ?_, rfl, rfl, ?_, rfl, rfl, by simp [outputs], rfl,
      by constructor <;> decide⟩
    · rw [slide]; simp [show x ≠ 0 by omega]
    · rw [stop hx (by omega)]; simp [outputs]
  | succ y ih =>
    intro x c front spare log hx hroom hstop
    by_cases h : x ≤ y + 1
    · obtain ⟨d, spare, rfl⟩ : ∃ d rest, spare = d :: rest :=
        List.exists_cons_of_length_pos (by omega)
      simp only [List.length_cons] at hroom
      have total : x + 1 + y = x + (y + 1) := by omega
      obtain ⟨x', y', c', spare', ops, eq, sum, len, vis, v18, v23, non, fr, cnt⟩ :=
        ih (x + 1) x front ((y + 1) :: spare) (.assign 18 :: .assign 17 ::
          .output 16 (front ++ [x, y + 1]) :: .write 15 (front.length + 2) (y + 1) ::
          .write 14 (front.length + 1) x :: .test 13 true :: log)
          (by omega) (by simp; omega) (by omega)
      rw [total] at sum vis
      refine ⟨x', y', c', spare', .test 13 true :: .write 14 (front.length + 1) x ::
        .write 15 (front.length + 2) (y + 1) :: .output 16 (front ++ [x, y + 1]) :: .assign 17 ::
        .assign 18 :: ops, ?_, sum, by simpa using len, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have w2 := write_at 15 (y + 1) d (front ++ [x]) spare
        have out := output_at 16 (front ++ [x, y + 1]) spare
        simp at w2 out
        rw [slide]
        simp [h, write_at, w2, out, minus_run (show 1 ≤ y + 1 by omega)]
        simpa using eq
      · have single := IRC.ircs_eq_singleton id id_mono (y + 1) x hx h (by simp only [id]; omega)
        rw [push hx (by omega), single, List.map_append, ← vis]
        simp [outputs]
      · simpa [outputs, outputsAt] using v18
      · simpa [outputsAt] using v23
      · intro p hp
        have hp : p = front ++ [x, y + 1] ∨ p ∈ outputs ops := by simpa [outputs] using hp
        rcases hp with rfl | hp
        · exact (nonterminal_pair front x (y + 1)).mpr hstop
        · exact non p hp
      · simpa [outputs, Op.line] using fr
      · obtain ⟨t, b, o, i, a, r, w⟩ := cnt
        constructor <;> simp [Op.line, Op.isRead, Op.isWrite] <;> omega
    · refine ⟨x, y + 1, c, spare, [.test 13 false], ?_, rfl, rfl, ?_, rfl, rfl,
        by simp [outputs], rfl, by constructor <;> decide⟩
      · rw [slide]; simp [h]
      · rw [stop hx (by omega)]; simp [outputs]

/-! ## The block invariant -/

/-- Relations between the line frequencies in the execution of a block, which starts at
line 7 and ends when control returns to line 4 with the same value of k. -/
structure BlockCounts (ops : List Op) : Prop where
  cursor : freq ops 10 = freq ops 5
  iterations : freq ops 5 + 1 = freq ops 22
  head : freq ops 4 = freq ops 5 ∧ freq ops 6 = freq ops 5
  inner : freq ops 8 = freq ops 10 ∧ freq ops 9 = freq ops 10
  innerTest : freq ops 7 = freq ops 10 + freq ops 22
  final : freq ops 12 = freq ops 22 ∧ freq ops 20 = freq ops 22 ∧ freq ops 21 = freq ops 22
  slideTest : freq ops 13 = freq ops 16 + freq ops 22
  slideBody : freq ops 14 = freq ops 16 ∧ freq ops 15 = freq ops 16 ∧ freq ops 17 = freq ops 16 ∧
    freq ops 18 = freq ops 16
  initialise : freq ops 1 = 0 ∧ freq ops 2 = 0 ∧ freq ops 3 = 0
  raw : writes ops = chargedWrites ops
  reads : reads ops = freq ops 6
  writes : chargedWrites ops = freq ops 8 + freq ops 14 + freq ops 15 + freq ops 21

/-- What a block of operations emits. Line 16 visits the nonterminal compositions and
line 22 visits the terminal ones. -/
structure BlockVisits (ops : List Op) (visited : List (List Nat)) : Prop where
  all : outputs ops = visited
  nonterminal : outputsAt 16 ops = visited.filter (IsNonterminal id ·)
  terminal : outputsAt 22 ops = visited.filter (IsTerminal id ·)
  freq_nonterminal : freq ops 16 = (outputsAt 16 ops).length
  freq_terminal : freq ops 22 = (outputsAt 22 ops).length

/-- The operations of a block whose test on line 7 succeeds: lines 7–10, the sub-block with x
appended, the head of the next iteration of the main loop, and the sub-block for x + 1. -/
def pushOps (i x : Nat) (first second : List Op) : List Op :=
  .test 7 true :: .write 8 i x :: .assign 9 :: .assign 10 ::
    (first ++ .test 4 true :: .assign 5 :: .read 6 i x :: second)

/-- The operations of a block whose test on line 7 fails. -/
def stopOps (i v : Nat) (parts : List Nat) (inner : List Op) : List Op :=
  .test 7 false :: .assign 12 :: (inner ++ [.assign 20, .write 21 i v, .output 22 parts])

theorem BlockVisits.push {first second : List Op} {u v : List (List Nat)}
    (a : BlockVisits first u) (b : BlockVisits second v) (i x : Nat) :
    BlockVisits (pushOps i x first second) (u ++ v) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  constructor
  · rw [← a1, ← b1]; simp [pushOps, outputs]
  · rw [List.filter_append, ← a2, ← b2]; simp [pushOps, outputsAt]
  · rw [List.filter_append, ← a3, ← b3]; simp [pushOps, outputsAt]
  · simp [pushOps, outputsAt, Op.line] at a4 b4 ⊢; omega
  · simp [pushOps, outputsAt, Op.line] at a5 b5 ⊢; omega

theorem BlockCounts.push {first second : List Op} (a : BlockCounts first)
    (b : BlockCounts second) (i x : Nat) : BlockCounts (pushOps i x first second) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := b
  constructor <;> simp [pushOps, Op.line, Op.isRead, Op.isWrite] <;> omega

theorem SlideCounts.stop {inner : List Op} (a : SlideCounts inner) (i v : Nat)
    (parts : List Nat) : BlockCounts (stopOps i v parts inner) := by
  obtain ⟨t, b, o, e, w, r, c⟩ := a
  constructor <;> simp [stopOps, Op.line, Op.isRead, Op.isWrite] <;> omega

theorem BlockVisits.stop {inner : List Op} (i v : Nat) {parts : List Nat}
    (hne : parts ≠ []) (hT : IsTerminal id parts) (h18 : outputsAt 16 inner = outputs inner)
    (h23 : outputsAt 22 inner = []) (non : ∀ p ∈ outputs inner, IsNonterminal id p)
    (fr : freq inner 16 = (outputs inner).length) (cnt : SlideCounts inner) :
    BlockVisits (stopOps i v parts inner) (outputs inner ++ [parts]) := by
  have last : ¬ IsNonterminal id parts := fun hn =>
    (isNonterminal_iff_not_isTerminal id hne).mp hn hT
  have none : (outputs inner).filter (IsTerminal id ·) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    have h := non p hp
    simpa using (isNonterminal_iff_not_isTerminal id
      (List.ne_nil_of_length_pos (by have := h.1; omega))).mp h
  have every : (outputs inner).filter (IsNonterminal id ·) = outputs inner :=
    List.filter_eq_self.mpr fun p hp => by simpa using non p hp
  constructor
  · simp [stopOps, outputs]
  · rw [List.filter_append, every, ← h18]; simp [stopOps, outputsAt, last]
  · rw [List.filter_append, none]
    simpa [stopOps, outputsAt, hT] using h23
  · have : freq inner 16 = (outputsAt 16 inner).length := by rw [h18, fr]
    simpa [stopOps, outputsAt, Op.line] using this
  · have zero : freq inner 22 = 0 := cnt.other.2.2.2.2.2.2.2.2.2.2
    simp only [outputsAt] at h23
    simp [stopOps, outputsAt, Op.line, h23, zero]

/-- The main invariant. From line 7, execution visits `front` followed by each ascending
composition of x + y with first part at least x, in order. It then returns to line 4 with
x + y in the cursor's cell and x + y - 1 in the local variable y, which is the value that
AccelGen reads back from the array. -/
theorem block_run (y : Nat) :
    ∀ (x : Nat) (front spare : List Nat) (log : List Op), 0 < x → x + y ≤ spare.length →
      IsTerminal id (front ++ [x + y]) →
      ∃ spare' ops,
        resume x y (front.length + 1) ⟨(front ++ spare).toArray, log⟩ =
          mainLoop (front.length + 1) (x + y - 1)
            ⟨(front ++ (x + y) :: spare').toArray, ops.reverse ++ log⟩ ∧
        spare'.length + 1 = spare.length ∧
        BlockVisits ops ((ircs id (x + y) x).map (front ++ ·)) ∧ BlockCounts ops := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x front spare log hx hroom hT
    obtain ⟨c, spare, rfl⟩ : ∃ c rest, spare = c :: rest :=
      List.exists_cons_of_length_pos (by omega)
    simp only [List.length_cons] at hroom
    by_cases h : 2 * x ≤ y
    · have t1 : x + (y - x) = y := by omega
      have t2 : x + 1 + (y - 1) = x + y := by omega
      have hT1 : IsTerminal id ((front ++ [x]) ++ [x + (y - x)]) := by
        rw [t1, List.append_assoc]
        exact (terminal_pair front x y).mpr h
      obtain ⟨s1, o1, r1, l1, v1, c1⟩ := ih (y - x) (by omega) x (front ++ [x]) spare
        (.assign 10 :: .assign 9 :: .write 8 (front.length + 1) x ::
          .test 7 true :: log) hx (by omega) hT1
      rw [t1] at r1 v1
      obtain ⟨s2, o2, r2, l2, v2, c2⟩ := ih (y - 1) (by omega) (x + 1) front (x :: y :: s1)
        (.read 6 (front.length + 1) x :: .assign 5 ::
          .test 4 true :: (o1.reverse ++ .assign 10 :: .assign 9 ::
            .write 8 (front.length + 1) x :: .test 7 true :: log))
        (by omega) (by simp; omega) (by rw [t2]; exact hT)
      rw [t2] at r2 v2
      refine ⟨s2, pushOps (front.length + 1) x o1 o2, ?_, by simp at l2 ⊢; omega, ?_,
        c1.push c2 _ _⟩
      · have first : resume x y (front.length + 1) ⟨(front ++ c :: spare).toArray, log⟩ =
            resume x (y - x) ((front ++ [x]).length + 1)
              ⟨((front ++ [x]) ++ spare).toArray, .assign 10 :: .assign 9 ::
                .write 8 (front.length + 1) x :: .test 7 true :: log⟩ := by
          rw [resume, descend, resume]
          simp [h, write_at, minus_run (show x ≤ y by omega)]
        have second := mainLoop_enter x (y - 1) front (y :: s1) (o1.reverse ++
          .assign 10 :: .assign 9 :: .write 8 (front.length + 1) x :: .test 7 true :: log)
        rw [first, r1]
        simp at second ⊢
        rw [second]
        simpa [pushOps] using r2
      · rw [push hx (by omega), List.map_append, List.map_map]
        have e : (front ++ ·) ∘ (x :: ·) = ((front ++ [x]) ++ · : List Nat → List Nat) := by
          funext p; simp
        rw [e]
        exact v1.push v2 _ _
    · obtain ⟨x', y', c', s', ops, run, sum, len, vis, v18, v23, non, fr, cnt⟩ :=
        slide_run y x c front spare (.assign 12 :: .test 7 false :: log) hx
          (by omega) (by omega)
      refine ⟨s', stopOps (front.length + 1) (x + y) (front ++ [x + y]) ops, ?_,
        by simpa using len, ?_, cnt.stop _ _ _⟩
      · have out := output_at 22 (front ++ [x + y]) s'
        simp at out
        have e : y' + x' - 1 = x + y - 1 := by omega
        have e' : x + y - 1 + 1 = x + y := by omega
        rw [resume, descend]
        simp [stopOps, h, run, write_at, out, minus_run (show 1 ≤ y' + x' by omega), e, e']
      · rw [← vis]
        exact .stop _ _ (by simp) hT v18 v23 non fr cnt

/-! ## The whole run -/

/-- Lines 1–6: the initialisation and the head of the first iteration. -/
def prologue : List Op :=
  [.assign 1, .write 2 1 0, .assign 3, .test 4 true, .assign 5, .read 6 1 0]

/-- The frequency of every executed line and the read and write totals, for a run which visits
t terminal and nt nonterminal compositions. Lines 11, 19 and 23 end loops and execute nothing. -/
structure Frequencies (log : List Op) (t nt : Nat) : Prop where
  initialise : freq log 1 = 1 ∧ freq log 2 = 1 ∧ freq log 3 = 1
  mainTest : freq log 4 = t + 1
  decrement : freq log 5 = t
  read : freq log 6 = t
  descendTest : freq log 7 + 1 = 2 * t
  descendWrite : freq log 8 + 1 = t
  descendAssign : freq log 9 + 1 = t
  increment : freq log 10 + 1 = t
  setEll : freq log 12 = t
  slideTest : freq log 13 = nt + t
  slideWrite : freq log 14 = nt ∧ freq log 15 = nt
  visitNonterminal : freq log 16 = nt
  slideAssign : freq log 17 = nt ∧ freq log 18 = nt
  restore : freq log 20 = t
  finalWrite : freq log 21 = t
  visitTerminal : freq log 22 = t
  reads : reads log = t
  chargedWrites : chargedWrites log + 1 = 2 * (nt + t)
  writes : writes log = 2 * (nt + t)

theorem BlockCounts.frequencies {t nt : Nat} {ops : List Op} (c : BlockCounts ops)
    (hT : freq ops 22 = t) (hN : freq ops 16 = nt) :
    Frequencies (prologue ++ ops ++ [Op.test 4 false]) t nt := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := c
  constructor <;> simp [prologue, Op.line, Op.isRead, Op.isWrite] <;> omega

/-- `chargedWrites` leaves out the writes on lines 2 and 3. Line 3 of this listing assigns the
local variable y and writes no cell, so only the write on line 2 is left out. -/
theorem charged_eq_outside {ops : List Op} (h : freq ops 3 = 0) :
    writesOutside [2] (prologue ++ ops ++ [Op.test 4 false]) =
      chargedWrites (prologue ++ ops ++ [Op.test 4 false]) := by
  have block : writesOutside [2] ops = chargedWrites ops := by
    refine List.countP_congr fun op hop => ?_
    have line : op.line ≠ 3 := by
      simpa using (List.countP_eq_zero.mp h) op hop
    simp [line]
  simp [prologue, block, Op.line, Op.isWrite]

/-- AccelAsc halts on any array with at least n cells. It visits exactly the ordered
enumeration, line 16 visits the nonterminal compositions and line 22 the terminal ones, and the
log has the stated frequencies. -/
theorem run_exact {n : Nat} (hn : 0 < n) (cells : Array Nat) (hsize : n ≤ cells.size) :
    ∃ final, run n cells = some final ∧ outputs final.log = ircs id n 1 ∧
      outputsAt 16 final.log = nonterminals id n 1 ∧ outputsAt 22 final.log = terminals id n 1 ∧
      final.cells.size = cells.size ∧ writesOutside [2] final.log = chargedWrites final.log ∧
      Frequencies final.log (T id n 1) (N id n 1) := by
  obtain ⟨l⟩ := cells
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, l = c :: rest :=
    List.exists_cons_of_length_pos (by simp at hsize; omega)
  simp at hsize
  have total : 1 + (n - 1) = n := by omega
  obtain ⟨spare, ops, eq, len, vis, cnt⟩ := block_run (n - 1) 1 [] (0 :: rest)
    [.read 6 1 0, .assign 5, .test 4 true, .assign 3, .write 2 1 0, .assign 1] (by omega)
    (by simp; omega) (Or.inl rfl)
  rw [total] at eq vis
  simp at len
  have w := write_at 2 0 c [] rest
  have enter := mainLoop_enter 0 (n - 1) [] rest
  simp at w enter eq
  have hN : freq ops 16 = N id n 1 := by
    rw [vis.freq_nonterminal, vis.nonterminal, N_eq_length id id_pos n 1 (by omega), nonterminals]
    simp
  have hT : freq ops 22 = T id n 1 := by
    rw [vis.freq_terminal, vis.terminal, T_eq_length id id_pos n 1 (by omega), terminals]
    simp
  have all := vis.all
  have v16 := vis.nonterminal
  have v22 := vis.terminal
  simp only [outputs, outputsAt] at all v16 v22
  refine ⟨⟨(n :: spare).toArray, (prologue ++ ops ++ [Op.test 4 false]).reverse⟩, ?_, ?_, ?_, ?_,
    by simp [len], ?_, ?_⟩
  · simp [run, listing, prologue, minus_run (show 1 ≤ n by omega), w, enter, eq, mainLoop_halt]
  · simp [Memory.log, prologue, outputs, all]
  · simp [Memory.log, prologue, outputsAt, v16, nonterminals]
  · simp [Memory.log, prologue, outputsAt, v22, terminals]
  · rw [Memory.log, List.reverse_reverse]
    exact charged_eq_outside cnt.initialise.2.2
  · rw [Memory.log, List.reverse_reverse]
    exact cnt.frequencies hT hN

section
variable {n : Nat} (hn : 0 < n) (cells : Array Nat) (hsize : n ≤ cells.size)
include hn hsize

/-- AccelAsc visits every ascending composition of n once, in lexicographic order. -/
theorem correct :
    ∃ final, run n cells = some final ∧
      (∀ p, p ∈ outputs final.log ↔ Bounded id n 1 p) ∧
      (outputs final.log).Pairwise (List.Lex (· < ·)) ∧ (outputs final.log).Nodup ∧
      (outputs final.log).length = partitionCount n := by
  obtain ⟨final, eq, vis, _⟩ := run_exact hn cells hsize
  refine ⟨final, eq, ?_⟩
  rw [vis]
  refine ⟨mem_ircs_iff id id_pos n 1 (by omega), ircs_pairwise_lex id id_pos n 1 (by omega),
    ircs_nodup id id_pos n 1 (by omega), ?_⟩
  rw [length_ircs, counter_eq_C id id_pos n 1 (by omega), C_id hn]

/-- `lem-freq-alg-accel-asc-visit-v`, lines 2379–2413. -/
theorem freq_visit_nonterminal :
    ∃ final, run n cells = some final ∧ freq final.log 16 = partitionCount ((n : Int) - 2) := by
  obtain ⟨final, eq, _, _, _, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, f.visitNonterminal.trans (N_id hn)⟩

/-- `lem-freq-alg-accel-asc-k=k-1`, lines 2415–2426. -/
theorem freq_decrement :
    ∃ final, run n cells = some final ∧
      freq final.log 5 = partitionCount n - partitionCount ((n : Int) - 2) := by
  obtain ⟨final, eq, _, _, _, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, f.decrement.trans (T_id hn)⟩

/-- `lem-freq-alg-accel-asc-k=k+1`, lines 2428–2439. -/
theorem freq_increment :
    ∃ final, run n cells = some final ∧
      freq final.log 10 = partitionCount n - partitionCount ((n : Int) - 2) - 1 := by
  obtain ⟨final, eq, _, _, _, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, by have := f.increment; have := T_id hn; omega⟩

/-- `the-trs-alg-accel-asc`, lines 2449–2458. -/
theorem total_reads :
    ∃ final, run n cells = some final ∧
      reads final.log = partitionCount n - partitionCount ((n : Int) - 2) := by
  obtain ⟨final, eq, _, _, _, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, f.reads.trans (T_id hn)⟩

/-- `the-tws-alg-accel-asc`, lines 2460–2474, excluding the initialisation on line 2. The second
count includes it. -/
theorem total_writes :
    ∃ final, run n cells = some final ∧ writesOutside [2] final.log = 2 * partitionCount n - 1 ∧
      writes final.log = 2 * partitionCount n := by
  obtain ⟨final, eq, _, _, _, _, outside, f⟩ := run_exact hn cells hsize
  have := T_add_N hn
  exact ⟨final, eq, by have := f.chargedWrites; omega, by have := f.writes; omega⟩

/-- The read and write totals as equations without subtraction. They show that the natural
number subtractions in `total_reads` and `total_writes` are never truncated. -/
theorem cost_equations :
    ∃ final, run n cells = some final ∧
      reads final.log + partitionCount ((n : Int) - 2) = partitionCount n ∧
      writesOutside [2] final.log + 1 = 2 * partitionCount n ∧
      writes final.log = 2 * partitionCount n := by
  obtain ⟨final, eq, _, _, _, _, outside, f⟩ := run_exact hn cells hsize
  have total := T_add_N hn
  have nonterminal := N_id hn
  exact ⟨final, eq, by have := f.reads; omega, by have := f.chargedWrites; omega,
    by have := f.writes; omega⟩

/-- Lines 2324–2333 and 2390–2413. Line 16 visits the p(n - 2) nonterminal compositions, and
line 22 visits the terminal ones, each in lexicographic order. -/
theorem visits_by_line :
    ∃ final, run n cells = some final ∧
      outputsAt 16 final.log = (ircs id n 1).filter (IsNonterminal id ·) ∧
      outputsAt 22 final.log = (ircs id n 1).filter (IsTerminal id ·) ∧
      (outputsAt 16 final.log).length = partitionCount ((n : Int) - 2) ∧
      (outputsAt 22 final.log).length + partitionCount ((n : Int) - 2) = partitionCount n := by
  obtain ⟨final, eq, _, v16, v22, _⟩ := run_exact hn cells hsize
  have total := T_add_N hn
  have nonterminal := N_id hn
  have l16 : (outputsAt 16 final.log).length = N id n 1 := by
    rw [v16, N_eq_length id id_pos n 1 (by omega)]
  have l22 : (outputsAt 22 final.log).length = T id n 1 := by
    rw [v22, T_eq_length id id_pos n 1 (by omega)]
  exact ⟨final, eq, v16, v22, by omega, by omega⟩

end

/-- Lines 2275–2278 and 2350–2361. Started on the same array, AccelAsc and AccelGen with
σ(x) = x visit the same sequence, with the same compositions at the corresponding visit
statements and the same number of charged writes. AccelAsc makes half of the reads. AccelGen
also writes `a_2` before its main loop, so it makes one more write in all. That write needs a
second cell even for n = 1, hence the bound on the size of the array. -/
theorem comparison {n : Nat} (hn : 0 < n) (cells : Array Nat) (hsize : max 2 n ≤ cells.size) :
    ∃ asc gen, run n cells = some asc ∧ AccelGen.run id n 1 cells = some gen ∧
      outputs asc.log = outputs gen.log ∧ outputsAt 16 asc.log = outputsAt 18 gen.log ∧
      outputsAt 22 asc.log = outputsAt 23 gen.log ∧
      chargedWrites asc.log = chargedWrites gen.log ∧ writes gen.log = writes asc.log + 1 ∧
      reads gen.log = 2 * reads asc.log := by
  obtain ⟨asc, e1, v1, n1, t1, _, _, f1⟩ := run_exact hn cells (by omega)
  obtain ⟨gen, e2, v2, f2⟩ :=
    AccelGen.run_frequencies id id_pos id_mono (n := n) (m := 1) (by omega) hn cells hsize
  obtain ⟨gen', e3, _, n2, t2, _⟩ :=
    AccelGen.run_exact id id_pos id_mono (n := n) (m := 1) (by omega) hn cells hsize
  obtain rfl : gen = gen' := Option.some.inj (e2.symm.trans e3)
  refine ⟨asc, gen, e1, e2, v1.trans v2.symm, n1.trans n2.symm, t1.trans t2.symm, ?_, ?_, ?_⟩
  · have := f1.chargedWrites; have := f2.chargedWrites; omega
  · rw [f1.writes, f2.writes]
  · rw [f1.reads, f2.reads]

end Thesis.AccelAsc
