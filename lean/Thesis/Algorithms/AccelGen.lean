module

public import Thesis.Algorithms.ListingMachine
public import Thesis.Generation.Terminal

@[expose] public section

/-!
# AccelGen (Chapter 4)

Source: `thesis/girc/girc.tex`.

| Source | Lines | Declarations |
|---|---|---|
| `alg-accel-gen` | 1704–1735 | `descend`, `slide`, `mainLoop`, `listing`, `run` |
| `the-alg-accel-gen-correctness` | 1737–1807 | `run_exact`, `correct` |

Listing line numbers: 1 `k ← 2`, 2 `a_1 ← m - 1`, 3 `a_2 ← n - m + 1`, 4 while `k ≠ 1`,
5 `y ← a_k - 1`, 6 `k ← k - 1`, 7 `x ← a_k + 1`, 8 while `σ(x) + σ(σ(x)) ≤ y`, 9 `a_k ← x`,
10 `x ← σ(x)`, 11 `y ← y - x`, 12 `k ← k + 1`, 13 end while, 14 `ℓ ← k + 1`,
15 while `σ(x) ≤ y`, 16 `a_k ← x`, 17 `a_ℓ ← y`, 18 visit `a_1 … a_ℓ`, 19 `x ← x + 1`,
20 `y ← y - 1`, 21 end while, 22 `a_k ← x + y`, 23 visit `a_1 … a_k`, 24 end while.
-/

namespace Thesis.AccelGen

open Thesis.IRC Thesis.Listing Thesis.Terminal

/-- The loop on lines 8–13. The result holds the final values of x, y and k. -/
def descend (σ : Nat → Nat) (x y k : Nat) : Machine (Nat × Nat × Nat) := do
  if ← test 8 (σ x + σ (σ x) ≤ y) then
    writeCell 9 k x
    let x ← assign 10 (σ x)
    let y ← assign 11 (← minus y x)
    let k ← assign 12 (k + 1)
    descend σ x y k
  else return (x, y, k)
partial_fixpoint

/-- The loop on lines 15–21, which visits nonterminal compositions without reading the
array. The result holds the final values of x and y. -/
def slide (σ : Nat → Nat) (x y k l : Nat) : Machine (Nat × Nat) := do
  if ← test 15 (σ x ≤ y) then
    writeCell 16 k x
    writeCell 17 l y
    let _ ← output 18 l
    let x ← assign 19 (x + 1)
    let y ← assign 20 (← minus y 1)
    slide σ x y k l
  else return (x, y)
partial_fixpoint

/-- The main loop, lines 4–24. -/
def mainLoop (σ : Nat → Nat) (k : Nat) : Machine Unit := do
  if ← test 4 (k ≠ 1) then
    let y ← minus (← readCell 5 k) 1
    let k ← assign 6 (← minus k 1)
    let x := (← readCell 7 k) + 1
    let (x, y, k) ← descend σ x y k
    let l ← assign 14 (k + 1)
    let (x, y) ← slide σ x y k l
    writeCell 22 k (x + y)
    let _ ← output 23 k
    mainLoop σ k
  else return ()
partial_fixpoint

/-- The listing. -/
def listing (σ : Nat → Nat) (n m : Nat) : Machine Unit := do
  let k ← assign 1 2
  writeCell 2 1 (← minus m 1)
  writeCell 3 2 ((← minus n m) + 1)
  mainLoop σ k

/-- Run the listing on an array with arbitrary initial contents. The visits and all costs
are recorded in the log of the final memory. -/
def run (σ : Nat → Nat) (n m : Nat) (cells : Array Nat) : Option Memory :=
  (listing σ n m ⟨cells, []⟩).map (·.2)

/-- The rest of an iteration from line 8 onwards, followed by the rest of the main loop. -/
def resume (σ : Nat → Nat) (x y k : Nat) : Machine Unit := do
  let (x, y, k) ← descend σ x y k
  let l ← assign 14 (k + 1)
  let (x, y) ← slide σ x y k l
  writeCell 22 k (x + y)
  let _ ← output 23 k
  mainLoop σ k

/-- One iteration entered with `k ≥ 2` reads the last two live parts and resumes at line 8. -/
theorem mainLoop_enter (σ : Nat → Nat) (a z : Nat) (hz : 0 < z) (front spare : List Nat)
    (log : List Op) :
    mainLoop σ (front.length + 2) ⟨(front ++ a :: z :: spare).toArray, log⟩ =
      resume σ (a + 1) (z - 1) (front.length + 1) ⟨(front ++ a :: z :: spare).toArray,
        .read 7 (front.length + 1) a :: .assign 6 :: .read 5 (front.length + 2) z ::
          .test 4 true :: log⟩ := by
  have r := read_at 5 z (front ++ [a]) spare
  simp at r
  rw [mainLoop, resume]
  simp [r, read_at, minus_run (show 1 ≤ z by omega), minus_run (show 1 ≤ front.length + 2 by omega)]

/-- The loop test fails at `k = 1` and the algorithm halts. -/
theorem mainLoop_halt (σ : Nat → Nat) (s : Memory) :
    mainLoop σ 1 s = some ((), ⟨s.cells, .test 4 false :: s.newest⟩) := by
  rw [mainLoop]
  simp

/-! ## The nonterminal loop -/

/-- Relations between the line frequencies of the loop on lines 15–21. -/
structure SlideCounts (ops : List Op) : Prop where
  test : freq ops 15 = freq ops 18 + 1
  body : freq ops 16 = freq ops 18 ∧ freq ops 17 = freq ops 18 ∧ freq ops 19 = freq ops 18 ∧
    freq ops 20 = freq ops 18
  other : freq ops 4 = 0 ∧ freq ops 5 = 0 ∧ freq ops 6 = 0 ∧ freq ops 7 = 0 ∧ freq ops 8 = 0 ∧
    freq ops 9 = 0 ∧ freq ops 10 = 0 ∧ freq ops 11 = 0 ∧ freq ops 12 = 0 ∧ freq ops 14 = 0 ∧
    freq ops 22 = 0 ∧ freq ops 23 = 0
  initialise : freq ops 1 = 0 ∧ freq ops 2 = 0 ∧ freq ops 3 = 0
  raw : writes ops = chargedWrites ops
  reads : reads ops = 0
  writes : chargedWrites ops = freq ops 16 + freq ops 17

/-- Starting where the loop on lines 8–13 stopped, the loop on lines 15–21 visits the whole
block S(x + y, x) except its last member [x + y]. Each of these compositions is nonterminal.
The condition on line 8 stays false as x grows and y shrinks, because σ is nondecreasing. -/
theorem slide_run (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) (y : Nat) :
    ∀ (x c : Nat) (front spare : List Nat) (log : List Op), 0 < x →
      x + y ≤ spare.length + 1 → y < σ x + σ (σ x) →
      ∃ x' y' c' spare' ops,
        slide σ x y (front.length + 1) (front.length + 2) ⟨(front ++ c :: spare).toArray, log⟩ =
          some ((x', y'), ⟨(front ++ c' :: spare').toArray, ops.reverse ++ log⟩) ∧
        x' + y' = x + y ∧ spare'.length = spare.length ∧
        outputs ops ++ [front ++ [x + y]] = (ircs σ (x + y) x).map (front ++ ·) ∧
        outputsAt 18 ops = outputs ops ∧ outputsAt 23 ops = [] ∧
        (∀ p ∈ outputs ops, IsNonterminal σ p) ∧ freq ops 18 = (outputs ops).length ∧
        SlideCounts ops := by
  induction y with
  | zero =>
    intro x c front spare log hx hroom hstop
    have h : ¬ σ x ≤ 0 := by have := hpos x hx; omega
    refine ⟨x, 0, c, spare, [.test 15 false], ?_, rfl, rfl, ?_, rfl, rfl, by simp [outputs], rfl,
      by constructor <;> decide⟩
    · rw [slide]; simp [h]
    · rw [ircs_stop σ hmono hx (by omega)]; simp [outputs]
  | succ y ih =>
    intro x c front spare log hx hroom hstop
    by_cases h : σ x ≤ y + 1
    · obtain ⟨d, spare, rfl⟩ : ∃ d rest, spare = d :: rest :=
        List.exists_cons_of_length_pos (by omega)
      simp only [List.length_cons] at hroom
      have m1 := hmono x (x + 1) hx (by omega)
      have m2 := hmono (σ x) (σ (x + 1)) (hpos x hx) m1
      have total : x + 1 + y = x + (y + 1) := by omega
      obtain ⟨x', y', c', spare', ops, eq, sum, len, vis, v18, v23, non, fr, cnt⟩ :=
        ih (x + 1) x front ((y + 1) :: spare) (.assign 20 :: .assign 19 ::
          .output 18 (front ++ [x, y + 1]) :: .write 17 (front.length + 2) (y + 1) ::
          .write 16 (front.length + 1) x :: .test 15 true :: log)
          (by omega) (by simp; omega) (by omega)
      rw [total] at sum vis
      refine ⟨x', y', c', spare', .test 15 true :: .write 16 (front.length + 1) x ::
        .write 17 (front.length + 2) (y + 1) :: .output 18 (front ++ [x, y + 1]) :: .assign 19 ::
        .assign 20 :: ops, ?_, sum, by simpa using len, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have w2 := write_at 17 (y + 1) d (front ++ [x]) spare
        have out := output_at 18 (front ++ [x, y + 1]) spare
        simp at w2 out
        rw [slide]
        simp [h, write_at, w2, out, minus_run (show 1 ≤ y + 1 by omega)]
        simpa using eq
      · have single := ircs_eq_singleton σ hmono (y + 1) (σ x) (hpos x hx) h (by omega)
        rw [ircs_push σ hx (by omega), single, List.map_append, ← vis]
        simp [outputs]
      · simpa [outputs, outputsAt] using v18
      · simpa [outputsAt] using v23
      · intro p hp
        have hp : p = front ++ [x, y + 1] ∨ p ∈ outputs ops := by simpa [outputs] using hp
        rcases hp with rfl | hp
        · exact (isNonterminal_append_pair σ front x (y + 1)).mpr hstop
        · exact non p hp
      · simpa [outputs, Op.line] using fr
      · obtain ⟨t, b, o, i, a, r, w⟩ := cnt
        constructor <;> simp [Op.line, Op.isRead, Op.isWrite] <;> omega
    · refine ⟨x, y + 1, c, spare, [.test 15 false], ?_, rfl, rfl, ?_, rfl, rfl,
        by simp [outputs], rfl, by constructor <;> decide⟩
      · rw [slide]; simp [h]
      · rw [ircs_stop σ hmono hx (by omega)]; simp [outputs]

/-! ## The block invariant -/

/-- Relations between the line frequencies in the execution of a block. The block starts at
line 8 and ends when control returns to line 4 with the same value of k. Hence k is
incremented as often as it is decremented. Each iteration of the main loop has one visit on
line 23, and the first iteration of the block has no decrement. -/
structure BlockCounts (ops : List Op) : Prop where
  cursor : freq ops 12 = freq ops 6
  iterations : freq ops 6 + 1 = freq ops 23
  head : freq ops 4 = freq ops 6 ∧ freq ops 5 = freq ops 6 ∧ freq ops 7 = freq ops 6
  inner : freq ops 9 = freq ops 12 ∧ freq ops 10 = freq ops 12 ∧ freq ops 11 = freq ops 12
  innerTest : freq ops 8 = freq ops 12 + freq ops 23
  final : freq ops 14 = freq ops 23 ∧ freq ops 22 = freq ops 23
  slideTest : freq ops 15 = freq ops 18 + freq ops 23
  slideBody : freq ops 16 = freq ops 18 ∧ freq ops 17 = freq ops 18 ∧ freq ops 19 = freq ops 18 ∧
    freq ops 20 = freq ops 18
  initialise : freq ops 1 = 0 ∧ freq ops 2 = 0 ∧ freq ops 3 = 0
  raw : writes ops = chargedWrites ops
  reads : reads ops = freq ops 5 + freq ops 7
  writes : chargedWrites ops = freq ops 9 + freq ops 16 + freq ops 17 + freq ops 22

/-- What a block of operations emits. Line 18 visits the nonterminal compositions and
line 23 visits the terminal ones. -/
structure BlockVisits (σ : Nat → Nat) (ops : List Op) (visited : List (List Nat)) : Prop where
  all : outputs ops = visited
  nonterminal : outputsAt 18 ops = visited.filter (IsNonterminal σ ·)
  terminal : outputsAt 23 ops = visited.filter (IsTerminal σ ·)
  freq_nonterminal : freq ops 18 = (outputsAt 18 ops).length
  freq_terminal : freq ops 23 = (outputsAt 23 ops).length

/-- The operations of a block whose test on line 8 succeeds: one iteration of lines 8–12, the
sub-block with x appended, the head of the next iteration of the main loop (lines 4–7), and
the sub-block for x + 1. The cursor is i, and y is the value read on line 5. -/
def pushOps (i x y : Nat) (first second : List Op) : List Op :=
  .test 8 true :: .write 9 i x :: .assign 10 :: .assign 11 :: .assign 12 ::
    (first ++ .test 4 true :: .read 5 (i + 1) y :: .assign 6 :: .read 7 i x :: second)

/-- The operations of a block whose test on line 8 fails. -/
def stopOps (i v : Nat) (parts : List Nat) (inner : List Op) : List Op :=
  .test 8 false :: .assign 14 :: (inner ++ [.write 22 i v, .output 23 parts])

theorem BlockVisits.push {σ : Nat → Nat} {first second : List Op} {u v : List (List Nat)}
    (a : BlockVisits σ first u) (b : BlockVisits σ second v) (i x y : Nat) :
    BlockVisits σ (pushOps i x y first second) (u ++ v) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  constructor
  · rw [← a1, ← b1]; simp [pushOps, outputs]
  · rw [List.filter_append, ← a2, ← b2]; simp [pushOps, outputsAt]
  · rw [List.filter_append, ← a3, ← b3]; simp [pushOps, outputsAt]
  · simp [pushOps, outputsAt, Op.line] at a4 b4 ⊢; omega
  · simp [pushOps, outputsAt, Op.line] at a5 b5 ⊢; omega

/-- Each relation of `BlockCounts` is linear, so it follows from the same relation for the two
sub-blocks and the nine operations around them. -/
local macro "from_parts" a:term:max b:term:max : tactic =>
  `(tactic| (have h1 := $a; have h2 := $b;
             simp [pushOps, Op.line, Op.isRead, Op.isWrite] <;> omega))

theorem BlockCounts.push {first second : List Op} (a : BlockCounts first)
    (b : BlockCounts second) (i x y : Nat) : BlockCounts (pushOps i x y first second) where
  cursor := by from_parts a.cursor b.cursor
  iterations := by from_parts a.iterations b.iterations
  head := by from_parts a.head b.head
  inner := by from_parts a.inner b.inner
  innerTest := by from_parts a.innerTest b.innerTest
  final := by from_parts a.final b.final
  slideTest := by from_parts a.slideTest b.slideTest
  slideBody := by from_parts a.slideBody b.slideBody
  initialise := by from_parts a.initialise b.initialise
  raw := by from_parts a.raw b.raw
  reads := by from_parts a.reads b.reads
  writes := by from_parts a.writes b.writes

theorem SlideCounts.stop {inner : List Op} (a : SlideCounts inner) (i v : Nat)
    (parts : List Nat) : BlockCounts (stopOps i v parts inner) := by
  obtain ⟨t, b, o, e, w, r, c⟩ := a
  constructor <;> simp [stopOps, Op.line, Op.isRead, Op.isWrite] <;> omega

theorem BlockVisits.stop {σ : Nat → Nat} {inner : List Op} (i v : Nat) {parts : List Nat}
    (hne : parts ≠ []) (hT : IsTerminal σ parts) (h18 : outputsAt 18 inner = outputs inner)
    (h23 : outputsAt 23 inner = []) (non : ∀ p ∈ outputs inner, IsNonterminal σ p)
    (fr : freq inner 18 = (outputs inner).length) (cnt : SlideCounts inner) :
    BlockVisits σ (stopOps i v parts inner) (outputs inner ++ [parts]) := by
  have last : ¬ IsNonterminal σ parts := fun hn =>
    (isNonterminal_iff_not_isTerminal σ hne).mp hn hT
  have none : (outputs inner).filter (IsTerminal σ ·) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    have h := non p hp
    simpa using (isNonterminal_iff_not_isTerminal σ
      (List.ne_nil_of_length_pos (by have := h.1; omega))).mp h
  have every : (outputs inner).filter (IsNonterminal σ ·) = outputs inner :=
    List.filter_eq_self.mpr fun p hp => by simpa using non p hp
  constructor
  · simp [stopOps, outputs]
  · rw [List.filter_append, every, ← h18]; simp [stopOps, outputsAt, last]
  · rw [List.filter_append, none]
    simpa [stopOps, outputsAt, hT] using h23
  · have : freq inner 18 = (outputsAt 18 inner).length := by rw [h18, fr]
    simpa [stopOps, outputsAt, Op.line] using this
  · have zero : freq inner 23 = 0 := cnt.other.2.2.2.2.2.2.2.2.2.2.2
    simp only [outputsAt] at h23
    simp [stopOps, outputsAt, Op.line, h23, zero]

/-- The main invariant. Let `front` be the parts before the cursor and x + y the remaining
total. From line 8, execution visits `front` followed by each member of S(x + y, x) in order
and then returns to line 4 with x + y in the cursor's cell. The cells before the cursor are
unchanged. Termination of the block is part of the statement, since both sides are the same
run. The hypothesis `hT` is what makes the last visit of the block terminal. -/
theorem block_run (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) (y : Nat) :
    ∀ (x : Nat) (front spare : List Nat) (log : List Op), 0 < x → x + y ≤ spare.length →
      IsTerminal σ (front ++ [x + y]) →
      ∃ spare' ops,
        resume σ x y (front.length + 1) ⟨(front ++ spare).toArray, log⟩ =
          mainLoop σ (front.length + 1)
            ⟨(front ++ (x + y) :: spare').toArray, ops.reverse ++ log⟩ ∧
        spare'.length + 1 = spare.length ∧
        BlockVisits σ ops ((ircs σ (x + y) x).map (front ++ ·)) ∧ BlockCounts ops := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x front spare log hx hroom hT
    have hs := hpos x hx
    have hss := hpos (σ x) hs
    obtain ⟨c, spare, rfl⟩ : ∃ c rest, spare = c :: rest :=
      List.exists_cons_of_length_pos (by omega)
    simp only [List.length_cons] at hroom
    by_cases h : σ x + σ (σ x) ≤ y
    · have t1 : σ x + (y - σ x) = y := by omega
      have t2 : x + 1 + (y - 1) = x + y := by omega
      have hT1 : IsTerminal σ ((front ++ [x]) ++ [σ x + (y - σ x)]) := by
        rw [t1, List.append_assoc]
        exact (isTerminal_append_pair σ front x y).mpr h
      obtain ⟨s1, o1, r1, l1, v1, c1⟩ := ih (y - σ x) (by omega) (σ x) (front ++ [x]) spare
        (.assign 12 :: .assign 11 :: .assign 10 :: .write 9 (front.length + 1) x ::
          .test 8 true :: log) hs (by omega) hT1
      rw [t1] at r1 v1
      obtain ⟨s2, o2, r2, l2, v2, c2⟩ := ih (y - 1) (by omega) (x + 1) front (x :: y :: s1)
        (.read 7 (front.length + 1) x :: .assign 6 :: .read 5 (front.length + 2) y ::
          .test 4 true :: (o1.reverse ++ .assign 12 :: .assign 11 :: .assign 10 ::
            .write 9 (front.length + 1) x :: .test 8 true :: log))
        (by omega) (by simp; omega) (by rw [t2]; exact hT)
      rw [t2] at r2 v2
      refine ⟨s2, pushOps (front.length + 1) x y o1 o2, ?_, by simp at l2 ⊢; omega, ?_,
        c1.push c2 _ _ _⟩
      · have first : resume σ x y (front.length + 1) ⟨(front ++ c :: spare).toArray, log⟩ =
            resume σ (σ x) (y - σ x) ((front ++ [x]).length + 1)
              ⟨((front ++ [x]) ++ spare).toArray, .assign 12 :: .assign 11 :: .assign 10 ::
                .write 9 (front.length + 1) x :: .test 8 true :: log⟩ := by
          rw [resume, descend, resume]
          simp [h, write_at, minus_run (show σ x ≤ y by omega)]
        have second := mainLoop_enter σ x y (by omega) front s1 (o1.reverse ++ .assign 12 ::
          .assign 11 :: .assign 10 :: .write 9 (front.length + 1) x :: .test 8 true :: log)
        rw [first, r1]
        simp at second ⊢
        rw [second]
        simpa [pushOps] using r2
      · rw [ircs_push σ hx (by omega), List.map_append, List.map_map]
        have e : (front ++ ·) ∘ (x :: ·) = ((front ++ [x]) ++ · : List Nat → List Nat) := by
          funext p; simp
        rw [e]
        exact v1.push v2 _ _ _
    · obtain ⟨x', y', c', s', ops, run, sum, len, vis, v18, v23, non, fr, cnt⟩ :=
        slide_run σ hpos hmono y x c front spare (.assign 14 :: .test 8 false :: log) hx
          (by omega) (by omega)
      refine ⟨s', stopOps (front.length + 1) (x + y) (front ++ [x + y]) ops, ?_,
        by simpa using len, ?_, cnt.stop _ _ _⟩
      · have out := output_at 23 (front ++ [x + y]) s'
        simp at out
        rw [resume, descend]
        simp [stopOps, h, run, sum, write_at, out]
      · rw [← vis]
        exact .stop _ _ (by simp) hT v18 v23 non fr cnt

/-! ## The whole run -/

/-- Lines 1–7: the initialisation and the head of the first iteration. -/
def prologue (n m : Nat) : List Op :=
  [.assign 1, .write 2 1 (m - 1), .write 3 2 (n - m + 1), .test 4 true,
    .read 5 2 (n - m + 1), .assign 6, .read 7 1 (m - 1)]

/-- The complete run is the prologue, one block and the failing test of line 4. -/
theorem run_block (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n)
    (cells : Array Nat) (hsize : max 2 n ≤ cells.size) :
    ∃ spare ops, run σ n m cells =
        some ⟨(n :: spare).toArray, (prologue n m ++ ops ++ [Op.test 4 false]).reverse⟩ ∧
      spare.length + 1 = cells.size ∧ BlockVisits σ ops (ircs σ n m) ∧ BlockCounts ops := by
  have total : m + (n - m) = n := by omega
  obtain ⟨c1, c2, rest, rfl⟩ := two_cells cells (by omega)
  simp at hsize
  obtain ⟨spare, ops, eq, len, vis, cnt⟩ := block_run σ hpos hmono (n - m) m []
    ((m - 1) :: (n - m + 1) :: rest) [.read 7 1 (m - 1), .assign 6, .read 5 2 (n - m + 1),
      .test 4 true, .write 3 2 (n - m + 1), .write 2 1 (m - 1), .assign 1] hm
    (by simp; omega) (Or.inl rfl)
  rw [total] at eq vis
  refine ⟨spare, ops, ?_, by simpa using len, by simpa using vis, cnt⟩
  have w1 := write_at 2 (m - 1) c1 [] (c2 :: rest)
  have w2 := write_at 3 (n - m + 1) c2 [m - 1] rest
  have enter := mainLoop_enter σ (m - 1) (n - m + 1) (by omega) [] rest
  simp [show m - 1 + 1 = m by omega] at w1 w2 enter eq
  simp [run, listing, prologue, minus_run hmn, minus_run (show 1 ≤ m by omega), w1, w2, enter,
    eq, mainLoop_halt]

/-- AccelGen halts, visits exactly the ordered enumeration of S(n, m), and separates it.
Line 18 visits the nonterminal compositions and line 23 the terminal ones. Any array with at
least max(2, n) cells will do, whatever it contains. -/
theorem run_exact (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n)
    (cells : Array Nat) (hsize : max 2 n ≤ cells.size) :
    ∃ final, run σ n m cells = some final ∧ outputs final.log = ircs σ n m ∧
      outputsAt 18 final.log = nonterminals σ n m ∧
      outputsAt 23 final.log = terminals σ n m ∧
      final.cells.size = cells.size ∧ final.cells[0]? = some n := by
  obtain ⟨spare, ops, eq, len, vis, _⟩ := run_block σ hpos hmono hm hmn cells hsize
  refine ⟨_, eq, ?_, ?_, ?_, by simpa using len, by simp⟩
  · rw [← vis.all]; simp [Memory.log, prologue, outputs]
  · rw [nonterminals, ← vis.nonterminal]; simp [Memory.log, prologue, outputsAt]
  · rw [terminals, ← vis.terminal]; simp [Memory.log, prologue, outputsAt]

/-- `the-alg-accel-gen-correctness`, lines 1737–1807. The run halts. Its visits are the
members of S(n, m), each exactly once, in strict lexicographic order. -/
theorem correct (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n)
    (cells : Array Nat) (hsize : max 2 n ≤ cells.size) :
    ∃ final, run σ n m cells = some final ∧
      (∀ p, p ∈ outputs final.log ↔ Bounded σ n m p) ∧
      (outputs final.log).Pairwise (List.Lex (· < ·)) ∧ (outputs final.log).Nodup := by
  obtain ⟨final, eq, vis, _⟩ := run_exact σ hpos hmono hm hmn cells hsize
  refine ⟨final, eq, ?_⟩
  rw [vis]
  exact ⟨mem_ircs_iff σ hpos n m hm, ircs_pairwise_lex σ hpos n m hm, ircs_nodup σ hpos n m hm⟩

end Thesis.AccelGen
