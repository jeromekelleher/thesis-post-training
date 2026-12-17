module

public import Thesis.PartitionAlgorithms.Enumeration
public import Thesis.PartitionAlgorithms.LogCosts

@[expose] public section

/-!
# AccelDesc, the algorithm of Zoghbi and Stojmenović (Chapter 5)

Source: `thesis/gap/gap.tex`. All counts are read off the log of an actual run.

| Source | Lines | Declarations |
|---|---|---|
| `alg-accel-desc` | 2583–2622 | `fillOnes`, `spread`, `finish`, `step`, `mainLoop`, `listing`, `run` |
| visits in reverse lexicographic order | 1390–1396 | `correct` |
| one transition, the two cases | 2624–2636 | `iteration`, `mainLoop_two`, `mainLoop_general` |
| meaning of q, and cells after k hold 1 | 2564–2567, 2667–2672 | `AtHead`, `AtHead.cells_spec` |
| the two visit statements | 2594, 2703–2705 | `visits_by_line` |
| `lem-freq-alg-accel-desc-q=q-1` | 2666–2675 | `freq_decrement` |
| `lem-freq-alg-accel-desc-q=q+1-e+…` | 2677–2690 | `freq_increments` |
| `the-trs-alg-accel-desc` | 2699–2710 | `total_reads` |
| `the-tws-alg-accel-desc` | 2712–2727 | `total_writes` |
| the last two totals without subtraction | 2699–2727 | `cost_equations` |
| the two branches on line 7 | 2650–2654 | `branch_counts` |
| the stated domain n ≥ 1 | 2588 | `one_execution`, `one_fault`, `run_one` |

Listing line numbers: 1 `k ← 1`, 2 `q ← 1`, 3 `d_2 … d_n ← 1 … 1`, 4 `d_1 ← n`, 5 visit `d_1`,
6 while `q ≠ 0`, 7 if `d_q = 2`, 8 `k ← k + 1`, 9 `d_q ← 1`, 10 `q ← q - 1`, 11 else,
12 `m ← d_q - 1`, 13 `n' ← k - q + 1`, 14 `d_q ← m`, 15 while `n' ≥ m`, 16 `q ← q + 1`,
17 `d_q ← m`, 18 `n' ← n' - m`, 19 end while, 20 if `n' = 0`, 21 `k ← q`, 22 else,
23 `k ← q + 1`, 24 if `n' > 1`, 25 `q ← q + 1`, 26 `d_q ← n'`, 27 end if, 28 end if, 29 end if,
30 visit `d_1 … d_k`, 31 end while.

Logging conventions.

* The test on line 7 reads `d_q`. It is logged as one read, whose value determines the outcome,
  so the frequency of line 7 is the number of times the line is executed.
* Line 3 is logged as n - 1 writes, one for each cell.

Errata and gaps.

* Line 2588 should require n ≥ 2. For n = 1 line 5 visits the composition 1 correctly, but then
  d_1 = 1 is not 2, so m = 0 on line 12. The loop on lines 15–19 subtracts 0 from n' and its
  test never fails. With unbounded storage it would run for ever. On a finite array it makes
  one iteration for every remaining cell, and then the write on line 17 falls outside the array
  (`one_execution`, `one_fault`). Hence `run 1 cells = none` for every array (`run_one`). That
  equation alone does not distinguish a fault from divergence.
* At n = 1 the printed formulas for the increments and for the writes are both -1, so no repair
  of the listing can satisfy them. The formula for the reads gives 0, but the listing reads
  twice before it enters the endless loop. The formula for the decrements gives 0, and indeed
  line 10 is not reached.
* Line 2610 (listing line 21) prints `k = q`. This is the assignment `k ← q`.
* Lines 2541–2542 call q the index of the largest non-1 value. It is the index of the smallest
  one, which is the rightmost, as line 2667 says.
* Lines 2652–2653 say that d_q = 2 occurs much more often than the other case. The two counts
  are p(n - 2) and p(n) - p(n - 2) - 1 (`branch_counts`). They are equal for 3 ≤ n ≤ 7, and at
  n = 8 they are 11 and 10. The remark concerns large n, and no such asymptotic statement is
  proved here.
* Lines 2570–2579 compare the number of writes with that of Knuth's algorithm. The thesis does
  not print that algorithm, and the comparison is not formalised.
-/

namespace Thesis.AccelDesc

open Thesis.Listing Thesis.PartitionAlgorithms

/-- The assignment on line 3: write 1 to the j cells from index i on. -/
def fillOnes (i : Nat) : Nat → Machine Unit
  | 0 => return ()
  | j + 1 => do
    writeCell 3 i 1
    fillOnes (i + 1) j

/-- The loop on lines 15–19. The result holds the final values of n' and q. -/
def spread (m n' q : Nat) : Machine (Nat × Nat) := do
  if ← test 15 (n' ≥ m) then
    let q ← assign 16 (q + 1)
    writeCell 17 q m
    let n' ← assign 18 (← minus n' m)
    spread m n' q
  else return (n', q)
partial_fixpoint

/-- Lines 20–28. The result holds the new values of k and q. -/
def finish (n' q : Nat) : Machine (Nat × Nat) := do
  if ← test 20 (n' = 0) then
    let k ← assign 21 q
    return (k, q)
  else
    let k ← assign 23 (q + 1)
    if ← test 24 (n' > 1) then
      let q ← assign 25 (q + 1)
      writeCell 26 q n'
      return (k, q)
    else return (k, q)

/-- Lines 7–29, one transition. The result holds the new values of k and q. -/
def step (k q : Nat) : Machine (Nat × Nat) := do
  if (← readCell 7 q) = 2 then
    let k ← assign 8 (k + 1)
    writeCell 9 q 1
    let q ← assign 10 (← minus q 1)
    return (k, q)
  else
    let m ← minus (← readCell 12 q) 1
    let n' ← assign 13 ((← minus k q) + 1)
    writeCell 14 q m
    let (n', q) ← spread m n' q
    finish n' q

/-- The main loop, lines 6–31. -/
def mainLoop (k q : Nat) : Machine Unit := do
  if ← test 6 (q ≠ 0) then
    let (k, q) ← step k q
    let _ ← output 30 k
    mainLoop k q
  else return ()
partial_fixpoint

/-- The listing. -/
def listing (n : Nat) : Machine Unit := do
  let k ← assign 1 1
  let q ← assign 2 1
  fillOnes 2 (n - 1)
  writeCell 4 1 n
  let _ ← output 5 1
  mainLoop k q

/-- Run the listing on an array with arbitrary initial contents. -/
def run (n : Nat) (cells : Array Nat) : Option Memory :=
  (listing n ⟨cells, []⟩).map (·.2)

/-- The rest of an iteration from line 15 onwards, followed by the rest of the main loop. -/
def resume (m n' q : Nat) : Machine Unit := do
  let (n', q) ← spread m n' q
  let (k, q) ← finish n' q
  let _ ← output 30 k
  mainLoop k q

theorem mainLoop_halt (k : Nat) (s : Memory) :
    mainLoop k 0 s = some ((), ⟨s.cells, .test 6 false :: s.newest⟩) := by
  rw [mainLoop]
  simp

/-- The special case for a last non-1 part equal to 2, lines 6–10 and 30. -/
def twoOps (i : Nat) (parts : List Nat) : List Op :=
  [.test 6 true, .read 7 i 2, .assign 8, .write 9 i 1, .assign 10, .output 30 parts]

theorem mainLoop_two (front : List Nat) (r s : Nat) (hr : s + 1 ≤ r) (spare : List Nat)
    (log : List Op) :
    mainLoop (front.length + 1 + s) (front.length + 1)
        ⟨(front ++ 2 :: (List.replicate r 1 ++ spare)).toArray, log⟩ =
      mainLoop (front.length + (s + 2)) front.length
        ⟨(front ++ 1 :: (List.replicate r 1 ++ spare)).toArray,
          (twoOps (front.length + 1) (front ++ List.replicate (s + 2) 1)).reverse ++ log⟩ := by
  obtain ⟨u, rfl⟩ : ∃ u, r = s + 1 + u := ⟨r - (s + 1), by omega⟩
  have cells : front ++ 1 :: (List.replicate (s + 1 + u) 1 ++ spare) =
      (front ++ List.replicate (s + 2) 1) ++ (List.replicate u 1 ++ spare) := by
    rw [← List.cons_append, ← List.replicate_succ, show s + 1 + u + 1 = (s + 2) + u by omega,
      List.append_assoc, ← List.append_assoc (List.replicate (s + 2) 1), ← List.replicate_add]
  have out := output_at 30 (front ++ List.replicate (s + 2) 1) (List.replicate u 1 ++ spare)
    (.assign 10 :: .write 9 (front.length + 1) 1 :: .assign 8 ::
      .read 7 (front.length + 1) 2 :: .test 6 true :: log)
  rw [← cells, List.length_append, List.length_replicate] at out
  conv_lhs => rw [mainLoop]
  simp [step, read_at, write_at, minus_run (show 1 ≤ front.length + 1 by omega),
    show front.length + 1 + s + 1 = front.length + (s + 2) by omega, out, twoOps]

/-- The head of the general case, lines 6–14. -/
def generalOps (i v : Nat) : List Op :=
  [.test 6 true, .read 7 i v, .read 12 i v, .assign 13, .write 14 i (v - 1)]

theorem mainLoop_general (front : List Nat) (v s : Nat) (hv : 3 ≤ v) (spare : List Nat)
    (log : List Op) :
    mainLoop (front.length + 1 + s) (front.length + 1) ⟨(front ++ v :: spare).toArray, log⟩ =
      resume (v - 1) (s + 1) (front.length + 1) ⟨(front ++ (v - 1) :: spare).toArray,
        (generalOps (front.length + 1) v).reverse ++ log⟩ := by
  rw [mainLoop, resume]
  simp [step, read_at, write_at, show v ≠ 2 by omega, minus_run (show 1 ≤ v by omega),
    minus_run (show front.length + 1 ≤ front.length + 1 + s by omega), generalOps,
    Option.bind_assoc]

/-! ## The block invariant -/

/-- Relations between the line frequencies of a block. The number e is 1 when the block starts
at line 15 instead of line 6, and c is the decrease of q over the block. The number of
compositions containing a 2 from which the block moves on is `two`. All relations are linear,
so they add up when blocks are joined. -/
structure BlockCounts (e c : Int) (two : Nat) (ops : List Op) : Prop where
  iterations : (freq ops 6 : Int) + e = freq ops 30
  branch : freq ops 7 = freq ops 10 + freq ops 14
  special : freq ops 8 = freq ops 10 ∧ freq ops 9 = freq ops 10
  general : freq ops 12 = freq ops 14 ∧ freq ops 13 = freq ops 14
  head : freq ops 6 = freq ops 7
  spreadTest : (freq ops 15 : Int) = freq ops 16 + freq ops 14 + e
  spreadBody : freq ops 17 = freq ops 16 ∧ freq ops 18 = freq ops 16
  finishTest : (freq ops 20 : Int) = freq ops 14 + e
  finishBranch : freq ops 21 + freq ops 23 = freq ops 20 ∧ freq ops 24 = freq ops 23
  part : freq ops 26 = freq ops 25
  cursor : (freq ops 16 : Int) + freq ops 25 + c = freq ops 10
  twos : freq ops 10 = two
  visits : freq ops 30 = (outputs ops).length
  initialise : freq ops 1 = 0 ∧ freq ops 2 = 0 ∧ freq ops 3 = 0 ∧ freq ops 4 = 0 ∧ freq ops 5 = 0
  reads : reads ops = freq ops 7 + freq ops 12
  raw : writes ops = writesOutside [3, 4] ops
  writes : writesOutside [3, 4] ops = freq ops 9 + freq ops 14 + freq ops 17 + freq ops 26
  lines : outputsAt 30 ops = outputs ops ∧ outputsAt 5 ops = []

theorem BlockCounts.append {e c e' c' : Int} {two two' : Nat} {a b : List Op}
    (ha : BlockCounts e c two a) (hb : BlockCounts e' c' two' b) :
    BlockCounts (e + e') (c + c') (two + two') (a ++ b) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
    b18, b19⟩ := hb
  constructor
  case visits => simp [a13, b13]
  case lines => simp [a18, a19, b18, b19]
  all_goals simp only [freq_append, reads_append, writes_append, writesOutside_append]; omega

theorem counts_two (i : Nat) (parts : List Nat) : BlockCounts 0 1 1 (twoOps i parts) := by
  constructor <;> simp [twoOps, Op.line, Op.isRead, Op.isWrite, outputs, outputsAt]

theorem counts_general (i v : Nat) : BlockCounts (-1) 0 0 (generalOps i v) := by
  constructor <;> simp [generalOps, Op.line, Op.isRead, Op.isWrite, outputs, outputsAt]

/-- One iteration of the loop on lines 15–19. -/
def spreadOps (i m : Nat) : List Op := [.test 15 true, .assign 16, .write 17 i m, .assign 18]

theorem counts_spread (i m : Nat) : BlockCounts 0 (-1) 0 (spreadOps i m) := by
  constructor <;> simp [spreadOps, Op.line, Op.isRead, Op.isWrite, outputs, outputsAt]

theorem twos_two (t : Nat) (ht : 2 ≤ t) : twos (descs (t - 2) 2) + 1 = twos (descs t 2) := by
  rw [twos_descs t 2 ht (by omega)]
  by_cases h : 2 ≤ t - 2
  · rw [twos_descs (t - 2) 2 h (by omega), P_step (n := t - 2) (m := 2) (by omega) h, P_one]
  · obtain h | h : t - 2 = 0 ∨ t - 2 = 1 := by omega
    · rw [h]; simp [twos]
    · rw [h, P_above (n := 1) (m := 2) (by omega), P_one]
      simp [twos, descs_above (n := 1) (m := 2) (by omega), descs_one]

/-- The outputs of a block are `front` followed by the listed compositions. -/
def Visits (front : List Nat) (L : List (List Nat)) (ops : List Op) : Prop :=
  outputs ops = L.map (front ++ ·)

theorem Visits.append {front : List Nat} {K L : List (List Nat)} {a b : List Op}
    (ha : Visits front K a) (hb : Visits front L b) : Visits front (K ++ L) (a ++ b) := by
  simp only [Visits] at *
  rw [outputs_append, ha, hb, List.map_append]

/-- The state at line 6 with last non-1 part v ≥ 2 and total t from v on. All compositions
below it are visited and q moves one place to the left. The hypothesis `general` is the block
started by the first write of the general case. -/
theorem step_block (front spare : List Nat) (v t r : Nat) (hv : 2 ≤ v) (hvt : v ≤ t)
    (hr : t ≤ r + 1) (log : List Op)
    (general : 3 ≤ v → ∀ log, ∃ ops,
      resume (v - 1) (t - (v - 1)) (front.length + 1)
          ⟨(front ++ (v - 1) :: (List.replicate r 1 ++ spare)).toArray, log⟩ =
        mainLoop (front.length + t) front.length
          ⟨(front ++ 1 :: (List.replicate r 1 ++ spare)).toArray, ops.reverse ++ log⟩ ∧
      Visits front (descs t (v - 1)) ops ∧ BlockCounts 1 1 (twos (descs t (v - 1))) ops) :
    ∃ ops, mainLoop (front.length + 1 + (t - v)) (front.length + 1)
          ⟨(front ++ v :: (List.replicate r 1 ++ spare)).toArray, log⟩ =
        mainLoop (front.length + t) front.length
          ⟨(front ++ 1 :: (List.replicate r 1 ++ spare)).toArray, ops.reverse ++ log⟩ ∧
      Visits front (descs t (v - 1)) ops ∧
      BlockCounts 0 1 (twos (descs t (v - 1)) + if v = 2 then 1 else 0) ops := by
  by_cases h2 : v = 2
  · subst h2
    refine ⟨twoOps (front.length + 1) (front ++ List.replicate t 1), ?_, ?_, ?_⟩
    · have := mainLoop_two front r (t - 2) (by omega) spare log
      rwa [show t - 2 + 2 = t by omega] at this
    · simp [Visits, outputs, twoOps, descs_one]
    · rw [twos_one]; exact counts_two _ _
  · obtain ⟨ops, eq, vis, cnt⟩ := general (by omega) ((generalOps (front.length + 1) v).reverse ++ log)
    refine ⟨generalOps (front.length + 1) v ++ ops, ?_, ?_, ?_⟩
    · rw [mainLoop_general front v (t - v) (by omega),
        show t - v + 1 = t - (v - 1) by omega, eq]
      simp
    · have := Visits.append (front := front) (K := []) (a := generalOps (front.length + 1) v)
        (by simp [Visits, outputs, generalOps]) vis
      simpa using this
    · have := (counts_general (front.length + 1) v).append cnt
      simpa [h2] using this

/-- Both block invariants. All cells after the live parts hold 1.

The first part starts at line 15 with remaining total t after `front`. Execution visits `front`
followed by each descending composition of t with parts at most m, and returns to line 6 with
the array as it was. The second part starts after one copy of m has already been written. -/
theorem blocks (t : Nat) :
    (∀ m, 2 ≤ m → ∀ (front spare : List Nat) (r : Nat) (log : List Op), t ≤ r →
      ∃ ops, resume m t front.length ⟨(front ++ (List.replicate r 1 ++ spare)).toArray, log⟩ =
          mainLoop (front.length + t) front.length
            ⟨(front ++ (List.replicate r 1 ++ spare)).toArray, ops.reverse ++ log⟩ ∧
        Visits front (descs t m) ops ∧ BlockCounts 1 0 (twos (descs t m)) ops) ∧
    (∀ m, 2 ≤ m → m ≤ t → ∀ (front spare : List Nat) (r : Nat) (log : List Op), t ≤ r + 1 →
      ∃ ops, resume m (t - m) (front.length + 1)
            ⟨(front ++ m :: (List.replicate r 1 ++ spare)).toArray, log⟩ =
          mainLoop (front.length + t) front.length
            ⟨(front ++ 1 :: (List.replicate r 1 ++ spare)).toArray, ops.reverse ++ log⟩ ∧
        Visits front (descs t m) ops ∧ BlockCounts 1 1 (twos (descs t m)) ops) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have second : ∀ m, 2 ≤ m → m ≤ t → ∀ (front spare : List Nat) (r : Nat) (log : List Op),
        t ≤ r + 1 → ∃ ops, resume m (t - m) (front.length + 1)
            ⟨(front ++ m :: (List.replicate r 1 ++ spare)).toArray, log⟩ =
          mainLoop (front.length + t) front.length
            ⟨(front ++ 1 :: (List.replicate r 1 ++ spare)).toArray, ops.reverse ++ log⟩ ∧
        Visits front (descs t m) ops ∧ BlockCounts 1 1 (twos (descs t m)) ops := by
      intro m
      induction m with
      | zero => omega
      | succ m ihm =>
        intro hm hmt front spare r log hr
        obtain ⟨o1, r1, v1, c1⟩ := (ih (t - (m + 1)) (by omega)).1 (m + 1) hm (front ++ [m + 1])
          spare r log (by omega)
        obtain ⟨o2, r2, v2, c2⟩ := step_block front spare (m + 1) t r hm hmt hr (o1.reverse ++ log)
          (fun h log => ihm (by omega) (by omega) front spare r log hr)
        refine ⟨o1 ++ o2, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton, List.append_assoc,
            List.singleton_append] at r1
          rw [r1, r2]
          simp
        · rw [descs_step (by omega) hmt]
          refine Visits.append ?_ v2
          rw [Visits, v1, List.map_map]
          congr 1
          funext p
          simp
        · have := c1.append c2
          rw [descs_step (by omega) hmt, twos_append]
          by_cases h2 : m + 1 = 2
          · obtain rfl : m = 1 := by omega
            have e := twos_two t (by omega)
            rw [twos_map_two]
            have one : twos (descs t 1) = 0 := twos_one t
            rw [descs_step (by omega) hmt, twos_append, twos_map_two] at e
            simp only [Nat.reduceAdd, Nat.add_one_sub_one, one, ↓reduceIte] at this e ⊢
            rw [show (descs (t - 2) 2).length + 0 = twos (descs (t - 2) 2) + (0 + 1) by omega]
            exact this
          · rw [twos_map_cons h2]
            simpa [h2] using this
    refine ⟨?_, second⟩
    intro m hm front spare r log hr
    by_cases h : m ≤ t
    · obtain ⟨u, rfl⟩ : ∃ u, r = u + 1 := ⟨r - 1, by omega⟩
      obtain ⟨o, eq, vis, cnt⟩ := second m hm h front spare u
        ((spreadOps (front.length + 1) m).reverse ++ log) (by omega)
      refine ⟨spreadOps (front.length + 1) m ++ o, ?_, ?_, ?_⟩
      · have first : resume m t front.length
              ⟨(front ++ (List.replicate (u + 1) 1 ++ spare)).toArray, log⟩ =
            resume m (t - m) (front.length + 1)
              ⟨(front ++ m :: (List.replicate u 1 ++ spare)).toArray,
                (spreadOps (front.length + 1) m).reverse ++ log⟩ := by
          rw [resume, spread, resume]
          simp [h, List.replicate_succ, write_at, minus_run h, spreadOps]
        rw [first, eq]
        simp [List.replicate_succ]
      · have := Visits.append (front := front) (K := []) (a := spreadOps (front.length + 1) m)
          (by simp [Visits, outputs, spreadOps]) vis
        simpa using this
      · simpa using (counts_spread (front.length + 1) m).append cnt
    · rw [descs_above (n := t) (m := m) (by omega)]
      by_cases h0 : t = 0
      · subst h0
        refine ⟨[.test 15 false, .test 20 true, .assign 21, .output 30 front], ?_, ?_, ?_⟩
        · have out := output_at 30 front (List.replicate r 1 ++ spare)
          rw [resume, spread]
          simp [show m ≠ 0 by omega, finish, out]
        · simp [Visits, outputs]
        · constructor <;> simp [twos, Op.line, Op.isRead, Op.isWrite, outputs, outputsAt]
      · obtain ⟨u, rfl⟩ : ∃ u, r = u + 1 := ⟨r - 1, by omega⟩
        by_cases h1 : t = 1
        · subst h1
          refine ⟨[.test 15 false, .test 20 false, .assign 23, .test 24 false,
            .output 30 (front ++ [1])], ?_, ?_, ?_⟩
          · have out := output_at 30 (front ++ [1]) (List.replicate u 1 ++ spare)
            simp at out
            rw [resume, spread]
            simp [show ¬ m ≤ 1 by omega, finish, List.replicate_succ, out]
          · simp [Visits, outputs, descs_one]
          · constructor <;> simp [twos, descs_one, Op.line, Op.isRead, Op.isWrite, outputs,
              outputsAt]
        · have out := output_at 30 (front ++ [t]) (List.replicate u 1 ++ spare)
          simp at out
          obtain ⟨o, eq, vis, cnt⟩ := step_block front spare t t u (by omega) (by omega)
            (by omega) (.output 30 (front ++ [t]) :: .write 26 (front.length + 1) t ::
              .assign 25 :: .test 24 true :: .assign 23 :: .test 20 false :: .test 15 false :: log)
            (fun _ log => second (t - 1) (by omega) (by omega) front spare u log (by omega))
          have lead : BlockCounts 1 (-1) 0 [.test 15 false, .test 20 false, .assign 23,
              .test 24 true, .assign 25, .write 26 (front.length + 1) t,
              .output 30 (front ++ [t])] := by
            constructor <;> simp [Op.line, Op.isRead, Op.isWrite, outputs, outputsAt]
          refine ⟨[.test 15 false, .test 20 false, .assign 23, .test 24 true, .assign 25,
            .write 26 (front.length + 1) t, .output 30 (front ++ [t])] ++ o, ?_, ?_, ?_⟩
          · have first : resume m t front.length
                  ⟨(front ++ (List.replicate (u + 1) 1 ++ spare)).toArray, log⟩ =
                mainLoop (front.length + 1) (front.length + 1)
                  ⟨(front ++ t :: (List.replicate u 1 ++ spare)).toArray,
                    .output 30 (front ++ [t]) :: .write 26 (front.length + 1) t :: .assign 25 ::
                      .test 24 true :: .assign 23 :: .test 20 false :: .test 15 false :: log⟩ := by
              rw [resume, spread]
              simp [show ¬ m ≤ t by omega, finish, h0, show 1 < t by omega, List.replicate_succ,
                write_at, out]
            simp only [Nat.sub_self, Nat.add_zero] at eq
            rw [first, eq]
            simp [List.replicate_succ]
          · rw [descs_self (by omega)]
            exact Visits.append (K := [[t]]) (by simp [Visits, outputs]) vis
          · have e : twos (descs t t) = 0 + (twos (descs t (t - 1)) + if t = 2 then 1 else 0) := by
              rw [descs_self (by omega), twos, List.countP_cons, twos]
              simp [eq_comm]
            rw [e]
            exact lead.append cnt

/-! ## The whole run -/

/-- The operations of line 3. -/
def onesOps (i : Nat) : Nat → List Op
  | 0 => []
  | j + 1 => .write 3 i 1 :: onesOps (i + 1) j

theorem freq_onesOps (i j line : Nat) :
    freq (onesOps i j) line = if line = 3 then j else 0 := by
  induction j generalizing i with
  | zero => simp [onesOps]
  | succ j ih =>
    by_cases h : line = 3
    · subst h; simp [onesOps, ih, Op.line]
    · simp [onesOps, ih, Op.line, h, eq_comm (b := line)]

theorem reads_onesOps (i j : Nat) : reads (onesOps i j) = 0 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simp [onesOps, ih, Op.isRead]

theorem writes_onesOps (i j : Nat) : writes (onesOps i j) = j := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simp [onesOps, ih, Op.isWrite]

theorem writesOutside_onesOps (i j : Nat) : writesOutside [3, 4] (onesOps i j) = 0 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simp [onesOps, ih, Op.line]

theorem outputs_onesOps (i j : Nat) : outputs (onesOps i j) = [] := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simpa [onesOps, outputs] using ih (i + 1)

theorem outputsAt_onesOps (i j line : Nat) : outputsAt line (onesOps i j) = [] := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simpa [onesOps, outputsAt] using ih (i + 1)

theorem fillOnes_run (j : Nat) : ∀ (front spare : List Nat) (log : List Op), j ≤ spare.length →
    fillOnes (front.length + 1) j ⟨(front ++ spare).toArray, log⟩ =
      some ((), ⟨(front ++ (List.replicate j 1 ++ spare.drop j)).toArray,
        (onesOps (front.length + 1) j).reverse ++ log⟩) := by
  induction j with
  | zero => intro front spare log _; simp [fillOnes, onesOps]
  | succ j ih =>
    intro front spare log h
    obtain ⟨c, spare, rfl⟩ : ∃ c rest, spare = c :: rest :=
      List.exists_cons_of_length_pos (by omega)
    have next := ih (front ++ [1]) spare (.write 3 (front.length + 1) 1 :: log)
      (by simpa using h)
    simp at next
    simp [fillOnes, write_at, next, onesOps, List.replicate_succ]

/-- Line frequencies and the read and write totals, for a run which visits c compositions, of
which w contain a 2. The equations avoid truncated subtraction.

Lines 1–14, 20 and 30 have exact values in terms of n, c and w. For lines 16 and 25 only the
sum is determined, and likewise for lines 21 and 23. Lines 15, 17, 18, 24 and 26 are given
relative to those four. The thesis uses only the sums. The value for line 3 counts the cells
written, n - 1, and not the single execution of the statement. Lines 11, 19, 22, 27, 28, 29 and
31 execute nothing. -/
structure Frequencies (n c w : Nat) (log : List Op) : Prop where
  initialise : freq log 1 = 1 ∧ freq log 2 = 1 ∧ freq log 3 + 1 = n ∧ freq log 4 = 1 ∧
    freq log 5 = 1
  mainTest : freq log 6 = c
  branch : freq log 7 + 1 = c
  special : freq log 8 = w ∧ freq log 9 = w
  decrement : freq log 10 = w
  general : freq log 12 + w + 1 = c ∧ freq log 13 + w + 1 = c ∧ freq log 14 + w + 1 = c
  spreadTest : freq log 15 + w + 1 = freq log 16 + c
  spreadBody : freq log 17 = freq log 16 ∧ freq log 18 = freq log 16
  finishTest : freq log 20 + w + 1 = c
  finishBranch : freq log 21 + freq log 23 + w + 1 = c ∧ freq log 24 = freq log 23
  part : freq log 26 = freq log 25
  increments : freq log 16 + freq log 25 + 1 = w
  visit : freq log 30 + 1 = c
  reads : reads log + w + 2 = 2 * c
  mainWrites : writesOutside [3, 4] log + 2 = c + w
  writes : writes log + 2 = c + w + n

/-- For n ≥ 2, AccelDesc halts on any array with at least n cells. It visits the descending
compositions of n in reverse lexicographic order, and its log has the stated frequencies. -/
theorem run_exact {n : Nat} (hn : 2 ≤ n) (cells : Array Nat) (hsize : n ≤ cells.size) :
    ∃ final, run n cells = some final ∧ outputs final.log = descs n n ∧
      outputsAt 5 final.log = [[n]] ∧ outputsAt 30 final.log = descs n (n - 1) ∧
      final.cells.size = cells.size ∧
      Frequencies n (partitionCount n) (partitionCount ((n : Int) - 2)) final.log := by
  obtain ⟨l⟩ := cells
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, l = c :: rest :=
    List.exists_cons_of_length_pos (by simp at hsize; omega)
  simp at hsize
  have init := fillOnes_run (n - 1) [c] rest [.assign 2, .assign 1] (by omega)
  have w := write_at 4 n c [] (List.replicate (n - 1) 1 ++ rest.drop (n - 1))
  have out := output_at 5 [n] (List.replicate (n - 1) 1 ++ rest.drop (n - 1))
  obtain ⟨ops, eq, vis, cnt⟩ := step_block [] (rest.drop (n - 1)) n n (n - 1) hn (by omega)
    (by omega) (.output 5 [n] :: .write 4 1 n :: ((onesOps 2 (n - 1)).reverse ++
      [.assign 2, .assign 1]))
    (fun _ log => (blocks n).2 (n - 1) (by omega) (by omega) [] _ (n - 1) log (by omega))
  simp at init w out eq
  have vis : outputs ops = descs n (n - 1) := by simpa [Visits] using vis
  have count : (outputs ops).length + 1 = partitionCount n := by
    rw [vis, ← P_self, P, descs_self (by omega)]; rfl
  have two : twos (descs n (n - 1)) + (if n = 2 then 1 else 0) =
      partitionCount ((n : Int) - 2) := by
    rw [← twos_in_partitions hn, descs_self (by omega), twos, twos, List.countP_cons]
    simp [eq_comm]
  rw [two] at cnt
  generalize partitionCount ((n : Int) - 2) = p2 at cnt ⊢
  generalize partitionCount (n : Int) = p0 at count ⊢
  have o3 := outputs_onesOps 2 (n - 1)
  refine ⟨⟨(1 :: (List.replicate (n - 1) 1 ++ rest.drop (n - 1))).toArray, (.assign 1 ::
    .assign 2 :: (onesOps 2 (n - 1) ++ .write 4 1 n :: .output 5 [n] ::
      (ops ++ [Op.test 6 false]))).reverse⟩, ?_, ?_, ?_, ?_, by simp; omega, ?_⟩
  · simp [run, listing, init, w, out, eq, mainLoop_halt]
  · rw [descs_self (by omega), ← vis]
    simp only [outputs] at o3
    simp [Memory.log, outputs, o3]
  · have o5 := outputsAt_onesOps 2 (n - 1) 5
    have none := cnt.lines.2
    simp only [outputsAt] at o5 none
    simp [Memory.log, outputsAt, o5, none]
  · have o30 := outputsAt_onesOps 2 (n - 1) 30
    have all := cnt.lines.1.trans vis
    simp only [outputsAt] at o30 all
    simp [Memory.log, outputsAt, o30, all]
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
    b18, b19⟩ := cnt
    rw [Memory.log, List.reverse_reverse]
    constructor <;> simp [freq_onesOps, reads_onesOps, writes_onesOps, writesOutside_onesOps,
      Op.line, Op.isRead, Op.isWrite] <;> omega

section
variable {n : Nat} (hn : 2 ≤ n) (cells : Array Nat) (hsize : n ≤ cells.size)
include hn hsize

/-- AccelDesc visits every descending composition of n once, in reverse lexicographic order. -/
theorem correct :
    ∃ final, run n cells = some final ∧ (∀ p, p ∈ outputs final.log ↔ IsDescending n p) ∧
      (outputs final.log).Pairwise (fun a b => List.Lex (· < ·) b a) ∧
      (outputs final.log).Nodup ∧ (outputs final.log).length = partitionCount n := by
  obtain ⟨final, eq, vis, _⟩ := run_exact hn cells hsize
  refine ⟨final, eq, ?_⟩
  rw [vis]
  exact ⟨fun p => (isDescending_iff_mem n p).symm, descs_pairwise n n, descs_nodup n n, P_self n⟩

/-- Lines 2703–2705. Line 5 visits only the composition n, and line 30 visits all the other
descending compositions, in order. -/
theorem visits_by_line :
    ∃ final, run n cells = some final ∧ outputsAt 5 final.log = [[n]] ∧
      outputsAt 30 final.log = descs n (n - 1) := by
  obtain ⟨final, eq, _, five, thirty, _⟩ := run_exact hn cells hsize
  exact ⟨final, eq, five, thirty⟩

/-- `lem-freq-alg-accel-desc-q=q-1`, lines 2666–2675. By `iteration`, line 10 is executed for
exactly those compositions which contain a 2. -/
theorem freq_decrement :
    ∃ final, run n cells = some final ∧ freq final.log 10 = partitionCount ((n : Int) - 2) := by
  obtain ⟨final, eq, _, _, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, f.decrement⟩

/-- `lem-freq-alg-accel-desc-q=q+1-e+freq-alg-accel-desc-q=q+1-p`, lines 2677–2690. -/
theorem freq_increments :
    ∃ final, run n cells = some final ∧
      freq final.log 16 + freq final.log 25 = partitionCount ((n : Int) - 2) - 1 := by
  obtain ⟨final, eq, _, _, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, by have := f.increments; omega⟩

/-- How often each branch of line 7 is taken. Line 10 belongs to the case d_q = 2 and line 12
to the other case. -/
theorem branch_counts :
    ∃ final, run n cells = some final ∧ freq final.log 10 = partitionCount ((n : Int) - 2) ∧
      freq final.log 12 + partitionCount ((n : Int) - 2) + 1 = partitionCount n := by
  obtain ⟨final, eq, _, _, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, f.decrement, f.general.1⟩

/-- `the-trs-alg-accel-desc`, lines 2699–2710. -/
theorem total_reads :
    ∃ final, run n cells = some final ∧
      reads final.log = 2 * partitionCount n - partitionCount ((n : Int) - 2) - 2 := by
  obtain ⟨final, eq, _, _, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, by have := f.reads; omega⟩

/-- `the-tws-alg-accel-desc`, lines 2712–2727, excluding the initialisation on lines 3 and 4.
The second count includes their n writes. -/
theorem total_writes :
    ∃ final, run n cells = some final ∧
      writesOutside [3, 4] final.log = partitionCount n + partitionCount ((n : Int) - 2) - 2 ∧
      writes final.log = partitionCount n + partitionCount ((n : Int) - 2) + n - 2 := by
  obtain ⟨final, eq, _, _, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, by have := f.mainWrites; omega, by have := f.writes; omega⟩

/-- The read and write totals as equations without subtraction. They show that the natural
number subtractions in `total_reads` and `total_writes` are never truncated. -/
theorem cost_equations :
    ∃ final, run n cells = some final ∧
      reads final.log + partitionCount ((n : Int) - 2) + 2 = 2 * partitionCount n ∧
      writesOutside [3, 4] final.log + 2 =
        partitionCount n + partitionCount ((n : Int) - 2) ∧
      writes final.log + 2 = partitionCount n + partitionCount ((n : Int) - 2) + n := by
  obtain ⟨final, eq, _, _, _, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, eq, f.reads, f.mainWrites, f.writes⟩

end

/-! ## The state at the head of the main loop -/

/-- The state on line 6 when the array holds the composition `parts`. The first q parts are at
least 2, the other k - q parts are 1, and every cell from q + 1 to n holds 1. -/
def AtHead (n k q : Nat) (cells : Array Nat) (parts : List Nat) : Prop :=
  ∃ front spare r, cells = (front ++ (List.replicate r 1 ++ spare)).toArray ∧
    front.length = q ∧ (∀ x ∈ front, 2 ≤ x) ∧ q ≤ k ∧ k ≤ q + r ∧ n ≤ q + r ∧
    parts = front ++ List.replicate (k - q) 1 ∧ IsDescending n parts

/-- Lines 2564–2567 and 2667–2672, read off the array. The composition is `d_1 … d_k`. Every
cell from q + 1 to n holds 1, in particular every cell after k. If q ≠ 0 then d_q is the
smallest part other than 1, and d_q = 2 exactly when the composition contains a 2. -/
theorem AtHead.cells_spec {n k q : Nat} {cells : Array Nat} {parts : List Nat}
    (h : AtHead n k q cells parts) :
    parts = cells.toList.take k ∧ (∀ i, q < i → i ≤ n → cells[i - 1]? = some 1) ∧
      (0 < q → ∃ v, cells[q - 1]? = some v ∧ 2 ≤ v ∧ v ∈ parts ∧
        (∀ x ∈ parts, x ≠ 1 → v ≤ x) ∧ (v = 2 ↔ 2 ∈ parts)) := by
  obtain ⟨front, spare, r, rfl, rfl, big, hqk, hkr, hnr, rfl, _, sorted, _⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · change _ = (front ++ (List.replicate r 1 ++ spare)).take k
    rw [List.take_append, List.take_of_length_le hqk, List.take_append]
    simp [List.take_replicate, show min (k - front.length) r = k - front.length by omega,
      show k - front.length - r = 0 by omega]
  · intro i hi hin
    simp only [List.getElem?_toArray]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_replicate, ite_eq_left (by omega)]
  · intro hq
    obtain ⟨front, v, rfl⟩ : ∃ l v, front = l ++ [v] :=
      ⟨front.dropLast, front.getLast (List.ne_nil_of_length_pos hq),
        (List.dropLast_append_getLast _).symm⟩
    have hv : 2 ≤ v := big v (by simp)
    have least : ∀ x ∈ (front ++ [v]) ++ List.replicate (k - (front ++ [v]).length) 1,
        x ≠ 1 → v ≤ x := by
      intro x hx ne
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · rw [List.pairwise_append, List.pairwise_append] at sorted
          exact sorted.1.2.2 x hx v (by simp)
        · exact (List.mem_singleton.mp hx).ge
      · exact absurd (List.eq_of_mem_replicate hx) ne
    refine ⟨v, by simp, hv, by simp, least, ?_⟩
    constructor
    · rintro rfl; simp
    · intro two
      exact Nat.le_antisymm (least 2 two (by omega)) hv

theorem sorted_ones {front : List Nat} (sorted : front.Pairwise (· ≥ ·))
    (big : ∀ x ∈ front, 2 ≤ x) (j : Nat) :
    (front ++ List.replicate j 1).Pairwise (· ≥ ·) ∧
      ∀ x ∈ front ++ List.replicate j 1, 0 < x := by
  refine ⟨List.pairwise_append.mpr ⟨sorted, List.pairwise_replicate.mpr (by simp), ?_⟩, ?_⟩
  · intro x hx y hy
    have := big x hx
    have := List.eq_of_mem_replicate hy
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := big x hx; omega
    · have := List.eq_of_mem_replicate hx; omega

/-- From line 15 with remaining total t, the next visit is a descending composition of n, and
the invariant holds when control returns to line 6. -/
theorem resume_head (n m : Nat) (hm : 2 ≤ m) (t : Nat) :
    ∀ (front spare : List Nat) (r : Nat) (log : List Op), t ≤ r → n ≤ front.length + r →
      front.sum + t = n → front.Pairwise (· ≥ ·) → (∀ x ∈ front, m ≤ x) →
      ∃ k' q' cells' parts' ops,
        resume m t front.length ⟨(front ++ (List.replicate r 1 ++ spare)).toArray, log⟩ =
          mainLoop k' q' ⟨cells', ops.reverse ++ log⟩ ∧
        AtHead n k' q' cells' parts' ∧ outputs ops = [parts'] ∧ freq ops 6 = 0 ∧
        freq ops 10 = 0 := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro front spare r log hr hn total sorted big
    have big2 : ∀ x ∈ front, 2 ≤ x := fun x hx => Nat.le_trans hm (big x hx)
    by_cases h : m ≤ t
    · obtain ⟨u, rfl⟩ : ∃ u, r = u + 1 := ⟨r - 1, by omega⟩
      obtain ⟨k', q', cells', parts', ops, eq, inv, out, f6, f10⟩ :=
        ih (t - m) (by omega) (front ++ [m]) spare u
          ((spreadOps (front.length + 1) m).reverse ++ log) (by omega) (by simp; omega)
          (by simp; omega)
          (List.pairwise_append.mpr ⟨sorted, by simp, fun x hx y hy => by
            rw [List.mem_singleton.mp hy]; exact big x hx⟩)
          (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact big x hx
            · exact (List.mem_singleton.mp hx).ge)
      refine ⟨k', q', cells', parts', spreadOps (front.length + 1) m ++ ops, ?_, inv, ?_, ?_, ?_⟩
      · have first : resume m t front.length
              ⟨(front ++ (List.replicate (u + 1) 1 ++ spare)).toArray, log⟩ =
            resume m (t - m) (front.length + 1)
              ⟨(front ++ m :: (List.replicate u 1 ++ spare)).toArray,
                (spreadOps (front.length + 1) m).reverse ++ log⟩ := by
          rw [resume, spread, resume]
          simp [h, List.replicate_succ, write_at, minus_run h, spreadOps]
        simp only [List.length_append, List.length_singleton, List.append_assoc,
          List.singleton_append] at eq
        rw [first, eq]
        simp
      · rw [outputs_append, out]; simp [outputs, spreadOps]
      · simp [spreadOps, Op.line, f6]
      · simp [spreadOps, Op.line, f10]
    · by_cases h0 : t = 0
      · subst h0
        refine ⟨front.length, front.length, _, front,
          [.test 15 false, .test 20 true, .assign 21, .output 30 front], ?_,
          ⟨front, spare, r, rfl, rfl, big2, Nat.le_refl _, by omega, hn, by simp,
            by simpa using total, sorted, fun x hx => by have := big2 x hx; omega⟩, by simp [outputs], by simp [Op.line],
          by simp [Op.line]⟩
        have out := output_at 30 front (List.replicate r 1 ++ spare)
        rw [resume, spread]
        simp [show m ≠ 0 by omega, finish, out]
      · obtain ⟨u, rfl⟩ : ∃ u, r = u + 1 := ⟨r - 1, by omega⟩
        by_cases h1 : t = 1
        · subst h1
          have ones := sorted_ones sorted big2 1
          refine ⟨front.length + 1, front.length, _, front ++ [1],
            [.test 15 false, .test 20 false, .assign 23, .test 24 false,
              .output 30 (front ++ [1])], ?_,
            ⟨front, spare, u + 1, rfl, rfl, big2, by omega, by omega, hn, by simp,
              by simpa using total, ones.1, ones.2⟩,
            by simp [outputs], by simp [Op.line], by simp [Op.line]⟩
          have out := output_at 30 (front ++ [1]) (List.replicate u 1 ++ spare)
          simp at out
          rw [resume, spread]
          simp [show ¬ m ≤ 1 by omega, finish, List.replicate_succ, out]
        · have sorted' : (front ++ [t]).Pairwise (· ≥ ·) :=
            List.pairwise_append.mpr ⟨sorted, by simp, fun x hx y hy => by
              rw [List.mem_singleton.mp hy]; have := big x hx; omega⟩
          have big' : ∀ x ∈ front ++ [t], 2 ≤ x := fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact big2 x hx
            · rw [List.mem_singleton.mp hx]; omega
          refine ⟨front.length + 1, front.length + 1,
            (front ++ t :: (List.replicate u 1 ++ spare)).toArray, front ++ [t],
            [.test 15 false, .test 20 false, .assign 23, .test 24 true, .assign 25,
              .write 26 (front.length + 1) t, .output 30 (front ++ [t])], ?_,
            ⟨front ++ [t], spare, u, by simp, by simp, big', by omega, by omega, by omega, by simp,
              by simpa using total, sorted', fun x hx => by have := big' x hx; omega⟩,
            by simp [outputs], by simp [Op.line], by simp [Op.line]⟩
          have out := output_at 30 (front ++ [t]) (List.replicate u 1 ++ spare)
          simp at out
          rw [resume, spread]
          simp [show ¬ m ≤ t by omega, finish, h0, show 1 < t by omega, List.replicate_succ,
            write_at, out]

/-- Lines 1–5 establish the invariant with the composition n. -/
theorem listing_head {n : Nat} (hn : 2 ≤ n) (cells : Array Nat) (hsize : n ≤ cells.size) :
    ∃ cells' ops, listing n ⟨cells, []⟩ = mainLoop 1 1 ⟨cells', ops.reverse⟩ ∧
      AtHead n 1 1 cells' [n] ∧ outputs ops = [[n]] ∧ freq ops 6 = 0 ∧ freq ops 10 = 0 := by
  obtain ⟨l⟩ := cells
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, l = c :: rest :=
    List.exists_cons_of_length_pos (by simp at hsize; omega)
  simp at hsize
  have init := fillOnes_run (n - 1) [c] rest [.assign 2, .assign 1] (by omega)
  have w := write_at 4 n c [] (List.replicate (n - 1) 1 ++ rest.drop (n - 1))
  have out := output_at 5 [n] (List.replicate (n - 1) 1 ++ rest.drop (n - 1))
  simp at init w out
  have none := outputs_onesOps 2 (n - 1)
  simp only [outputs] at none
  refine ⟨(n :: (List.replicate (n - 1) 1 ++ rest.drop (n - 1))).toArray,
    .assign 1 :: .assign 2 :: (onesOps 2 (n - 1) ++ [.write 4 1 n, .output 5 [n]]), ?_,
    ⟨[n], rest.drop (n - 1), n - 1, by simp, by simp, by simpa using hn, by omega, by omega,
      by omega, by simp, by simp, by simp, by simp; omega⟩, ?_, ?_, ?_⟩
  · simp [listing, init, w, out]
  · simp [outputs, none]
  · simp [freq_onesOps, Op.line]
  · simp [freq_onesOps, Op.line]

/-- Lines 2626–2632 and 2667–2672. If q ≠ 0, one iteration of the main loop visits exactly one
further composition and restores the invariant. It executes line 10 exactly once if the
composition held at its start contains a 2, and not at all otherwise. -/
theorem iteration {n k q : Nat} {s : Memory} {parts : List Nat}
    (h : AtHead n k q s.cells parts) (hq : 0 < q) :
    ∃ k' q' cells' parts' ops,
      mainLoop k q s = mainLoop k' q' ⟨cells', ops.reverse ++ s.newest⟩ ∧
      AtHead n k' q' cells' parts' ∧ outputs ops = [parts'] ∧ freq ops 6 = 1 ∧
      freq ops 10 = if 2 ∈ parts then 1 else 0 := by
  obtain ⟨cells, log⟩ := s
  have two := h.cells_spec.2.2 hq
  obtain ⟨front, spare, r, hc, hl, big, hqk, hkr, hnr, rfl, total, sorted, _⟩ := h
  simp only at hc
  subst hc hl
  obtain ⟨front, v, rfl⟩ : ∃ l v, front = l ++ [v] :=
    ⟨front.dropLast, front.getLast (List.ne_nil_of_length_pos hq),
      (List.dropLast_append_getLast _).symm⟩
  have hv : 2 ≤ v := big v (by simp)
  have big' : ∀ x ∈ front, 2 ≤ x := fun x hx => big x (by simp [hx])
  obtain ⟨w, hw, _, _, _, iff⟩ := two
  obtain rfl : v = w := by simpa using hw
  obtain ⟨mono, _, above⟩ := List.pairwise_append.mp (List.pairwise_append.mp sorted).1
  have above : ∀ x ∈ front, v ≤ x := fun x hx => above x hx v (by simp)
  simp only [List.length_append, List.length_singleton] at hqk hkr hnr iff total ⊢
  obtain ⟨j, rfl⟩ : ∃ j, k = front.length + 1 + j := ⟨k - (front.length + 1), by omega⟩
  simp only [Nat.add_sub_cancel_left] at iff total ⊢
  have total : front.sum + v + j = n := by simpa [Nat.add_assoc] using total
  have long : 2 * front.length ≤ front.sum := by
    have := List.length_nsmul_le_sum front 2 big'
    simpa [Nat.mul_comm] using this
  by_cases h2 : v = 2
  · subst h2
    have ones := sorted_ones mono big' (j + 2)
    refine ⟨front.length + (j + 2), front.length,
      (front ++ 1 :: (List.replicate r 1 ++ spare)).toArray, front ++ List.replicate (j + 2) 1,
      twoOps (front.length + 1) (front ++ List.replicate (j + 2) 1), ?_,
      ⟨front, spare, r + 1, by simp [List.replicate_succ], rfl, big', by omega, by omega,
        by omega, by simp, by simp; omega, ones.1, ones.2⟩,
      by simp [twoOps, outputs], by simp [twoOps, Op.line], ?_⟩
    · have := mainLoop_two front r j (by omega) spare log
      simpa using this
    · rw [ite_eq_left (iff.mp rfl)]; simp [twoOps, Op.line]
  · obtain ⟨k', q', cells', parts', ops, eq, inv, out, f6, f10⟩ :=
      resume_head n (v - 1) (by omega) (j + 1) (front ++ [v - 1]) spare r
        ((generalOps (front.length + 1) v).reverse ++ log) (by omega) (by simp; omega)
        (by simp; omega)
        (List.pairwise_append.mpr ⟨mono, by simp, fun x hx y hy => by
          rw [List.mem_singleton.mp hy]; have := above x hx; omega⟩)
        (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · have := above x hx; omega
          · exact (List.mem_singleton.mp hx).ge)
    refine ⟨k', q', cells', parts', generalOps (front.length + 1) v ++ ops, ?_, inv, ?_, ?_, ?_⟩
    · have := mainLoop_general front v j (by omega) (List.replicate r 1 ++ spare) log
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at eq ⊢
      rw [this, eq]
      simp
    · rw [outputs_append, out]; simp [outputs, generalOps]
    · simp [generalOps, Op.line, f6]
    · rw [ite_eq_right fun c => h2 (iff.mpr c)]; simp [generalOps, Op.line, f10]

/-! ## The case n = 1 -/

/-- With m = 0, one iteration of the loop on lines 15–19 advances q, writes 0 and leaves n'
unchanged. The test on line 15 succeeds again afterwards. -/
theorem resume_zero_step (n' c : Nat) (front spare : List Nat) (log : List Op) :
    resume 0 n' front.length ⟨(front ++ c :: spare).toArray, log⟩ =
      resume 0 n' (front.length + 1) ⟨(front ++ 0 :: spare).toArray,
        (spreadOps (front.length + 1) 0).reverse ++ log⟩ := by
  conv_lhs => rw [resume, spread]
  rw [resume]
  simp [write_at, minus_run (Nat.zero_le n'), spreadOps]

/-- With m = 0, the loop on lines 15–19 makes j iterations whenever j cells remain. -/
theorem resume_zero_run (n' j : Nat) : ∀ (front spare : List Nat) (log : List Op),
    j ≤ spare.length →
    ∃ ops, resume 0 n' front.length ⟨(front ++ spare).toArray, log⟩ =
        resume 0 n' (front.length + j)
          ⟨(front ++ (List.replicate j 0 ++ spare.drop j)).toArray, ops.reverse ++ log⟩ ∧
      outputs ops = [] ∧ reads ops = 0 ∧ freq ops 10 = 0 ∧ freq ops 16 = j := by
  induction j with
  | zero => intro front spare log _; exact ⟨[], by simp, rfl, rfl, rfl, rfl⟩
  | succ j ih =>
    intro front spare log h
    obtain ⟨c, spare, rfl⟩ : ∃ c rest, spare = c :: rest :=
      List.exists_cons_of_length_pos (by omega)
    obtain ⟨ops, eq, out, rd, f10, f16⟩ := ih (front ++ [0]) spare
      ((spreadOps (front.length + 1) 0).reverse ++ log) (by simpa using h)
    refine ⟨spreadOps (front.length + 1) 0 ++ ops, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at eq
      rw [resume_zero_step, eq]
      simp [List.replicate_succ, Nat.add_assoc, Nat.add_comm 1 j]
    · rw [outputs_append, out]; simp [outputs, spreadOps]
    · simp [spreadOps, Op.isRead, rd]
    · simp [spreadOps, Op.line, f10]
    · simp [spreadOps, Op.line, f16]

/-- Erratum witness for line 2588: the execution for n = 1. Line 5 visits the composition 1. The
listing then reads d_1 twice and enters the loop on lines 15–19 with m = 0. For every
j < size it completes j iterations of that loop, without visiting anything else. As the array
may be arbitrarily large, no bound on the number of iterations exists. -/
theorem one_execution (cells : Array Nat) (j : Nat) (hj : j < cells.size) :
    ∃ cells' ops, listing 1 ⟨cells, []⟩ = resume 0 1 (1 + j) ⟨cells', ops.reverse⟩ ∧
      cells'.size = cells.size ∧ outputs ops = [[1]] ∧ reads ops = 2 ∧ freq ops 10 = 0 ∧
      freq ops 16 = j := by
  obtain ⟨l⟩ := cells
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, l = c :: rest :=
    List.exists_cons_of_length_pos (by simp at hj; omega)
  simp at hj
  have w := write_at 4 1 c [] rest
  have out := output_at 5 [1] rest
  have r := read_at (v := 1) (front := []) (spare := rest)
  have w' := write_at 14 0 1 [] rest
  simp at w out r w'
  obtain ⟨ops, eq, none, rd, f10, f16⟩ := resume_zero_run 1 j [0] rest
    [.write 14 1 0, .assign 13, .read 12 1 1, .read 7 1 1, .test 6 true, .output 5 [1],
      .write 4 1 1, .assign 2, .assign 1] (by omega)
  have start : listing 1 ⟨(c :: rest).toArray, []⟩ = resume 0 1 1 ⟨(0 :: rest).toArray,
      [.write 14 1 0, .assign 13, .read 12 1 1, .read 7 1 1, .test 6 true, .output 5 [1],
        .write 4 1 1, .assign 2, .assign 1]⟩ := by
    simp [listing, fillOnes, w, out]
    rw [mainLoop, resume]
    simp [step, r, w', minus_run (Nat.le_refl 1), Option.bind_assoc]
  refine ⟨(0 :: (List.replicate j 0 ++ rest.drop j)).toArray,
    [.assign 1, .assign 2, .write 4 1 1, .output 5 [1], .test 6 true, .read 7 1 1,
    .read 12 1 1, .assign 13, .write 14 1 0] ++ ops, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_singleton, List.singleton_append] at eq
    rw [start, eq]
    simp
  · simp; omega
  · rw [outputs_append, none]; simp [outputs]
  · simp [Op.isRead, rd]
  · simp [Op.line, f10]
  · simp [Op.line, f16]

/-- The loop of `one_execution` ends only by leaving the array. When q is the last index, the
test on line 15 succeeds, the write on line 17 to the cell q + 1 faults, and the run has no
result. -/
theorem one_fault (n' q : Nat) (s : Memory) (h : s.cells.size ≤ q) :
    resume 0 n' q s = none ∧ ∀ log, writeCell 17 (q + 1) 0 ⟨s.cells, log⟩ = none := by
  have fault : ∀ log, writeCell 17 (q + 1) 0 ⟨s.cells, log⟩ = none :=
    fun log => writeCell_fault _ _ _ _ (by simp; omega)
  refine ⟨?_, fault⟩
  rw [resume, spread]
  simp [fault]

/-- For n = 1 the listing has no halting run on any array. The value `none` covers faults and
divergence alike: `one_execution` and `one_fault` show that every finite array ends in a fault,
after the visit of the composition 1 and after `size - 1` iterations of the loop. -/
theorem run_one (cells : Array Nat) : run 1 cells = none := by
  rcases Nat.eq_zero_or_pos cells.size with h | h
  · simp [run, listing, fillOnes, writeCell, h]
  · obtain ⟨cells', ops, eq, size, _⟩ := one_execution cells (cells.size - 1) (by omega)
    rw [run, eq, (one_fault 1 (1 + (cells.size - 1)) ⟨cells', ops.reverse⟩
      (by change cells'.size ≤ _; omega)).1]
    rfl

end Thesis.AccelDesc
