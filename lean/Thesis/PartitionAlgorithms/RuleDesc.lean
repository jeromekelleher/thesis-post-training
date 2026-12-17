module

public import Thesis.PartitionAlgorithms.Enumeration
public import Thesis.PartitionAlgorithms.LogCosts

@[expose] public section

/-!
# RuleDesc (Chapter 5)

Source: `thesis/gap/gap.tex`. All counts are read off the log of an actual run.

| Source | Lines | Declarations |
|---|---|---|
| `alg-rule-desc` | 1446–1472 | `scan`, `fill`, `mainLoop`, `listing`, `run` |
| visits in reverse lexicographic order | 1390–1396, 1476–1490 | `correct` |
| `lem-freq-alg-rule-desc-k=k-1` | 1532–1551 | `freq_decrement` |
| `lem-freq-alg-rule-desc-k=k+1` | 1561–1573 | `freq_increment` |
| `the-trs-alg-rule-desc` | 1580–1591 | `total_reads` |
| `the-tws-alg-rule-desc` | 1593–1609 | `total_writes` |
| the last two totals without subtraction | 1580–1609 | `cost_equations` |
| the two visit statements | 1453, 1469 | `visits_by_line` |

Listing line numbers: 1 `d_1 ← n`, 2 `k ← 1`, 3 visit `d_1`, 4 while `k ≠ n`, 5 `ℓ ← k`,
6 `m ← d_k`, 7 while `m = 1`, 8 `k ← k - 1`, 9 `m ← d_k`, 10 end while, 11 `n' ← m + ℓ - k`,
12 `m ← m - 1`, 13 while `m < n'`, 14 `d_k ← m`, 15 `n' ← n' - m`, 16 `k ← k + 1`,
17 end while, 18 `d_k ← n'`, 19 visit `d_1 … d_k`, 20 end while.

Errata and gaps.

* Lines 1456 and 1459 (listing lines 6 and 9) print `m ← d_q`, but the listing has no variable
  q. The encoding reads `d_k`. Taking q from the succession rule on lines 1426–1428, as the
  index of the rightmost part different from 1, does not repair the printed text. For n = 3
  the visits start 3, 21. At 21 we have q = 1, so m = 2, the scan does not run and k stays 2.
  Then n' = 2 on line 11, and the next visit is 211, which has sum 4. With `d_k` the scan
  moves k to 1, n' = 3, and the next visit is 111.
* Line 1488 says that the copies of m are written "from index d_q onwards". The index is q. For
  the composition 5, q = 1 but d_q = 5. In the examples on lines 1432–1443, 32 and 5531111,
  the two happen to agree.
* Some printed references to listing lines are wrong. `k ← k - 1` is line 8, not line 7 (source
  lines 1538, 1544 and 1549). `k ← k + 1` is line 16, not line 14 (source line 1571). The last
  part is appended on line 18, not line 16 (source line 1488). The inner loop is on lines 13–17,
  not lines 11–15 (source line 1629). Other references, such as "line 5" on source line 1541
  and "lines 13–17" on source line 1487, are right. The claims are matched here by the labels.
* The write total excludes initialisation, as the theorem environment `totalWritesTheorem` in
  `thesis/definitions.tex` states. The sentence on lines 1595–1597, that d is written only on
  listing lines 14 and 18, has to be read in the same way, because line 1 also writes `d_1`.
  With that write the total is p(1) + … + p(n).
* `correct` proves the sequence of visits. The explicit form of the succession rule
  (`eqn-lexsuccD`, lines 1421–1428), the remark on lines 1483–1486 that the listing has the
  same effect, and the identity `eqn-sum-pn-m-n'` (lines 1634–1641) are separate statements
  which this module does not prove.
-/

namespace Thesis.RuleDesc

open Thesis.Listing Thesis.PartitionAlgorithms

/-- The right-to-left scan on lines 7–10. The result holds the final values of m and k. -/
def scan (m k : Nat) : Machine (Nat × Nat) := do
  if ← test 7 (m = 1) then
    let k ← assign 8 (← minus k 1)
    let m ← readCell 9 k
    scan m k
  else return (m, k)
partial_fixpoint

/-- The loop on lines 13–17. The result holds the final values of n' and k. -/
def fill (m n' k : Nat) : Machine (Nat × Nat) := do
  if ← test 13 (m < n') then
    writeCell 14 k m
    let n' ← assign 15 (← minus n' m)
    let k ← assign 16 (k + 1)
    fill m n' k
  else return (n', k)
partial_fixpoint

/-- The main loop, lines 4–20. -/
def mainLoop (n k : Nat) : Machine Unit := do
  if ← test 4 (k ≠ n) then
    let l ← assign 5 k
    let m ← readCell 6 k
    let (m, k) ← scan m k
    let n' ← assign 11 (← minus (m + l) k)
    let m ← assign 12 (← minus m 1)
    let (n', k) ← fill m n' k
    writeCell 18 k n'
    let _ ← output 19 k
    mainLoop n k
  else return ()
partial_fixpoint

/-- The listing. -/
def listing (n : Nat) : Machine Unit := do
  writeCell 1 1 n
  let k ← assign 2 1
  let _ ← output 3 1
  mainLoop n k

/-- Run the listing on an array with arbitrary initial contents. -/
def run (n : Nat) (cells : Array Nat) : Option Memory :=
  (listing n ⟨cells, []⟩).map (·.2)

/-- The rest of an iteration from line 13 onwards, followed by the rest of the main loop. -/
def resume (n m n' k : Nat) : Machine Unit := do
  let (n', k) ← fill m n' k
  writeCell 18 k n'
  let _ ← output 19 k
  mainLoop n k

theorem mainLoop_halt (n : Nat) (s : Memory) :
    mainLoop n n s = some ((), ⟨s.cells, .test 4 false :: s.newest⟩) := by
  rw [mainLoop]
  simp

/-! ## The scan -/

/-- The operations of the scan over r trailing 1s, down to the part v at index i. -/
def scanOps (i v : Nat) : Nat → List Op
  | 0 => [.test 7 false]
  | r + 1 => .test 7 true :: .assign 8 :: .read 9 (i + r) (if r = 0 then v else 1) ::
      scanOps i v r

theorem freq_scanOps (i v r line : Nat) :
    freq (scanOps i v r) line = if line = 7 then r + 1 else if line = 8 ∨ line = 9 then r else 0 := by
  induction r with
  | zero => simp [scanOps, Op.line, eq_comm]
  | succ r ih =>
    simp only [scanOps, freq_cons, ih, Op.line]
    by_cases h7 : line = 7
    · simp [h7]
    · by_cases h8 : line = 8
      · simp [h8]
      · by_cases h9 : line = 9
        · simp [h9]
        · simp [h7, h8, h9, eq_comm (b := line)]

theorem reads_scanOps (i v r : Nat) : reads (scanOps i v r) = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [scanOps, Op.isRead, ih]

theorem writes_scanOps (i v r : Nat) : writes (scanOps i v r) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [scanOps, Op.isWrite, ih]

theorem writesOutside_scanOps (i v r : Nat) : writesOutside [1] (scanOps i v r) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [scanOps, Op.isWrite, ih]

theorem outputs_scanOps (i v r : Nat) : outputs (scanOps i v r) = [] := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [scanOps, outputs] using ih

theorem outputsAt_scanOps (i v r line : Nat) : outputsAt line (scanOps i v r) = [] := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [scanOps, outputsAt] using ih

theorem cell_at (front tail : List Nat) (v r j : Nat) (h : j ≤ r) :
    (front ++ v :: (List.replicate r 1 ++ tail))[front.length + j]? =
      some (if j = 0 then v else 1) := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  cases j with
  | zero => simp
  | succ j => simp [List.getElem?_append_left, show j < r by omega]

/-- Starting at the last part, the scan stops at the rightmost part greater than 1. -/
theorem scan_run (front tail : List Nat) (v r : Nat) (hv : 2 ≤ v) (j : Nat) :
    ∀ log : List Op, j ≤ r →
      scan (if j = 0 then v else 1) (front.length + 1 + j)
          ⟨(front ++ v :: (List.replicate r 1 ++ tail)).toArray, log⟩ =
        some ((v, front.length + 1), ⟨(front ++ v :: (List.replicate r 1 ++ tail)).toArray,
          (scanOps (front.length + 1) v j).reverse ++ log⟩) := by
  induction j with
  | zero =>
    intro log _
    rw [scan]
    simp [scanOps, show v ≠ 1 by omega]
  | succ j ih =>
    intro log hj
    have get := read_get (cell_at front tail v r j (by omega)) 9 (.assign 8 :: .test 7 true :: log)
    have next := ih (.read 9 (front.length + 1 + j) (if j = 0 then v else 1) :: .assign 8 ::
      .test 7 true :: log) (by omega)
    rw [show front.length + j + 1 = front.length + 1 + j by omega] at get
    rw [scan]
    simp [minus_run (show 1 ≤ front.length + 1 + (j + 1) by omega),
      show front.length + 1 + (j + 1) - 1 = front.length + 1 + j by omega, get, next, scanOps]

/-- The head of an iteration, lines 4–12, when the array holds `front`, v and r trailing 1s. -/
def enterOps (i v r : Nat) : List Op :=
  .test 4 true :: .assign 5 :: .read 6 (i + r) (if r = 0 then v else 1) ::
    (scanOps i v r ++ [.assign 11, .assign 12])

theorem mainLoop_enter (n : Nat) (front tail : List Nat) (v r : Nat) (hv : 2 ≤ v)
    (hk : front.length + 1 + r ≠ n) (log : List Op) :
    mainLoop n (front.length + 1 + r)
        ⟨(front ++ v :: (List.replicate r 1 ++ tail)).toArray, log⟩ =
      resume n (v - 1) (v + r) (front.length + 1)
        ⟨(front ++ v :: (List.replicate r 1 ++ tail)).toArray,
          (enterOps (front.length + 1) v r).reverse ++ log⟩ := by
  have get := read_get (cell_at front tail v r r (by omega)) 6 (.assign 5 :: .test 4 true :: log)
  rw [show front.length + r + 1 = front.length + 1 + r by omega] at get
  have sc := scan_run front tail v r hv r (.read 6 (front.length + 1 + r)
    (if r = 0 then v else 1) :: .assign 5 :: .test 4 true :: log) (by omega)
  rw [mainLoop, resume]
  simp [hk, get, sc, enterOps, minus_run (show 1 ≤ v by omega),
    minus_run (show front.length + 1 ≤ v + (front.length + 1 + r) by omega),
    show v + (front.length + 1 + r) - (front.length + 1) = v + r by omega]

/-! ## The block invariant -/

/-- Relations between the line frequencies of a block which starts at line 13 with remaining
total t and index k, and ends at line 4 after visiting t trailing 1s. The scan makes one
decrement for each 1 in a composition it leaves, hence for each visited composition except the
last one of the block. -/
structure BlockCounts (t one : Nat) (ops : List Op) : Prop where
  iterations : freq ops 4 + 1 = freq ops 19
  head : freq ops 5 = freq ops 4 ∧ freq ops 6 = freq ops 4 ∧ freq ops 11 = freq ops 4 ∧
    freq ops 12 = freq ops 4
  scanTest : freq ops 7 = freq ops 8 + freq ops 4
  scanBody : freq ops 9 = freq ops 8
  ones : freq ops 8 + t = one
  cursor : freq ops 16 + 1 = freq ops 8 + t
  fillTest : freq ops 13 = freq ops 16 + freq ops 19
  fillBody : freq ops 14 = freq ops 16 ∧ freq ops 15 = freq ops 16
  final : freq ops 18 = freq ops 19
  visits : freq ops 19 = (outputs ops).length
  initialise : freq ops 1 = 0 ∧ freq ops 2 = 0 ∧ freq ops 3 = 0
  reads : reads ops = freq ops 6 + freq ops 9
  writes : writesOutside [1] ops = freq ops 14 + freq ops 18 ∧ writes ops = writesOutside [1] ops
  lines : outputsAt 19 ops = outputs ops ∧ outputsAt 3 ops = []

/-- A part 1 written on line 14 adds one 1 to the single composition of the block. -/
theorem BlockCounts.push_one {t one : Nat} {ops : List Op} (c : BlockCounts t one ops) (i : Nat) :
    BlockCounts (t + 1) (one + 1)
      (.test 13 true :: .write 14 i 1 :: .assign 15 :: .assign 16 :: ops) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := c
  simp only [outputs, outputsAt] at a10 a14 a15
  constructor
  case lines => simp [outputs, outputsAt, a14, a15]
  all_goals simp [Op.line, Op.isRead, Op.isWrite, outputs]
  all_goals omega

/-- The block for a part m written on line 14, then the head of an iteration, which scans over
r trailing 1s, and then the block with smaller parts. -/
theorem BlockCounts.push {r t one one' : Nat} {o1 o2 : List Op} (a : BlockCounts r one o1)
    (b : BlockCounts t one' o2) (i m : Nat) :
    BlockCounts t (one + one') (.test 13 true :: .write 14 i m :: .assign 15 :: .assign 16 ::
      (o1 ++ enterOps i m r ++ o2)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := b
  have e0 := outputs_scanOps i m r
  have e1 := outputsAt_scanOps i m r
  simp only [outputs, outputsAt] at a10 a14 a15 b10 b14 b15 e0 e1
  constructor
  case lines => simp [enterOps, outputs, outputsAt, a14, a15, b14, b15, e0, e1]
  all_goals simp [enterOps, freq_scanOps, reads_scanOps, writes_scanOps,
    writesOutside_scanOps, Op.line, Op.isRead, Op.isWrite, outputs, e0]
  all_goals omega

/-- The whole remainder t written on line 18, the head of the next iteration, and the block
with smaller parts. -/
theorem BlockCounts.whole {t one : Nat} {ops : List Op} (b : BlockCounts t one ops) (i : Nat)
    (parts : List Nat) :
    BlockCounts t one (.test 13 false :: .write 18 i t :: .output 19 parts ::
      (enterOps i t 0 ++ ops)) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := b
  simp only [outputs, outputsAt] at b10 b14 b15
  constructor
  case lines => simp [enterOps, scanOps, outputs, outputsAt, b14, b15]
  all_goals simp [enterOps, scanOps, Op.line, Op.isRead, Op.isWrite, outputs]
  all_goals omega

/-- Let `front` be the parts before the cursor and t the remaining total. From line 13,
execution visits `front` followed by each descending composition of t with parts at most m, in
reverse lexicographic order. It returns to line 4 with t trailing 1s after `front`. -/
theorem block_run (n t m : Nat) (front spare : List Nat) (log : List Op) (ht : 0 < t)
    (hm : 0 < m) (hroom : t ≤ spare.length) (hn : front.length + t ≤ n) :
    ∃ spare' ops,
      resume n m t (front.length + 1) ⟨(front ++ spare).toArray, log⟩ =
        mainLoop n (front.length + t)
          ⟨(front ++ (List.replicate t 1 ++ spare')).toArray, ops.reverse ++ log⟩ ∧
      spare'.length + t = spare.length ∧ outputs ops = (descs t m).map (front ++ ·) ∧
      BlockCounts t (ones (descs t m)) ops := by
  obtain ⟨c, spare, rfl⟩ : ∃ c rest, spare = c :: rest :=
    List.exists_cons_of_length_pos (by omega)
  simp only [List.length_cons] at hroom
  by_cases h : m < t
  · -- line 14 writes m and the loop continues with t - m
    obtain ⟨s1, o1, r1, l1, v1, c1⟩ := block_run n (t - m) m (front ++ [m]) spare
      (.assign 16 :: .assign 15 :: .write 14 (front.length + 1) m :: .test 13 true :: log)
      (by omega) hm (by omega) (by simp; omega)
    have first : resume n m t (front.length + 1) ⟨(front ++ c :: spare).toArray, log⟩ =
        resume n m (t - m) ((front ++ [m]).length + 1)
          ⟨((front ++ [m]) ++ spare).toArray, .assign 16 :: .assign 15 ::
            .write 14 (front.length + 1) m :: .test 13 true :: log⟩ := by
      rw [resume, fill, resume]
      simp [h, write_at, minus_run (show m ≤ t by omega)]
    have e : (front ++ ·) ∘ (m :: ·) = ((front ++ [m]) ++ · : List Nat → List Nat) := by
      funext p; simp
    by_cases h1 : m = 1
    · subst h1
      obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      have d : descs (t + 1) 1 = (descs t 1).map (1 :: ·) := by
        rw [descs_step (by omega) (by omega), descs_bound_zero (by omega)]; simp
      simp only [Nat.add_sub_cancel] at r1 l1 v1 c1 first
      refine ⟨s1, .test 13 true :: .write 14 (front.length + 1) 1 :: .assign 15 :: .assign 16 ::
        o1, ?_, by simp; omega, ?_, ?_⟩
      · rw [first, r1]
        simp [List.replicate_succ, Nat.add_comm, Nat.add_left_comm]
      · rw [d, List.map_map, e, ← v1]; simp [outputs]
      · have o : ones (descs (t + 1) 1) = ones (descs t 1) + 1 := by simp [ones, descs_one]
        rw [o]
        exact c1.push_one _
    · have enter := mainLoop_enter n front s1 m (t - m) (by omega) (by omega)
        (o1.reverse ++ .assign 16 :: .assign 15 :: .write 14 (front.length + 1) m ::
          .test 13 true :: log)
      obtain ⟨s2, o2, r2, l2, v2, c2⟩ := block_run n t (m - 1) front
        (m :: (List.replicate (t - m) 1 ++ s1))
        ((enterOps (front.length + 1) m (t - m)).reverse ++ (o1.reverse ++ .assign 16 ::
          .assign 15 :: .write 14 (front.length + 1) m :: .test 13 true :: log))
        ht (by omega) (by simp; omega) hn
      refine ⟨s2, .test 13 true :: .write 14 (front.length + 1) m :: .assign 15 :: .assign 16 ::
        (o1 ++ enterOps (front.length + 1) m (t - m) ++ o2), ?_, by simp at l2 ⊢; omega, ?_, ?_⟩
      · rw [show m + (t - m) = t by omega] at enter
        rw [first, r1]
        simp at enter r2 ⊢
        rw [enter, r2]
      · rw [descs_step hm (by omega), List.map_append, List.map_map, e, ← v1, ← v2]
        have := outputs_scanOps (front.length + 1) m (t - m)
        simp only [outputs] at this
        simp [outputs, enterOps, this]
      · rw [descs_step hm (by omega), ones_append, ones_map_cons h1]
        exact c1.push c2 _ _
  · -- line 18 writes the whole remainder
    have out := output_at 19 (front ++ [t]) spare
    simp at out
    have first : resume n m t (front.length + 1) ⟨(front ++ c :: spare).toArray, log⟩ =
        mainLoop n (front.length + 1) ⟨(front ++ t :: spare).toArray, .output 19 (front ++ [t]) ::
          .write 18 (front.length + 1) t :: .test 13 false :: log⟩ := by
      rw [resume, fill]
      simp [h, write_at, out]
    rw [descs_above (n := t) (m := m) (by omega), descs_self ht]
    by_cases h1 : t = 1
    · subst h1
      refine ⟨spare, [.test 13 false, .write 18 (front.length + 1) 1, .output 19 (front ++ [1])],
        ?_, by simp, ?_, ?_⟩
      · rw [first]; simp
      · simp [descs_bound_zero, outputs]
      · constructor <;>
          simp [descs_bound_zero, ones, outputs, outputsAt, Op.line, Op.isRead, Op.isWrite]
    · have enter := mainLoop_enter n front spare t 0 (by omega) (by omega)
        (.output 19 (front ++ [t]) :: .write 18 (front.length + 1) t :: .test 13 false :: log)
      obtain ⟨s2, o2, r2, l2, v2, c2⟩ := block_run n t (t - 1) front (t :: spare)
        ((enterOps (front.length + 1) t 0).reverse ++ .output 19 (front ++ [t]) ::
          .write 18 (front.length + 1) t :: .test 13 false :: log)
        ht (by omega) (by simp; omega) hn
      refine ⟨s2, .test 13 false :: .write 18 (front.length + 1) t :: .output 19 (front ++ [t]) ::
        (enterOps (front.length + 1) t 0 ++ o2), ?_, by simp at l2 ⊢; omega, ?_, ?_⟩
      · rw [first]
        simp at enter r2 ⊢
        rw [enter, r2]
      · rw [List.map_cons, ← v2]
        simp [outputs, enterOps, scanOps]
      · have o : ones ([t] :: descs t (t - 1)) = ones (descs t (t - 1)) := by
          simp [ones, h1]
        rw [o]
        exact c2.whole _ _
termination_by (t, m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-! ## The whole run -/

/-- The frequency of every executed line and the read and write totals, for a run which visits
c compositions and scans over s parts of size 1. The equations avoid truncated subtraction.
Lines 10, 17 and 20 end loops and execute nothing. -/
structure Frequencies (n c s : Nat) (log : List Op) : Prop where
  initialise : freq log 1 = 1 ∧ freq log 2 = 1 ∧ freq log 3 = 1
  mainTest : freq log 4 = c
  setEll : freq log 5 + 1 = c
  readLast : freq log 6 + 1 = c
  scanTest : freq log 7 + 1 = s + c
  decrement : freq log 8 = s
  scanRead : freq log 9 = s
  locals : freq log 11 + 1 = c ∧ freq log 12 + 1 = c
  fillTest : freq log 13 + 2 = s + n + c
  fillWrite : freq log 14 + 1 = s + n
  fillAssign : freq log 15 + 1 = s + n
  increment : freq log 16 + 1 = s + n
  finalWrite : freq log 18 + 1 = c
  visit : freq log 19 + 1 = c
  reads : reads log + 1 = c + s
  mainWrites : writesOutside [1] log + 2 = s + n + c
  writes : writes log + 1 = s + n + c

/-- The full statement about a run, from which `run_exact` and `visits_by_line` are read off. -/
theorem run_visits {n : Nat} (hn : 0 < n) (cells : Array Nat) (hsize : n ≤ cells.size) :
    ∃ final s, run n cells = some final ∧ outputs final.log = descs n n ∧
      outputsAt 3 final.log = [[n]] ∧ outputsAt 19 final.log = descs n (n - 1) ∧
      s + n = ones (descs n n) ∧ final.cells.size = cells.size ∧
      Frequencies n (partitionCount n) s final.log := by
  obtain ⟨l⟩ := cells
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, l = c :: rest :=
    List.exists_cons_of_length_pos (by simp at hsize; omega)
  simp at hsize
  have w := write_at 1 n c [] rest
  have out := output_at 3 [n] rest
  simp at w out
  by_cases h1 : n = 1
  · subst h1
    have p : partitionCount ((1 : Nat) : Int) = 1 := by rw [← P_self 1, P_one]
    refine ⟨⟨(1 :: rest).toArray, [.test 4 false, .output 3 [1], .assign 2, .write 1 1 1]⟩, 0,
      ?_, ?_, ?_, ?_, ?_, by simp, ?_⟩
    · simp [run, listing, w, out, mainLoop_halt]
    · simp [Memory.log, outputs, descs_one]
    · simp [Memory.log, outputsAt]
    · simp [Memory.log, outputsAt, descs_bound_zero]
    · simp [ones, descs_one]
    · rw [p]
      constructor <;> simp [Memory.log, Op.line, Op.isRead, Op.isWrite]
  · have enter := mainLoop_enter n [] rest n 0 (by omega) (by simp; omega)
      [.output 3 [n], .assign 2, .write 1 1 n]
    obtain ⟨spare, ops, eq, len, vis, cnt⟩ := block_run n n (n - 1) [] (n :: rest)
      ((enterOps 1 n 0).reverse ++ [.output 3 [n], .assign 2, .write 1 1 n]) hn (by omega)
      (by simp; omega) (by simp)
    simp at enter eq len
    have vis : outputs ops = descs n (n - 1) := by simpa using vis
    have count : (outputs ops).length + 1 = partitionCount n := by
      rw [vis, ← P_self, P, descs_self hn]; rfl
    have o : ones (descs n n) = ones (descs n (n - 1)) := by
      rw [descs_self hn]; simp [ones, h1]
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := cnt
    have b14 := b14.trans vis
    simp only [outputsAt] at b14 b15
    refine ⟨⟨(List.replicate n 1 ++ spare).toArray, (.write 1 1 n :: .assign 2 ::
      .output 3 [n] :: (enterOps 1 n 0 ++ ops ++ [Op.test 4 false])).reverse⟩, freq ops 8,
      ?_, ?_, ?_, ?_, by rw [o, b5], by simp; omega, ?_⟩
    · simp [run, listing, w, out, enter, eq, mainLoop_halt]
    · rw [descs_self hn, ← vis]; simp [Memory.log, outputs, enterOps, scanOps]
    · simp [Memory.log, outputsAt, enterOps, scanOps, b15]
    · simp [Memory.log, outputsAt, enterOps, scanOps, b14]
    · rw [Memory.log, List.reverse_reverse]
      constructor <;> simp [enterOps, scanOps, Op.line, Op.isRead, Op.isWrite] <;> omega

/-- RuleDesc halts on any array with at least n cells. It visits the descending compositions of
n in reverse lexicographic order, and its log has the stated frequencies, where s is the number
of 1s in all the compositions except the last. -/
theorem run_exact {n : Nat} (hn : 0 < n) (cells : Array Nat) (hsize : n ≤ cells.size) :
    ∃ final s, run n cells = some final ∧ outputs final.log = descs n n ∧
      s + n = ones (descs n n) ∧ final.cells.size = cells.size ∧
      Frequencies n (partitionCount n) s final.log := by
  obtain ⟨final, s, eq, vis, _, _, rest⟩ := run_visits hn cells hsize
  exact ⟨final, s, eq, vis, rest⟩

/-- The frequencies in terms of the partition function. -/
theorem run_frequencies {n : Nat} (hn : 0 < n) (cells : Array Nat) (hsize : n ≤ cells.size) :
    ∃ final s, run n cells = some final ∧ s + n = 1 + partitionSum (n - 1) ∧
      Frequencies n (partitionCount n) s final.log := by
  obtain ⟨final, s, eq, _, o, _, f⟩ := run_exact hn cells hsize
  exact ⟨final, s, eq, o.trans (ones_in_partitions hn), f⟩

section
variable {n : Nat} (hn : 0 < n) (cells : Array Nat) (hsize : n ≤ cells.size)
include hn hsize

/-- RuleDesc visits every descending composition of n once, in reverse lexicographic order. -/
theorem correct :
    ∃ final, run n cells = some final ∧ (∀ p, p ∈ outputs final.log ↔ IsDescending n p) ∧
      (outputs final.log).Pairwise (fun a b => List.Lex (· < ·) b a) ∧
      (outputs final.log).Nodup ∧ (outputs final.log).length = partitionCount n := by
  obtain ⟨final, s, eq, vis, _⟩ := run_exact hn cells hsize
  refine ⟨final, eq, ?_⟩
  rw [vis]
  exact ⟨fun p => (isDescending_iff_mem n p).symm, descs_pairwise n n, descs_nodup n n, P_self n⟩

/-- `lem-freq-alg-rule-desc-k=k-1`, lines 1532–1551. The printed value 1 - n + (p(1) + … +
p(n - 1)) is stated over the integers. -/
theorem freq_decrement :
    ∃ final, run n cells = some final ∧
      (freq final.log 8 : Int) = 1 - n + partitionSum (n - 1) := by
  obtain ⟨final, s, eq, o, f⟩ := run_frequencies hn cells hsize
  exact ⟨final, eq, by have := f.decrement; omega⟩

/-- `lem-freq-alg-rule-desc-k=k+1`, lines 1561–1573. -/
theorem freq_increment :
    ∃ final, run n cells = some final ∧ freq final.log 16 = partitionSum (n - 1) := by
  obtain ⟨final, s, eq, o, f⟩ := run_frequencies hn cells hsize
  exact ⟨final, eq, by have := f.increment; omega⟩

/-- `the-trs-alg-rule-desc`, lines 1580–1591. -/
theorem total_reads :
    ∃ final, run n cells = some final ∧ reads final.log = partitionSum n - n := by
  obtain ⟨final, s, eq, o, f⟩ := run_frequencies hn cells hsize
  have := partitionSum_pred hn
  exact ⟨final, eq, by have := f.reads; omega⟩

/-- `the-tws-alg-rule-desc`, lines 1593–1609, excluding the initialisation on line 1. The
second count includes it. -/
theorem total_writes :
    ∃ final, run n cells = some final ∧ writesOutside [1] final.log = partitionSum n - 1 ∧
      writes final.log = partitionSum n := by
  obtain ⟨final, s, eq, o, f⟩ := run_frequencies hn cells hsize
  have := partitionSum_pred hn
  exact ⟨final, eq, by have := f.mainWrites; omega, by have := f.writes; omega⟩

/-- The read and write totals as equations without subtraction. They show that the natural
number subtractions in `total_reads` and `total_writes` are never truncated. -/
theorem cost_equations :
    ∃ final, run n cells = some final ∧ reads final.log + n = partitionSum n ∧
      writesOutside [1] final.log + 1 = partitionSum n ∧ writes final.log = partitionSum n := by
  obtain ⟨final, s, eq, o, f⟩ := run_frequencies hn cells hsize
  have := partitionSum_pred hn
  exact ⟨final, eq, by have := f.reads; omega, by have := f.mainWrites; omega,
    by have := f.writes; omega⟩

/-- Lines 1476–1479 and 1602–1605. Line 3 visits only the composition n, and line 19 visits all
the other descending compositions, in order. -/
theorem visits_by_line :
    ∃ final, run n cells = some final ∧ outputsAt 3 final.log = [[n]] ∧
      outputsAt 19 final.log = descs n (n - 1) := by
  obtain ⟨final, s, eq, _, three, nineteen, _⟩ := run_visits hn cells hsize
  exact ⟨final, eq, three, nineteen⟩

end

end Thesis.RuleDesc
