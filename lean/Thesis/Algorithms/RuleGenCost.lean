module

public import Thesis.Algorithms.RuleGenCorrect
public import Thesis.IRC.Counting

@[expose] public section

namespace Thesis.RuleGen

/-- In listing order, an outer iteration reads the last cell, decrements the
cursor, and reads the preceding cell. Each inner write is followed by a cursor
increment. The final write is followed by a visit. Indices are zero-based. -/
structure Iteration where
  lastRead : Nat × Nat
  previousRead : Nat × Nat
  innerWrites : List (Nat × Nat)
  finalWrite : Nat × Nat
  visited : List Nat
  deriving Repr, DecidableEq

/-- Record each write at its array update, including a write that repeats the
value already in the cell. Setup and the visit itself are outside this loop. -/
def loggedFill (σ : Nat → Nat) : Nat → Nat → Nat → Nat → Array Nat →
    Option (Buffer × List (Nat × Nat) × (Nat × Nat))
  | 0, _, _, _, _ => none
  | fuel + 1, x, y, k, cells => do
    if hk : k < cells.size then
      if σ x ≤ y then
        let (b, inner, last) ← loggedFill σ fuel (σ x) (y - σ x) (k + 1) (cells.set k x hk)
        return (b, (k, x) :: inner, last)
      else return (⟨k + 1, cells.set k (x + y) hk⟩, [], (k, x + y))
    else none

private theorem fill_log_of_success (σ : Nat → Nat) (fuel x y k : Nat) (cells : Array Nat)
    {b : Buffer} (h : fill σ fuel x y k cells = some b) :
    ∃ inner last, loggedFill σ fuel x y k cells = some (b, inner, last) ∧
      b.live = k + inner.length + 1 := by
  induction fuel generalizing x y k cells with
  | zero => simp [fill] at h
  | succ fuel ih =>
    by_cases hk : k < cells.size
    · by_cases guard : σ x ≤ y
      · simp only [fill, dite_eq_left hk, ite_eq_left guard] at h
        obtain ⟨inner, last, run, len⟩ := ih _ _ _ _ h
        exact ⟨(k, x) :: inner, last, by simp [loggedFill, hk, guard, run], by simp; omega⟩
      · simp [fill, hk, guard] at h
        subst b
        exact ⟨[], (k, x + y), by simp [loggedFill, hk, guard], by simp⟩
    · simp [fill, hk] at h

def loggedAdvance (σ : Nat → Nat) (fuel : Nat) (b : Buffer) : Option (Buffer × Iteration) := do
  if h : 2 ≤ b.live ∧ b.live ≤ b.cells.size then
    let z := b.cells[b.live - 1]'(by omega)
    let k := b.live - 2
    let a := b.cells[k]'(by dsimp [k]; omega)
    let (next, inner, last) ← loggedFill σ fuel (a + 1) (z - 1) k b.cells
    return (next, ⟨(b.live - 1, z), (k, a), inner, last, next.parts⟩)
  else none

/-- Dropping the operands gives the original buffer result even on failed calls. -/
theorem loggedFill_erase (σ : Nat → Nat) (fuel x y k : Nat) (cells : Array Nat) :
    (loggedFill σ fuel x y k cells).map Prod.fst = fill σ fuel x y k cells := by
  induction fuel generalizing x y k cells with
  | zero => rfl
  | succ fuel ih =>
    by_cases hk : k < cells.size
    · by_cases hg : σ x ≤ y
      · simp only [loggedFill, fill, dite_eq_left hk, ite_eq_left hg]
        rw [← ih]
        cases loggedFill σ fuel (σ x) (y - σ x) (k + 1) (cells.set k x hk) <;> rfl
      · simp [loggedFill, fill, hk, hg]
    · simp [loggedFill, fill, hk]

theorem loggedAdvance_erase (σ : Nat → Nat) (fuel : Nat) (b : Buffer) :
    (loggedAdvance σ fuel b).map Prod.fst = advance σ fuel b := by
  by_cases ok : 2 ≤ b.live ∧ b.live ≤ b.cells.size
  · simp only [loggedAdvance, advance, dite_eq_left ok]
    rw [← loggedFill_erase]
    cases loggedFill σ fuel _ _ _ b.cells <;> rfl
  · simp [loggedAdvance, advance, ok]

/-- Reapply the recorded writes to the physical array, in listing order. -/
def replayWrites (cells : Array Nat) (writes : List (Nat × Nat)) :=
  writes.foldl (fun a w => a.setIfInBounds w.1 w.2) cells

theorem loggedFill_faithful (σ : Nat → Nat) (fuel x y k : Nat) (cells : Array Nat)
    {b : Buffer} {inner : List (Nat × Nat)} {last : Nat × Nat}
    (h : loggedFill σ fuel x y k cells = some (b, inner, last)) :
    replayWrites cells (inner ++ [last]) = b.cells ∧
      inner.map Prod.fst = List.range' k inner.length ∧
      last.1 = k + inner.length ∧ last.1 < cells.size ∧ b.live = last.1 + 1 := by
  induction fuel generalizing x y k cells inner with
  | zero => simp [loggedFill] at h
  | succ fuel ih =>
    by_cases hk : k < cells.size
    · by_cases hg : σ x ≤ y
      · cases rec : loggedFill σ fuel (σ x) (y - σ x) (k + 1) (cells.set k x hk) with
        | none => simp [loggedFill, hk, hg, rec] at h
        | some result =>
          obtain ⟨next, tail, final⟩ := result
          simp [loggedFill, hk, hg, rec] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨replay, indices, index, bound, live⟩ := ih _ _ _ _ rec
          refine ⟨?_, by simp [indices, List.range'_succ], ?_, by simpa using bound, live⟩
          · simpa [replayWrites, Array.setIfInBounds, hk] using replay
          · simp only [List.length_cons]
            omega
      · simp [loggedFill, hk, hg] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [replayWrites, Array.setIfInBounds, hk]
    · simp [loggedFill, hk] at h

theorem loggedAdvance_operands {σ : Nat → Nat} {fuel : Nat} {b next : Buffer} {i : Iteration}
    (h : loggedAdvance σ fuel b = some (next, i)) :
    i.lastRead.1 = b.live - 1 ∧ i.previousRead.1 = b.live - 2 ∧
      b.cells[i.lastRead.1]? = some i.lastRead.2 ∧
      b.cells[i.previousRead.1]? = some i.previousRead.2 ∧
      replayWrites b.cells (i.innerWrites ++ [i.finalWrite]) = next.cells ∧
      i.innerWrites.map Prod.fst = List.range' i.previousRead.1 i.innerWrites.length ∧
      i.finalWrite.1 = i.previousRead.1 + i.innerWrites.length ∧ i.visited = next.parts := by
  by_cases ok : 2 ≤ b.live ∧ b.live ≤ b.cells.size
  · simp only [loggedAdvance, dite_eq_left ok] at h
    cases run : loggedFill σ fuel (b.cells[b.live - 2]'(by omega) + 1)
      (b.cells[b.live - 1]'(by omega) - 1) (b.live - 2) b.cells with
    | none => simp [run] at h
    | some result =>
      obtain ⟨buf, inner, last⟩ := result
      simp [run] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨replay, indices, index, _⟩ := loggedFill_faithful _ _ _ _ _ _ run
      exact ⟨rfl, rfl, Array.getElem?_eq_getElem (by dsimp; omega),
        Array.getElem?_eq_getElem (by dsimp; omega), replay, indices, index, rfl⟩
  · simp [loggedAdvance, ok] at h

private theorem advance_log_of_success {σ : Nat → Nat} {fuel : Nat} {b next : Buffer}
    (h : advance σ fuel b = some next) :
    ∃ entry, loggedAdvance σ fuel b = some (next, entry) ∧
      next.live + 1 = b.live + entry.innerWrites.length ∧ entry.visited = next.parts := by
  by_cases ok : 2 ≤ b.live ∧ b.live ≤ b.cells.size
  · simp only [advance, dite_eq_left ok] at h
    obtain ⟨inner, last, run, len⟩ := fill_log_of_success _ _ _ _ _ _ h
    refine ⟨⟨(b.live - 1, b.cells[b.live - 1]'(by omega)),
      (b.live - 2, b.cells[b.live - 2]'(by omega)), inner, last, next.parts⟩, ?_, ?_, rfl⟩
    · simp [loggedAdvance, ok, run]
    · dsimp
      omega
  · simp [advance, ok] at h

/-- Execute at most `fuel` more outer iterations. The current state is the
most recent visit. Reaching a singleton succeeds even with zero fuel. -/
def logAfter (σ : Nat → Nat) (n : Nat) : Nat → Buffer → Option (List Iteration)
  | 0, b => if b.live = 1 then some [] else none
  | fuel + 1, b => do
    if b.live = 1 then return []
    let (next, entry) ← loggedAdvance σ n b
    let rest ← logAfter σ n fuel next
    return entry :: rest

def logRun (σ : Nat → Nat) (n m : Nat) (fuelAfterFirst : Nat) : Option (List Iteration) := do
  let (first, entry) ← loggedAdvance σ n (seed n m)
  let rest ← logAfter σ n fuelAfterFirst first
  return entry :: rest

/-- Surplus fuel leaves a completed log unchanged. -/
theorem logAfter_extra (σ : Nat → Nat) (n fuel extra : Nat) (b : Buffer) {log : List Iteration}
    (h : logAfter σ n fuel b = some log) : logAfter σ n (fuel + extra) b = some log := by
  induction fuel generalizing b log with
  | zero =>
    by_cases halt : b.live = 1
    · simp [logAfter, halt] at h
      subst log
      cases extra <;> simp [logAfter, halt]
    · simp [logAfter, halt] at h
  | succ fuel ih =>
    by_cases halt : b.live = 1
    · simp [logAfter, halt] at h
      simp [Nat.succ_add, logAfter, halt, h]
    · cases step : loggedAdvance σ n b with
      | none => simp [logAfter, halt, step] at h
      | some pair =>
        obtain ⟨next, entry⟩ := pair
        cases rest : logAfter σ n fuel next with
        | none => simp [logAfter, halt, step, rest] at h
        | some tail =>
          simp [logAfter, halt, step, rest] at h
          simp [Nat.succ_add, logAfter, halt, step, ih next rest, h]

/-- Occurrences of the cursor increment, one after each inner write. -/
def increments (log : List Iteration) : Nat := (log.map (·.innerWrites.length)).sum

theorem log_after_trace (σ : Nat → Nat) (n : Nat) (b : Buffer)
    (visitedRev output : List (List Nat)) (h : trace σ n b visitedRev = some output) :
    ∃ log, logAfter σ n log.length b = some log ∧
      output = visitedRev.reverse ++ b.parts :: log.map Iteration.visited ∧
      b.live + increments log = log.length + 1 := by
  apply trace.partial_correctness σ n (fun b visitedRev output =>
    ∃ log, logAfter σ n log.length b = some log ∧
      output = visitedRev.reverse ++ b.parts :: log.map Iteration.visited ∧
      b.live + increments log = log.length + 1) _ b visitedRev output h
  intro rec ih cur prev out run
  dsimp only at run
  by_cases halt : cur.live = 1
  · simp [halt] at run
    subst out
    exact ⟨[], by simp [logAfter, halt], by simp, by simp [increments, halt]⟩
  · cases step : advance σ n cur with
    | none => simp [halt, step] at run
    | some next =>
      simp [halt, step] at run
      obtain ⟨log, logged, visitsEq, balance⟩ := ih next _ _ run
      obtain ⟨entry, adv, live, visit⟩ := advance_log_of_success step
      refine ⟨entry :: log, by simp [logAfter, halt, adv, logged], ?_, ?_⟩
      · simpa [visit, List.append_assoc] using visitsEq
      · simp only [increments, List.map_cons, List.sum_cons, List.length_cons] at balance ⊢
        omega

/-- Source instruction categories. Reading a visit for observation and allocating the
generation array incur no indexed access in the thesis model. -/
inductive Operation where
  | read | decrement | innerWrite | increment | finalWrite | visit
  deriving DecidableEq, Repr

/-- Line events of a completed iteration. The indexed operands and visited parts
are stored in the corresponding iteration record. -/
def Iteration.operations (i : Iteration) : List Operation :=
  [.read, .decrement, .read] ++
    i.innerWrites.flatMap (fun _ => [.innerWrite, .increment]) ++ [.finalWrite, .visit]

def operations (log : List Iteration) := log.flatMap Iteration.operations

private theorem inner_operations (xs : List (Nat × Nat)) (op : Operation) :
    ((xs.flatMap fun _ => [Operation.innerWrite, .increment]).count op) =
      if op = .innerWrite ∨ op = .increment then xs.length else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases op <;> simp [ih]

private theorem operation_counts (log : List Iteration) :
    (operations log).count .decrement = log.length ∧
    (operations log).count .increment = increments log ∧
    (operations log).count .read = log.length * 2 ∧
    (operations log).count .innerWrite = increments log ∧
    (operations log).count .finalWrite = log.length := by
  induction log with
  | nil => simp [operations, increments]
  | cons i log ih =>
    simp only [operations, List.flatMap_cons, increments, List.map_cons, List.sum_cons,
      List.count_append, List.length_cons, Iteration.operations, inner_operations] at *
    simp at *
    omega

/-- Any successful run has one log entry for each output. Cursor balance
holds independently of monotonicity or validity of the seed. -/
theorem log_of_visits (σ : Nat → Nat) (n m : Nat) {output : List (List Nat)}
    (run : visits σ n m = some output) :
    ∃ log, logRun σ n m (output.length - 1) = some log ∧
      log.map Iteration.visited = output ∧ increments log + 1 = log.length := by
  cases step : advance σ n (seed n m) with
  | none => simp [visits, step] at run
  | some first =>
    simp [visits, step] at run
    obtain ⟨rest, logged, visitsEq, balance⟩ := log_after_trace σ n first [] _ run
    obtain ⟨entry, adv, live, visit⟩ := advance_log_of_success step
    change first.live + 1 = 2 + entry.innerWrites.length at live
    simp only [List.reverse_nil, List.nil_append] at visitsEq
    subst output
    refine ⟨entry :: rest, by simp [logRun, adv, logged], by simp [visit], ?_⟩
    simp only [increments, List.map_cons, List.sum_cons, List.length_cons] at balance ⊢
    omega

/-- The seed executes the two indexed assignments before the loop. -/
def setup (n m : Nat) : List (Nat × Nat) := [(0, m - 1), (1, n - m + 1)]

theorem setup_replays (n m : Nat) :
    replayWrites (Array.replicate (max 2 n) 0) (setup n m) = (seed n m).cells := by
  simp [replayWrites, setup, seed, Array.setIfInBounds]

def loopWrites (ops : List Operation) := ops.count .innerWrite + ops.count .finalWrite

/-- The two RuleGen line-frequency lemmas and the exact read/write theorems,
including the write total when both indexed setup assignments are charged. -/
theorem exact_cost (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ log, logRun σ n m (IRC.C σ n m - 1) = some log ∧
      log.map Iteration.visited = IRC.ircs σ n m ∧ 0 < IRC.C σ n m ∧
      (operations log).count .decrement = IRC.C σ n m ∧
      (operations log).count .increment = IRC.C σ n m - 1 ∧
      (operations log).count .read = 2 * IRC.C σ n m ∧
      loopWrites (operations log) = 2 * IRC.C σ n m - 1 ∧
      (setup n m).length + loopWrites (operations log) = 2 * IRC.C σ n m + 1 := by
  obtain ⟨log, run, visitsEq, balance⟩ := log_of_visits σ n m (visits_exact σ hpos hmono hm hmn)
  have len := congrArg List.length visitsEq
  simp only [List.length_map, IRC.length_ircs, IRC.counter_eq_C σ hpos n m hm] at len run
  have counts := operation_counts log
  refine ⟨log, run, visitsEq, ?_⟩
  simp only [loopWrites, setup, List.length_cons, List.length_nil]
  omega

/-- Measure a projection of the source operations on the completed loop. -/
def measured (σ : Nat → Nat) (n m fuel : Nat) (f : List Operation → Nat) :=
  (logRun σ n m fuel).map fun log => f (operations log)

/-- Occurrences of the outer cursor decrement. -/
theorem decrements_exact (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    measured σ n m (IRC.C σ n m - 1) (·.count .decrement) = some (IRC.C σ n m) := by
  obtain ⟨_, run, _, _, count, _, _, _, _⟩ := exact_cost σ hpos hmono hm hmn
  simp [measured, run, count]

/-- Occurrences of the inner cursor increment. -/
theorem increments_exact (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    measured σ n m (IRC.C σ n m - 1) (·.count .increment) = some (IRC.C σ n m - 1) := by
  obtain ⟨_, run, _, _, _, count, _, _, _⟩ := exact_cost σ hpos hmono hm hmn
  simp [measured, run, count]

/-- Total reads from the generation array. -/
theorem reads_exact (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    measured σ n m (IRC.C σ n m - 1) (·.count .read) = some (2 * IRC.C σ n m) := by
  obtain ⟨_, run, _, _, _, _, count, _, _⟩ := exact_cost σ hpos hmono hm hmn
  simp [measured, run, count]

/-- Charged writes, including the write immediately before each visit. -/
theorem writes_exact (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    measured σ n m (IRC.C σ n m - 1) loopWrites = some (2 * IRC.C σ n m - 1) := by
  obtain ⟨_, run, _, _, _, _, _, count, _⟩ := exact_cost σ hpos hmono hm hmn
  simp [measured, run, count]

end Thesis.RuleGen
