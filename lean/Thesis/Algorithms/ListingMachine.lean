module

public import Thesis.IRC.EnumerationSteps

@[expose] public section

/-!
# A logged array machine for the Chapter 4 listings

The listings of `thesis/girc/girc.tex` are written in a small monad over a fixed array.
Array indices are one-based, as in the thesis. Each logged primitive records the listing line
which executes it, so costs are read off the log of an actual run.

* `readCell` and `writeCell` are the only ways to access a cell. Each logs one operation and
  faults outside `1..size`.
* `minus` faults when the difference would be negative. The thesis works with integers, so a
  successful run certifies that Lean's truncated subtraction was never used.
* A result `none` is a fault or a diverging loop, and `some` is a halted run.

The convention of lines 1018–1025 counts one read for `x ← a_j` and one write for `a_j ← x`.
Tests, local updates and visits have their own line events. Evaluation of σ and checked
subtraction take place within the enclosing instruction.
-/

namespace Thesis.Listing

/-- One executed operation. The field `line` is the number printed beside the listing. -/
inductive Op where
  | read (line index value : Nat)
  | write (line index value : Nat)
  | output (line : Nat) (parts : List Nat)
  | test (line : Nat) (outcome : Bool)
  | assign (line : Nat)
  deriving Repr, DecidableEq

def Op.line : Op → Nat
  | .read l _ _ | .write l _ _ | .output l _ | .test l _ | .assign l => l

/-- The array, and the log with the newest operation first. -/
structure Memory where
  cells : Array Nat
  newest : List Op
  deriving Repr, DecidableEq

/-- The log in execution order. -/
def Memory.log (s : Memory) : List Op := s.newest.reverse

abbrev Machine := StateT Memory Option

/-- The value `a_i`. -/
def readCell (line i : Nat) : Machine Nat := fun s =>
  if h : 1 ≤ i ∧ i ≤ s.cells.size then
    let v := s.cells[i - 1]'(by omega)
    some (v, ⟨s.cells, .read line i v :: s.newest⟩)
  else none

/-- The statement `a_i ← v`. -/
def writeCell (line i v : Nat) : Machine Unit := fun s =>
  if h : 1 ≤ i ∧ i ≤ s.cells.size then
    some ((), ⟨s.cells.set (i - 1) v (by omega), .write line i v :: s.newest⟩)
  else none

/-- Hand `a_1 … a_len` to the consumer. The value is also returned. -/
def output (line len : Nat) : Machine (List Nat) := fun s =>
  if len ≤ s.cells.size then
    let parts := s.cells.toList.take len
    some (parts, ⟨s.cells, .output line parts :: s.newest⟩)
  else none

/-- Evaluate a loop or branch condition. -/
def test (line : Nat) (p : Prop) [Decidable p] : Machine Bool := fun s =>
  some (decide p, ⟨s.cells, .test line (decide p) :: s.newest⟩)

/-- Update a local variable. -/
def assign (line v : Nat) : Machine Nat := fun s =>
  some (v, ⟨s.cells, .assign line :: s.newest⟩)

/-- Subtraction which faults instead of truncating. -/
def minus (a b : Nat) : Machine Nat := fun s => if b ≤ a then some (a - b, s) else none

/-! ## Costs of a log -/

/-- The number of times a line is executed. For a line holding a condition, this is the
number of times the condition is evaluated. -/
def freq (ops : List Op) (line : Nat) : Nat := ops.countP (·.line = line)

def Op.isRead : Op → Bool
  | .read .. => true
  | _ => false

def Op.isWrite : Op → Bool
  | .write .. => true
  | _ => false

def reads (ops : List Op) : Nat := ops.countP Op.isRead

def writes (ops : List Op) : Nat := ops.countP Op.isWrite

/-- Writes outside lines 2 and 3, which initialise the array in both generators. The write
totals in the thesis are stated "excluding initialisation" (`thesis/definitions.tex`,
environment `totalWritesTheorem`). -/
def chargedWrites (ops : List Op) : Nat :=
  ops.countP fun op => op.isWrite && op.line != 2 && op.line != 3

/-- The compositions handed to the consumer, in order. -/
def outputs (ops : List Op) : List (List Nat) :=
  ops.filterMap fun
    | .output _ p => some p
    | _ => none

/-- The compositions handed to the consumer by one given line, in order. -/
def outputsAt (line : Nat) (ops : List Op) : List (List Nat) :=
  ops.filterMap fun
    | .output l p => if l = line then some p else none
    | _ => none

section
variable (a b : List Op) (op : Op) (line : Nat)

@[simp] theorem freq_nil : freq [] line = 0 := rfl
@[simp] theorem freq_cons :
    freq (op :: a) line = freq a line + if op.line = line then 1 else 0 := by
  simp [freq, List.countP_cons]
@[simp] theorem freq_append : freq (a ++ b) line = freq a line + freq b line := by simp [freq]
@[simp] theorem reads_nil : reads [] = 0 := rfl
@[simp] theorem reads_cons : reads (op :: a) = reads a + if op.isRead then 1 else 0 := by
  simp [reads, List.countP_cons]
@[simp] theorem reads_append : reads (a ++ b) = reads a + reads b := by simp [reads]
@[simp] theorem writes_nil : writes [] = 0 := rfl
@[simp] theorem writes_cons : writes (op :: a) = writes a + if op.isWrite then 1 else 0 := by
  simp [writes, List.countP_cons]
@[simp] theorem writes_append : writes (a ++ b) = writes a + writes b := by simp [writes]
@[simp] theorem chargedWrites_nil : chargedWrites [] = 0 := rfl
@[simp] theorem chargedWrites_cons : chargedWrites (op :: a) =
    chargedWrites a + if op.isWrite && op.line != 2 && op.line != 3 then 1 else 0 := by
  simp [chargedWrites, List.countP_cons]
@[simp] theorem chargedWrites_append :
    chargedWrites (a ++ b) = chargedWrites a + chargedWrites b := by simp [chargedWrites]
@[simp] theorem outputs_append : outputs (a ++ b) = outputs a ++ outputs b := by simp [outputs]
@[simp] theorem outputsAt_append :
    outputsAt line (a ++ b) = outputsAt line a ++ outputsAt line b := by simp [outputsAt]

end

/-! ## Running the primitives

The array is displayed as a live prefix followed by spare cells. These lemmas hold for
arbitrary contents of the spare cells. -/

@[simp] theorem bind_run {α β : Type} (x : Machine α) (f : α → Machine β) (s : Memory) :
    (x >>= f) s = (x s).bind fun p => f p.1 p.2 := rfl

@[simp] theorem pure_run {α : Type} (v : α) (s : Memory) : (pure v : Machine α) s = some (v, s) := rfl

@[simp] theorem map_run {α β : Type} (f : α → β) (x : Machine α) (s : Memory) :
    (f <$> x) s = (x s).map fun p => (f p.1, p.2) := by
  change (x s).bind _ = _
  cases x s <;> rfl

@[simp] theorem test_run (line : Nat) (p : Prop) [Decidable p] (s : Memory) :
    test line p s = some (decide p, ⟨s.cells, .test line (decide p) :: s.newest⟩) := rfl

@[simp] theorem assign_run (line v : Nat) (s : Memory) :
    assign line v s = some (v, ⟨s.cells, .assign line :: s.newest⟩) := rfl

theorem minus_run {a b : Nat} (h : b ≤ a) (s : Memory) : minus a b s = some (a - b, s) := by
  simp [minus, h]

theorem read_at (line v : Nat) (front spare : List Nat) (log : List Op) :
    readCell line (front.length + 1) ⟨(front ++ v :: spare).toArray, log⟩ =
      some (v, ⟨(front ++ v :: spare).toArray, .read line (front.length + 1) v :: log⟩) := by
  simp [readCell]

theorem write_at (line v old : Nat) (front spare : List Nat) (log : List Op) :
    writeCell line (front.length + 1) v ⟨(front ++ old :: spare).toArray, log⟩ =
      some ((), ⟨(front ++ v :: spare).toArray, .write line (front.length + 1) v :: log⟩) := by
  simp [writeCell]

theorem output_at (line : Nat) (live spare : List Nat) (log : List Op) :
    output line live.length ⟨(live ++ spare).toArray, log⟩ =
      some (live, ⟨(live ++ spare).toArray, .output line live :: log⟩) := by
  simp [output]

/-- An array with room for the two initial writes, displayed as a list. -/
theorem two_cells (cells : Array Nat) (h : 2 ≤ cells.size) :
    ∃ c1 c2 rest, cells = (c1 :: c2 :: rest).toArray := by
  obtain ⟨l⟩ := cells
  match l, h with
  | c1 :: c2 :: rest, _ => exact ⟨c1, c2, rest, rfl⟩

/-! ## Blocks of the enumeration

A block is S(x + y, x), the set still to be generated when the locals hold x and y. -/

theorem ircs_push (σ : Nat → Nat) {x y : Nat} (hx : 0 < x) (hy : 0 < y) :
    IRC.ircs σ (x + y) x =
      (IRC.ircs σ y (σ x)).map (x :: ·) ++ IRC.ircs σ (x + y) (x + 1) := by
  rw [IRC.ircs_eq_append σ (x + y) x ⟨hx, by omega⟩, show x + y - x = y by omega]

theorem ircs_stop (σ : Nat → Nat) (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {x y : Nat} (hx : 0 < x) (h : y < σ x) : IRC.ircs σ (x + y) x = [[x + y]] :=
  IRC.ircs_eq_singleton σ hmono (x + y) x hx (by omega) (by omega)

/-! ## Faults

The primitives do not supply default values. -/

theorem readCell_fault (line i : Nat) (s : Memory) (h : ¬(1 ≤ i ∧ i ≤ s.cells.size)) :
    readCell line i s = none := by simp [readCell, h]

theorem writeCell_fault (line i v : Nat) (s : Memory) (h : ¬(1 ≤ i ∧ i ≤ s.cells.size)) :
    writeCell line i v s = none := by simp [writeCell, h]

theorem minus_fault {a b : Nat} (h : a < b) (s : Memory) : minus a b s = none := by
  simp [minus, Nat.not_le_of_lt h]

end Thesis.Listing
