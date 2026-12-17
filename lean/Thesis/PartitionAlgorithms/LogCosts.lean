module

public import Thesis.Algorithms.ListingMachine

@[expose] public section

/-!
# Additions to the logged array machine for the Chapter 5 descending generators

The write totals of the thesis are stated "excluding initialisation" (`thesis/definitions.tex`,
environment `totalWritesTheorem`). `Listing.chargedWrites` fixes the initialisation lines to 2
and 3, as in the ascending generators. The descending listings initialise on other lines, so
`writesOutside` takes the list of initialisation lines as an argument.
-/

namespace Thesis.Listing

/-- Writes on lines other than the given initialisation lines. -/
def writesOutside (init : List Nat) (ops : List Op) : Nat :=
  ops.countP fun op => op.isWrite && !init.contains op.line

section
variable (init : List Nat) (a b : List Op) (op : Op)

@[simp] theorem writesOutside_nil : writesOutside init [] = 0 := rfl
@[simp] theorem writesOutside_cons : writesOutside init (op :: a) =
    writesOutside init a + if op.isWrite && !init.contains op.line then 1 else 0 := by
  simp [writesOutside, List.countP_cons]
@[simp] theorem writesOutside_append :
    writesOutside init (a ++ b) = writesOutside init a + writesOutside init b := by
  simp [writesOutside]

end

/-- Read a cell addressed by its position in the list of cells. -/
theorem read_get {l : List Nat} {i v : Nat} (h : l[i]? = some v) (line : Nat) (log : List Op) :
    readCell line (i + 1) ⟨l.toArray, log⟩ =
      some (v, ⟨l.toArray, .read line (i + 1) v :: log⟩) := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h
  simp [readCell, e, Nat.succ_le_iff.mpr hi]

end Thesis.Listing
