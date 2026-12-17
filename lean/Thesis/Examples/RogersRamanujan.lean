module

public import Thesis.Examples.Identities
public import PaperLib.NumberTheory.QSeries.RogersRamanujanPartitions

public section

/-!
# Rogers–Ramanujan rows from PaperLib

`Nat.Partition.card_rogersRamanujan_first` and `Nat.Partition.card_rogersRamanujan_second` from
the pinned FormalPapers package prove the two propositions stated in `Thesis.Examples.Identities`.
At n = 0 the table rows read 0 = 0, because the list-based counters omit the empty partition.
-/

namespace Thesis.Examples

open Thesis.IdentityTable Finset

theorem isGapTwo_iff_gapAtLeast {n : Nat} (p : Nat.Partition n) :
    p.IsGapTwo ↔ GapAtLeast 2 p.parts := by
  rw [Nat.Partition.isGapTwo_iff, gapAtLeast_two_iff]

theorem rogersRamanujan_first : RogersRamanujanFirst := fun n => by
  rw [← Nat.Partition.card_rogersRamanujan_first n]
  exact congrArg _ (Finset.filter_congr fun p _ => (isGapTwo_iff_gapAtLeast p).symm)

theorem rogersRamanujan_second : RogersRamanujanSecond := fun n => by
  rw [← Nat.Partition.card_rogersRamanujan_second n]
  exact congrArg _ (Finset.filter_congr fun p _ =>
    and_congr_left fun _ => (isGapTwo_iff_gapAtLeast p).symm)

/-- Row 2 of the table, for every n. -/
theorem rogersRamanujan_first_row (n : Nat) :
    lhs .rogersRamanujan1 n = (rhs .rogersRamanujan1 n : Int) :=
  rogersRamanujan_first_row_iff.mpr rogersRamanujan_first n

/-- Row 3 of the table, for every n. -/
theorem rogersRamanujan_second_row (n : Nat) :
    lhs .rogersRamanujan2 n = (rhs .rogersRamanujan2 n : Int) :=
  rogersRamanujan_second_row_iff.mpr rogersRamanujan_second n

end Thesis.Examples
