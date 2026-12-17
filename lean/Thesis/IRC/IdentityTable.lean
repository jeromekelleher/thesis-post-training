module

public import Thesis.IRC.Counting

@[expose] public section

namespace Thesis.IdentityTable

/-- The thirteen rows of the Chapter 3 table, in print order. -/
inductive Row where
  | distinct | rogersRamanujan1 | rogersRamanujan2 | evenNoRepeat | oddNoRepeat
  | gollnitzGordon1 | gollnitzGordon2 | gollnitz1 | gollnitz2 | schur1 | schur2
  | alladi | gollnitzBig
  deriving Repr, DecidableEq

def rows : List Row := [.distinct, .rogersRamanujan1, .rogersRamanujan2, .evenNoRepeat,
  .oddNoRepeat, .gollnitzGordon1, .gollnitzGordon2, .gollnitz1, .gollnitz2,
  .schur1, .schur2, .alladi, .gollnitzBig]

def restriction : Row → Nat → Nat
  | .distinct, x => x + 1
  | .rogersRamanujan1, x | .rogersRamanujan2, x => x + 2
  | .evenNoRepeat, x => x + (if x % 2 = 0 then 1 else 0)
  | .oddNoRepeat, x => x + (if x % 2 = 1 then 1 else 0)
  | .gollnitzGordon1, x | .gollnitzGordon2, x => x + 2 + (if x % 2 = 0 then 1 else 0)
  | .gollnitz1, x | .gollnitz2, x => x + 2 + (if x % 2 = 1 then 1 else 0)
  | .schur1, x | .schur2, x => x + 3 + (if x % 3 = 0 then 1 else 0)
  | .alladi, x => x + 6 + (if x % 2 = 0 then 1 else 0)
  | .gollnitzBig, x => x + 6 + (if x % 6 ∈ [0, 1, 3] then 1 else 0)

/-- Compute the restriction side in integers, including the signed corrections. -/
def lhs (r : Row) (n : Nat) : Int :=
  let c := fun m => (IRC.counter (restriction r) n m : Int)
  match r with
  | .rogersRamanujan2 | .gollnitz2 => c 2
  | .gollnitzGordon2 => c 3
  | .alladi => c 1 - c 2 + c 3
  | .gollnitzBig => c 2 - c 3 + c 4
  | _ => c 1

def permitted : Row → Nat → Bool
  | .distinct, x | .alladi, x => x % 2 == 1
  | .rogersRamanujan1, x => [1, 4].contains (x % 5)
  | .rogersRamanujan2, x => [2, 3].contains (x % 5)
  | .evenNoRepeat, x => x % 4 != 0
  | .oddNoRepeat, x => x % 4 != 2
  | .gollnitzGordon1, x => [1, 4, 7].contains (x % 8)
  | .gollnitzGordon2, x => [3, 4, 5].contains (x % 8)
  | .gollnitz1, x => x % 4 != 3
  | .gollnitz2, x => x % 4 != 1
  | .schur1, x => [1, 5].contains (x % 6)
  | .schur2, x => x % 3 != 0
  | .gollnitzBig, x => [2, 4, 5].contains (x % 6)

def requiresDistinct : Row → Bool
  | .gollnitz1 | .gollnitz2 | .schur2 | .alladi | .gollnitzBig => true
  | _ => false

/-- Enumerate all ascending partitions, then check the congruences and the
distinct-parts flag on the right side. -/
def rhs (r : Row) (n : Nat) : Nat :=
  ((IRC.ircs id n 1).filter fun l =>
    l.all (permitted r) && (!requiresDistinct r || decide l.Nodup)).length

def printedAlladi (n : Nat) : Int :=
  let c := fun m => (IRC.counter (restriction .alladi) n m : Int)
  c 2 - c 1 + c 3

def printedGollnitzBig (n : Nat) : Int :=
  let c := fun m => (IRC.counter (restriction .gollnitzBig) n m : Int)
  c 3 - c 2 + c 4

/-- Witnesses for the two reversed differences in the printed table. -/
theorem printed_witnesses :
    printedAlladi 1 = -1 ∧ rhs .alladi 1 = 1 ∧
    printedGollnitzBig 2 = -1 ∧ rhs .gollnitzBig 2 = 1 := by
  simp [printedAlladi, printedGollnitzBig, IRC.counter, rhs, IRC.ircs,
    requiresDistinct, permitted]

/-- Bounded evidence for the thirteen rows. -/
def checkThrough (bound : Nat) : Bool :=
  rows.all fun r => (List.range bound).all fun k => lhs r (k+1) == (rhs r (k+1) : Int)

end Thesis.IdentityTable
