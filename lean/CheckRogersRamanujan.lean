-- A plain import exposes theorem bodies to the transitive axiom collector.
import Thesis.Examples.RogersRamanujan

open Thesis.Examples Thesis.IdentityTable

example : ∀ n, lhs .rogersRamanujan1 n = (rhs .rogersRamanujan1 n : Int) := rogersRamanujan_first_row
example : ∀ n, lhs .rogersRamanujan2 n = (rhs .rogersRamanujan2 n : Int) := rogersRamanujan_second_row
example : RogersRamanujanFirst := rogersRamanujan_first
example : RogersRamanujanSecond := rogersRamanujan_second

/-- info: 'Thesis.Examples.rogersRamanujan_first_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rogersRamanujan_first_row

/-- info: 'Thesis.Examples.rogersRamanujan_second_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rogersRamanujan_second_row
