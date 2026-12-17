import Thesis.PartitionAlgorithms.RecAsc
import Thesis.PartitionAlgorithms.RecDesc
import Thesis.PartitionAlgorithms.RuleDesc
import Thesis.PartitionAlgorithms.AccelAsc
import Thesis.PartitionAlgorithms.AccelDesc
import Lean.Data.Json

open Thesis.Listing

private def emit (name : String) (n : Nat) (out : Option Memory) (setup lines visits : List Nat) :
    IO Unit := do
  let some final := out | throw (IO.userError s!"{name} faulted at {n}")
  let log := final.log
  IO.println (Lean.Json.mkObj [("name", Lean.toJson name), ("n", Lean.toJson n),
    ("parts", Lean.toJson (outputs log)), ("reads", Lean.toJson (reads log)),
    ("writes", Lean.toJson (writes log)), ("charged", Lean.toJson (writesOutside setup log)),
    ("frequencies", Lean.toJson (lines.map (freq log))),
    ("visits", Lean.toJson (visits.map (fun i => outputsAt i log)))]).compress

def main : IO Unit := do
  for n in [1:26] do
    let cells := Array.replicate n (n + 11)
    let descCells := #[n + 11] ++ Array.replicate n 1
    emit "RecAsc" n (Thesis.RecAsc.run n 1 cells) [] [1] []
    emit "RecDescPrinted" n (Thesis.RecDesc.run false 2 (2 * n) n descCells) [] [1] []
    emit "RecDescRepaired" n (Thesis.RecDesc.run true 2 (2 * n) n descCells) [] [1] []
    emit "RuleDesc" n (Thesis.RuleDesc.run n cells) [1] [8, 16] []
    emit "AccelAsc" n (Thesis.AccelAsc.run n cells) [2] [5, 10, 16, 22] [16, 22]
    if n == 1 then
      for size in [1, 2, 6] do
        unless (Thesis.AccelDesc.run n (Array.replicate size 37)).isNone do
          throw (IO.userError s!"expected AccelDesc fault at size {size}")
      IO.println "{\"name\":\"AccelDesc\",\"n\":1,\"faultSizes\":[1,2,6]}"
    else
      emit "AccelDesc" n (Thesis.AccelDesc.run n cells) [3, 4] [10, 16, 25, 30] [5, 30]
