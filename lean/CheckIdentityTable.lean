import Thesis.IRC.IdentityTable
import Lean.Data.Json

open Thesis.IdentityTable

def main : IO Unit := do
  for (r, index) in rows.zipIdx do
    let bound := if r == .alladi || r == .gollnitzBig then 45 else 25
    for n in [1:bound+1] do
      let left := lhs r n
      let right := rhs r n
      unless left == (right : Int) do
        throw (IO.userError s!"row {index+1}, n={n}: restriction {left}, congruence {right}")
      IO.println (Lean.Json.arr #[Lean.toJson (index+1), Lean.toJson n, Lean.toJson left]).compress
