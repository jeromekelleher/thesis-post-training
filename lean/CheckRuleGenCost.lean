import Thesis.Algorithms.RuleGenCost
import Lean.Data.Json

open Thesis.RuleGen

private def counts (σ : Nat → Nat) (n m : Nat) := (logRun σ n m 2048).map fun log =>
  ((operations log).count .read, loopWrites (operations log), (setup n m).length + loopWrites (operations log))

#guard counts id 1 1 == some (2, 1, 3)
#guard counts id 5 5 == some (2, 1, 3)
#guard counts (fun _ => 100) 5 1 == some (2, 1, 3)
#guard counts id 3 1 == some (6, 5, 7)
#guard counts id 5 1 == some (14, 13, 15)
#guard counts (fun _ => 1) 4 1 == some (16, 15, 17)
#guard counts (· + 2) 11 1 == some (14, 13, 15)
#guard (logRun id 3 1 2).map (List.map (fun i => i.innerWrites.length + 1)) == some [3, 1, 1]
#guard logRun (fun _ => 1) 4 1 6 == none
#guard logRun (fun _ => 1) 4 1 7 == logRun (fun _ => 1) 4 1 12
#guard loggedAdvance id 0 (seed 1 1) == none
#guard loggedAdvance id 2 ⟨0, #[1, 1]⟩ == none
#guard loggedAdvance id 2 ⟨1, #[1, 1]⟩ == none
#guard loggedFill id 2 1 1 0 #[9] == none

private def nonmono : Nat → Nat
  | 1 => 2
  | 3 => 1
  | _ => 10

#guard (logRun nonmono 5 1 10).map (List.map Iteration.visited) == some [[1,4], [5]]
#guard Thesis.IRC.C nonmono 5 1 == 4
#guard counts nonmono 5 1 == some (4, 3, 5)

def main : IO Unit := do
  let cases : List (String × (Nat → Nat) × Nat) :=
    [("all", fun _ => 1, 10), ("ascending", id, 25), ("distinct", (· + 1), 25)]
  for (name, σ, limit) in cases do
    for n in [1:limit+1] do
      for m in [1:n+1] do
        let some log := logRun σ n m 2048 | throw (IO.userError "incomplete run")
        for e in log do
          IO.println (Lean.Json.arr #[Lean.toJson name, Lean.toJson n, Lean.toJson m,
            Lean.toJson e.lastRead, Lean.toJson e.previousRead, Lean.toJson e.innerWrites,
            Lean.toJson e.finalWrite, Lean.toJson e.visited]).compress
