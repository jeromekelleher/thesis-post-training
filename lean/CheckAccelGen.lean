import Thesis.Algorithms.LexMinPrime
import Thesis.Algorithms.AccelGenCost

open Thesis.Listing

/-- Brute force, independent of `ircs`: all compositions of n, filtered. -/
def comps : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range (n + 1)).flatMap fun i =>
      if h : i ≤ n then (comps (n - i)).map ((i + 1) :: ·) else []
termination_by n => n
decreasing_by omega

def ok (σ : Nat → Nat) : List Nat → Bool
  | a :: b :: r => decide (σ a ≤ b) && ok σ (b :: r)
  | _ => true

def term (σ : Nat → Nat) (l : List Nat) : Bool :=
  match l.reverse with
  | z :: a :: _ => decide (σ a + σ (σ a) ≤ z)
  | _ => true

def main : IO Unit := do
  let cases : List (String × (Nat → Nat)) := [("one", fun _ => 1), ("two", fun _ => 2),
    ("id", id), ("succ", (· + 1)), ("double", (2 * ·)), ("step", fun x => if x < 3 then 1 else 5)]
  let mut count := 0
  for (name, σ) in cases do
    for n in [1:12] do
      let all := comps n
      for m in [1:n+1] do
        let want := all.filter fun l => ok σ l && decide (m ≤ l.headD 0)
        let t := (want.filter (term σ)).length
        let c := want.length
        -- garbage in every cell, and the smallest allowed array
        let cells := Array.replicate (max 2 n) 999
        let fail (s : String) : IO Unit := throw (IO.userError s!"{s} {name} {n} {m}")
        let some a := Thesis.AccelGen.run σ n m cells | fail "accel fault"
        let some ((line, parts), l) := Thesis.LexMinPrime.run σ n m (Array.replicate n 999) | fail "lexmin fault"
        unless outputs a.log == want do fail "visits"
        unless outputsAt 18 a.log == want.filter (fun l => !term σ l) do fail "nonterminal visits"
        unless outputsAt 23 a.log == want.filter (term σ) do fail "terminal visits"
        unless reads a.log == 2*t && writes a.log == 2*c+1 && chargedWrites a.log + 1 == 2*c do fail "accel cost"
        unless [4,5,6,7,8,9,10,11,12,14,15,16,17,18,19,20,22,23].map (freq a.log) ==
          [t+1,t,t,t,2*t-1,t-1,t-1,t-1,t-1,t,c,c-t,c-t,c-t,c-t,c-t,t,t] do fail "accel lines"
        unless some parts == want.head? && line == (if term σ parts then 16 else 13) do fail "lexmin"
        unless writes l.log == parts.length && reads l.log == 0 do fail "lexmin cost"
        count := count + 1
  IO.println s!"{count} cases agree"
  -- One cell fewer than max 2 n faults, so the capacity bound is sharp for σ = 1.
  unless (Thesis.AccelGen.run (fun _ => 1) 6 1 (Array.replicate 5 0)).isNone do
    throw (IO.userError "expected capacity fault")
