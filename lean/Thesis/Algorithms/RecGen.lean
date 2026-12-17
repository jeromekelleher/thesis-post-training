module

public import Thesis.IRC.EnumerationSteps

@[expose] public section

namespace Thesis.RecGen

open Thesis.IRC

/-- Unrolled control flow of the listing. A branch writes, calls at the next index,
then resumes the while loop at the original index. -/
inductive Step where
  | visit (n : Nat)
  | branch (m : Nat) (body next : Step)

def program (σ : Nat → Nat) (n m : Nat) : Step :=
  if h : 0 < m ∧ m < n ∧ m + σ m ≤ n then
    .branch m (program σ (n - m) (σ m)) (program σ n (m + 1))
  else
    .visit n
termination_by (n, n - m)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

/-- Reference semantics with separate prefix and suffix. `runArray_refines` relates
this description of the recursion tree to execution on a single indexed array. -/
def run : Step → List Nat → List Nat → Option (List Nat × List (List Nat))
  | .visit n, pre, slots =>
    match slots with
    | [] => none
    | _ :: tail => some (n :: tail, [pre ++ [n]])
  | .branch m body next, pre, slots =>
    match slots with
    | [] => none
    | _ :: tail =>
      match run body (pre ++ [m]) tail with
      | none => none
      | some (returned, first) =>
        match run next pre (m :: returned) with
        | none => none
        | some (buffer, second) => some (buffer, first ++ second)

/-! The enumeration steps now live in `Thesis.IRC`. These names keep their original statements. -/

theorem recgen_ircs_branch (σ : Nat → Nat) (n m : Nat) (h : 0 < m ∧ m < n) :
    ircs σ n m =
      (ircs σ (n - m) (σ m)).map (m :: ·) ++ ircs σ n (m + 1) := ircs_eq_append σ n m h

theorem recgen_ircs_empty (σ : Nat → Nat) (n m : Nat) (h : n < m) :
    ircs σ n m = [] := ircs_eq_nil σ n m h

theorem recgen_ircs_stop (σ : Nat → Nat)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (n m : Nat) (hm : 0 < m) (hmn : m ≤ n)
    (h : ¬(0 < m ∧ m < n ∧ m + σ m ≤ n)) :
    ircs σ n m = [[n]] := ircs_eq_singleton σ hmono n m hm hmn h

theorem run_correct (σ : Nat → Nat)
    (hpos : ∀ k, 0 < k → 0 < σ k)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    (n m : Nat) (pre slots : List Nat)
    (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n) (hlen : n ≤ slots.length) :
    ∃ out,
      run (program σ n m) pre slots =
        some (out, (ircs σ n m).map (pre ++ ·)) ∧
      out.length = slots.length := by
  cases slots with
  | nil =>
    simp at hlen
    omega
  | cons a tail =>
    rw [program]
    split
    · rename_i h
      have hlt : m < n := h.2.1
      have hfit : m + σ m ≤ n := h.2.2
      have hlen' : n ≤ tail.length + 1 := by simpa using hlen
      obtain ⟨returned, hbody, hbodylen⟩ :=
        run_correct σ hpos hmono (n - m) (σ m) (pre ++ [m]) tail
          (by omega) (hpos m hm) (by omega) (by omega)
      obtain ⟨out, hnext, houtlen⟩ :=
        run_correct σ hpos hmono n (m + 1) pre (m :: returned)
          hn (by omega) (by omega) (by simp only [List.length_cons]; omega)
      refine ⟨out, ?_, ?_⟩
      · simp only [run, hbody, hnext]
        rw [recgen_ircs_branch σ n m ⟨hm, hlt⟩]
        simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
      · simpa [hbodylen] using houtlen
    · rename_i h
      refine ⟨n :: tail, ?_, by simp⟩
      rw [recgen_ircs_stop σ hmono n m hm hmn h]
      simp [run]
termination_by (n, n - m)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

theorem guard_iff (σ : Nat → Nat) (hpos : ∀ k, 0 < k → 0 < σ k)
    {m n : Nat} (hm : 0 < m) :
    (0 < m ∧ m < n ∧ m + σ m ≤ n) ↔ m + σ m ≤ n := by
  have := hpos m hm
  omega

/-- Execute the listing at zero-based cursor k. A visit reads the prefix from
the updated array. A recursive call returns the entire array for the next iteration. -/
def runArray : Step → Nat → Array Nat → Option (Array Nat × List (List Nat))
  | .visit n, k, a => do
    if h : k < a.size then
      let updated := a.set k n h
      return (updated, [updated.toList.take (k + 1)])
    else none
  | .branch m body next, k, a => do
    if h : k < a.size then
      let (returned, first) ← runArray body (k+1) (a.set k m h)
      let (out, second) ← runArray next k returned
      return (out, first ++ second)
    else none

private theorem set_cursor (pre tail : List Nat) (v x : Nat) :
    (pre ++ v :: tail).toArray.set pre.length x (by simp) =
      (pre ++ x :: tail).toArray := by
  apply Array.toList_inj.mp
  simp

/-- For every initial array split at k, both interpreters emit the same visits.
On return, the whole segment below k still has its original contents. -/
theorem runArray_refines (code : Step) (pre slots : List Nat) :
    runArray code pre.length (pre ++ slots).toArray =
      (run code pre slots).map (fun (tail, rows) => ((pre ++ tail).toArray, rows)) := by
  induction code generalizing pre slots with
  | visit n =>
    cases slots with
    | nil => simp [runArray, run]
    | cons v tail =>
      have ht : (pre ++ n :: tail).take (pre.length+1) = pre ++ [n] := by
        simpa using (List.take_left (l₁ := pre ++ [n]) (l₂ := tail))
      simp [runArray, run, ht]
  | branch m body next ihBody ihNext =>
    cases slots with
    | nil => simp [runArray, run]
    | cons v tail =>
      have h : pre.length < (pre ++ v :: tail).toArray.size := by simp
      have hb := ihBody (pre ++ [m]) tail
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at hb
      simp only [runArray, h, ↓reduceDIte, set_cursor, hb, run]
      cases hbody : run body (pre ++ [m]) tail with
      | none => rfl
      | some pair =>
        obtain ⟨returned, first⟩ := pair
        simp [ihNext pre (m :: returned), Option.bind_map]
        cases run next pre (m :: returned) <;> rfl

/-- Start at array index zero (the listing’s first cell) with exactly n cells. -/
def visits (σ : Nat → Nat) (n m : Nat) : Option (List (List Nat)) :=
  (runArray (program σ n m) 0 (Array.replicate n 0)).map Prod.snd

theorem visits_exact (σ : Nat → Nat) (hpos : ∀ k, 0 < k → 0 < σ k)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    visits σ n m = some (ircs σ n m) := by
  obtain ⟨_, hrun, _⟩ := run_correct σ hpos hmono n m [] (List.replicate n 0)
    (by omega) hm hmn (by simp)
  have ha := runArray_refines (program σ n m) [] (List.replicate n 0)
  simpa [visits, ha, hrun] using congrArg (Option.map Prod.snd) ha

/-- RecGen halts within its array, visits precisely the admissible compositions,
and visits each once in strictly increasing lexicographic order. -/
theorem correct (σ : Nat → Nat) (hpos : ∀ k, 0 < k → 0 < σ k)
    (hmono : ∀ a b, 0 < a → a ≤ b → σ a ≤ σ b)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ∃ output, visits σ n m = some output ∧
      (∀ l, l ∈ output ↔ Bounded σ n m l) ∧
      output.Pairwise (List.Lex (· < ·)) ∧ output.Nodup :=
  ⟨_, visits_exact σ hpos hmono hm hmn, mem_ircs_iff σ hpos n m hm,
    ircs_pairwise_lex σ hpos n m hm, ircs_nodup σ hpos n m hm⟩

end Thesis.RecGen
