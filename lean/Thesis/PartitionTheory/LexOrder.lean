module

public import Thesis.PartitionTheory.Basic
public import Thesis.Generation.LexSucc

@[expose] public section

/-!
# Lexicographic minimum and successor of ascending compositions

Source: `thesis/gap/gap.tex`, lines 974–1087. The set S(n) \ ⟨n⟩ in `def-lexsuccA` (line 996)
is read as S(n) \ {⟨n⟩}, as printed in `the-lexsuccA`.

| Source | Declarations |
|---|---|
| `def-lexminA` | `LexMin.IsMinimum id`, `isMinimum_iff` |
| `eqn-rec-lexminA` | `greedy_recurrence` |
| `lem-lexminA` | `lexMinA`, `greedy_eq_lexMinA`, `lexMinA_isMinimum`, `minimum_eq_lexMinA` |
| `def-lexsuccA` | `LexSucc.IsSuccessor id`, `isSuccessor_iff` |
| `the-lexsuccA` | `lexsuccA` |
-/

namespace Thesis.PartitionTheory

open Thesis.IRC

/-- The Chapter 4 minimum at σ = id is the least element of S(n, m). -/
theorem isMinimum_iff (n m : Nat) (l : List Nat) :
    LexMin.IsMinimum id n m l ↔
      l ∈ ascendingFrom n m ∧ ∀ r ∈ ascendingFrom n m, l = r ∨ l < r := by
  simp only [LexMin.IsMinimum, mem_ascendingFrom_iff]
  rfl

/-- The Chapter 4 successor at σ = id, m = 1 is the immediate successor in S(n). -/
theorem isSuccessor_iff (n : Nat) (p q : List Nat) :
    LexSucc.IsSuccessor id n 1 p q ↔
      IsAscending n p ∧ IsAscending n q ∧ p < q ∧
        ∀ r, IsAscending n r → p < r → q = r ∨ q < r := by
  have e (l : List Nat) : Bounded id n 1 l ↔ IsAscending n l := by
    rw [← mem_ascendingFrom_iff, ascendingFrom_one]
    rfl
  simp only [LexSucc.IsSuccessor, e]
  rfl

/-- `eqn-rec-lexminA`, with its side condition 2m > n for the singleton. -/
theorem greedy_recurrence {n m : Nat} (hm : 0 < m) :
    LexMin.greedy id n m =
      if 2 * m > n then [n] else m :: LexMin.greedy id (n - m) m := by
  rw [LexMin.greedy]
  by_cases h : 2 * m > n
  · rw [ite_eq_left h, dite_eq_right (by simp only [id]; omega)]
  · rw [ite_eq_right h, dite_eq_left (by simp only [id]; omega)]
    rfl

/-- The right-hand side of `eqn-lexminA`: μ copies of m, then n - μm, where μ = ⌊n/m⌋ - 1. -/
def lexMinA (n m : Nat) : List Nat :=
  List.replicate (n / m - 1) m ++ [n - (n / m - 1) * m]

/-- The recurrence and the closed form agree. -/
theorem greedy_eq_lexMinA {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    LexMin.greedy id n m = lexMinA n m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [greedy_recurrence hm]
    split
    · rename_i h
      have one : n / m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      simp [lexMinA, one]
    · rename_i h
      have step : n / m = (n - m) / m + 1 := by
        rw [← Nat.add_div_right _ hm, Nat.sub_add_cancel hmn]
      have pos : 1 ≤ (n - m) / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
      obtain ⟨k, hk⟩ : ∃ k, (n - m) / m = k + 1 := ⟨(n - m) / m - 1, by omega⟩
      rw [ih (n - m) (by omega) (by omega), lexMinA, lexMinA, step, hk]
      simp only [Nat.add_sub_cancel, List.replicate_succ, List.cons_append, Nat.add_mul,
        Nat.one_mul]
      congr 3
      omega

/-- `lem-lexminA`: the closed form is the least element of S(n, m) for positive m ≤ n. -/
theorem lexMinA_isMinimum {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    LexMin.IsMinimum id n m (lexMinA n m) :=
  greedy_eq_lexMinA hm hmn ▸
    LexMin.greedy_minimum id (fun _ h => h) (fun _ _ _ h => h) n m hm hmn

/-- The first member of the ordered enumeration is the closed form. -/
theorem minimum_eq_lexMinA {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    LexMin.minimum? id n m = some (lexMinA n m) := by
  rw [← LexMin.run_eq_minimum id (fun _ h => h) (fun _ _ _ h => h) n m hm hmn,
    LexMin.run_eq_greedy id (fun _ h => h) n m hm hmn, greedy_eq_lexMinA hm hmn]

/-- `the-lexsuccA`. Every ascending composition of n other than [n] ends in a pair
a = a_{k-1}, z = a_k. With m = a + 1, n' = a + z and μ = ⌊n'/m⌋ - 1, its immediate successor
keeps the first k - 2 parts and continues with μ copies of m and n' - μm. -/
theorem lexsuccA {n : Nat} {p : List Nat} (hp : IsAscending n p) (hne : p ≠ [n]) :
    ∃ front a z, p = front ++ [a, z] ∧
      let m := a + 1
      let n' := a + z
      let μ := n' / m - 1
      let q := front ++ (List.replicate μ m ++ [n' - μ * m])
      LexSucc.successor? id p = some q ∧ LexSucc.IsSuccessor id n 1 p q := by
  have hb : Bounded id n 1 p := by
    rw [← mem_ascendingFrom_iff, ascendingFrom_one]
    exact hp
  cases e : p.reverse with
  | nil => exact (hp.1.1 (by simpa using congrArg List.reverse e)).elim
  | cons z rest =>
    cases rest with
    | nil =>
      have ep : p = [z] := by simpa using congrArg List.reverse e
      have ez : z = n := by simpa [ep] using hp.1.2.1
      exact (hne (by rw [ep, ez])).elim
    | cons a rev =>
      have ep : p = rev.reverse ++ [a, z] := by
        simpa [List.append_assoc] using congrArg List.reverse e
      have hz : 0 < z := hp.1.2.2 z (by simp [ep])
      refine ⟨rev.reverse, a, z, ep, ?_, ?_⟩
      · rw [LexSucc.successor?, e]
        simp only [minimum_eq_lexMinA (show 0 < a + 1 by omega) (show a + 1 ≤ a + z by omega)]
        rfl
      · subst ep
        exact LexSucc.successor_of_minimum id rev.reverse hb
          (lexMinA_isMinimum (by omega) (by omega))

/-- The example Λ(10, 3) = 334 on lines 984–991. -/
example : lexMinA 10 3 = [3, 3, 4] := by decide

end Thesis.PartitionTheory
