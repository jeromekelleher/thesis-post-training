module

public import Thesis.Algorithms.Tabulate
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Thesis.Tabulate

/-- A successful fill executes one push for each call with a positive counter.
The recursive argument goes down by one per push. The growth includes
calls whose feasibility test skips the earlier-row lookup. -/
theorem fill_growth (σ : Nat → Nat) (n : Nat) (previous : Table) (m : Nat)
    (row out : Array Nat) (h : fill σ n previous m row = some out) :
    out.size = row.size + m := by
  induction m generalizing row with
  | zero => simpa [fill] using (congrArg (Option.map Array.size) h).symm
  | succ m ih =>
    simp only [fill] at h
    cases right : row[n - (m + 2)]? with
    | none => simp [right] at h
    | some value =>
      by_cases hguard : m + 1 + σ (m + 1) ≤ n
      · cases left : cell? previous (n - (m + 1)) (σ (m + 1)) with
        | none => simp [right, hguard, left] at h
        | some v =>
          simp [right, hguard, left] at h
          have := ih _ h
          simp only [Array.size_push] at this
          omega
      · simp [right, hguard] at h
        have := ih _ h
        simp only [Array.size_push] at this
        omega

/-- Logical table size in cells. Each row is seeded with one diagonal
assignment and each subsequent push corresponds to one inner iteration. -/
def cellsStored (t : Table) := (t.toList.map Array.size).sum

def innerIterations (t : Table) := (t.toList.map (fun row => row.size - 1)).sum

theorem doubled_costs (σ : Nat → Nat) (N : Nat) {t : Table}
    (h : tabulate σ N = some t) :
    2 * cellsStored t = N * (N + 1) ∧ 2 * innerIterations t = N * (N - 1) := by
  induction N generalizing t with
  | zero => simp [tabulate] at h; subst t; decide
  | succ n ih =>
    cases prev : tabulate σ n with
    | none => simp [tabulate, prev] at h
    | some previous =>
      cases fillRun : fill σ (n + 1) previous n #[1] with
      | none => simp [tabulate, prev, fillRun] at h
      | some row =>
        simp [tabulate, prev, fillRun] at h
        subst t
        obtain ⟨space, time⟩ := ih prev
        have size := fill_growth σ (n + 1) previous n #[1] row fillRun
        simp only [List.size_toArray, List.length_cons, List.length_nil, Nat.zero_add] at size
        simp only [cellsStored, innerIterations, Array.toList_push, List.map_append,
          List.map_cons, List.map_nil, List.sum_append_nat, List.sum_cons, List.sum_nil,
          Nat.add_zero, size, Nat.add_sub_cancel_right] at *
        constructor
        · rw [Nat.mul_add, space]
          ring
        · cases n with
          | zero => simp_all
          | succ n =>
            simp only [Nat.succ_sub_one] at time ⊢
            rw [Nat.mul_add, time]
            have h : 1 + (n + 1) - 1 = n + 1 := by omega
            rw [h]
            ring

/-- Exact logical space and exact number of inner iterations on the actual
table produced by Tabulate. -/
theorem exact_cost (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (N : Nat) :
    ∃ t, tabulate σ N = some t ∧ cellsStored t = N * (N + 1) / 2 ∧
      innerIterations t = N * (N - 1) / 2 := by
  obtain ⟨t, run, _⟩ := tabulate_correct σ hpos N
  obtain ⟨space, time⟩ := doubled_costs σ N run
  exact ⟨t, run, by omega, by omega⟩

/-- Unit-cost interpretation of the Chapter 3 complexity claim. The per-iteration
budget includes evaluation of σ, addition of counts and indexed access. Taking
startup, perRow and perIteration independent of N gives the asymptotic bound. Space
counts stored count cells. N ≥ 1 absorbs the fixed startup in the quadratic bound. -/
theorem quadratic_bound (σ : Nat → Nat) (N : Nat) (hN : 0 < N) {t : Table}
    (run : tabulate σ N = some t) (startup perRow perIteration time : Nat)
    (budget : time ≤ startup + perRow * N + perIteration * innerIterations t) :
    cellsStored t ≤ N * N ∧ time ≤ (startup + perRow + perIteration) * (N * N) := by
  obtain ⟨space, inner⟩ := doubled_costs σ N run
  have square : N ≤ N * N := by simpa using Nat.mul_le_mul_left N (show 1 ≤ N by omega)
  have two := Nat.mul_le_mul_left N (show N + 1 ≤ N + N by omega)
  rw [Nat.mul_add N N N] at two
  have few := Nat.mul_le_mul_left N (show N - 1 ≤ N by omega)
  have work : innerIterations t ≤ N * N := by omega
  have fixed := Nat.mul_le_mul_left startup (show 1 ≤ N * N by omega)
  simp only [Nat.mul_one] at fixed
  have rows := Nat.mul_le_mul_left perRow square
  have iterations := Nat.mul_le_mul_left perIteration work
  rw [Nat.add_mul, Nat.add_mul]
  omega

end Thesis.Tabulate
