module

public import Thesis.PartitionAlgorithms.RecDesc

@[expose] public section

namespace Thesis.RecDesc

open Thesis.Listing Thesis.PartitionAlgorithms

/-- The sentinel call generates the singleton even at n = 1, where the general call count changes. -/
theorem repaired_singleton (c : Nat) (spare : List Nat) :
    ∃ final, run true 2 2 1 (c :: 1 :: spare).toArray = some final ∧ outputs final.log = [[1]] := by
  obtain ⟨ops, eq, vis⟩ := repaired_run 2 2 1 [] spare c 1 [] (by decide) (by decide) (by decide)
  simp only [List.length_nil, List.nil_append, List.replicate_one, List.cons_append,
    List.nil_append, Nat.zero_add, List.append_nil] at eq
  refine ⟨_, by rw [run, eq]; rfl, ?_⟩
  simp [Memory.log, vis, descs_one]

/-- Lines 720–726. Generating via the children of RecDesc(2n,n,1) saves the root invocation. -/
theorem root_omission_calls {n : Nat} (hn : 1 < n) :
    invocations (2 * n) n = 1 + ∑ x ∈ Finset.Icc 1 n, invocations n x := by
  simpa [show 2 * n - n = n by omega] using
    invocations_recurrence (n := 2 * n) hn (by omega)

/-- Lines 720–726. A non-leaf root brackets its child loop by two writes. -/
theorem root_omission_writes {n : Nat} (hn : 1 < n) (first : Nat) (cells : List Nat)
    (room : 1 ≤ cells.length) (log : List Op) :
    recDesc false first (2 * n) n 1 ⟨cells.toArray, log⟩ =
      (forLoop false first n n 1 1 ⟨(cells.set 0 n).toArray,
        .test 2 false :: .write 1 1 n :: log⟩).bind (fun p => writeCell 8 1 1 p.2) ∧
    ∀ childLog : List Op, writes ([.write 1 1 n, .test 2 false] ++ childLog ++ [.write 8 1 1]) =
      writes childLog + 2 := by
  constructor
  · simpa [show 2 * n - n = n by omega] using
      printed_node first (2 * n) n 1 cells log (by omega) (by omega) (by decide) room
  · intro childLog
    simp [Op.isWrite]

end Thesis.RecDesc
