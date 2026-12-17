module

public import Extensions.SuccessorBijection
public import Extensions.Background.Partitions
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Floor-sum identities for restricted classes of partitions

`Extensions.SuccessorBijection` gives 1 + ∑ (μ(l) + 1) = 2C(n) over the compositions of any class
with an interpart restriction σ satisfying σ(x) ≤ σ(x+1) + 1. Here μ(l) + 1 is the greatest L
for which the chain x+1, σ(x+1), … of L parts has sum at most x + y, where x and y are the last
two parts of l and x = 0 for a singleton. Closed forms of L give the identities below.

| Class | σ(x) | L | Declaration |
|---|---|---|---|
| all partitions | x | ⌊(x+y)/(x+1)⌋ | `partitions_sum` |
| distinct parts | x+1 | ⌊(√((2x+1)² + 8(x+y)) - (2x+1))/2⌋ | `distinct_sum` |
| Rogers–Ramanujan | x+2 | ⌊(√(x² + 4(x+y)) - x)/2⌋ | `rogersRamanujan_sum` |
| 2-Hickerson | 2x | ⌊log₂(⌊(x+y)/(x+1)⌋ + 1)⌋ | `hickerson_sum` |

`partitions_pred` is the form 1 + ∑ ⌊(y-1)/(x+1)⌋ = p(n), over Mathlib's partitions.
`table_sum` covers the restrictions of all thirteen rows of the Chapter 3 identity table.
-/

namespace Extensions.PartitionTheory

open Extensions.IRC Extensions.SuccessorBijection

/-! ## The number of parts written -/

/-- The sum of the first k parts of the chain m, σ(m), σ(σ(m)), …. -/
def chainSum (σ : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | m, k + 1 => m + chainSum σ (σ m) k

/-- L parts are written exactly when the chain of L parts fits in the total. -/
theorem lt_chainParts_succ_iff (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m : Nat}
    (hm : 0 < m) (hmn : m ≤ n) (j : Nat) :
    j + 1 ≤ chainParts σ n m + 1 ↔ chainSum σ m (j + 1) ≤ n := by
  rw [Nat.succ_le_succ_iff]
  induction j generalizing n m with
  | zero => simp [chainSum, hmn]
  | succ j ih =>
    rw [lt_chainParts_iff, chainSum]
    by_cases h : m + σ m ≤ n
    · rw [ih (hpos m hm) (by omega)]
      omega
    · have : σ m ≤ chainSum σ (σ m) (j + 1) := Nat.le_add_right ..
      omega

/-- A number with the same lower bounds as the chain is the number of parts written. -/
theorem chainParts_eq (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m L : Nat}
    (hm : 0 < m) (hmn : m ≤ n) (h : ∀ j, j + 1 ≤ L ↔ chainSum σ m (j + 1) ≤ n) :
    chainParts σ n m + 1 = L := by
  have key := fun j => (lt_chainParts_succ_iff σ hpos hm hmn j).trans (h j).symm
  have one := (key (chainParts σ n m)).mp (Nat.le_refl _)
  have two := (key (L - 1)).mpr (by omega)
  omega

theorem last_pos {l : List Nat} (h : l ≠ []) (pos : ∀ x ∈ l, 0 < x) : 0 < last l := by
  rcases singleton_or_pair h with ⟨z, rfl⟩ | ⟨front, a, z, rfl⟩
  · exact pos z (by simp)
  · rw [last_append_pair]
    exact pos z (by simp)

/-- For m = 1 the two cases of `inserted` agree, with second last part 0 for a singleton. -/
theorem inserted_eq (σ : Nat → Nat) {l : List Nat} (h : l ≠ []) :
    inserted σ 1 l = chainParts σ (penult l + last l) (penult l + 1) := by
  rcases singleton_or_pair h with ⟨z, rfl⟩ | ⟨front, a, z, rfl⟩
  · rw [penult_singleton, last_singleton, Nat.zero_add, Nat.zero_add]
    rfl
  · rw [inserted_append_pair, penult_append_pair, last_append_pair]

/-- The identity for a class with a closed form L(x, y) for the number of parts written. -/
theorem class_sum (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (hdip : DipsByOne σ)
    (L : Nat → Nat → Nat)
    (hL : ∀ x y j, 0 < y → (j + 1 ≤ L x y ↔ chainSum σ (x + 1) (j + 1) ≤ x + y))
    {n : Nat} (hn : 0 < n) :
    2 * C σ n 1 = 1 + ∑ l ∈ (ircs σ n 1).toFinset, L (penult l) (last l) := by
  rw [← sum_written σ hpos hdip Nat.one_pos hn, Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [List.mem_toFinset, mem_ircs_iff σ hpos n 1 Nat.one_pos] at hl
  have hy : 0 < last l := last_pos hl.1.1 hl.1.2.2.1
  rw [inserted_eq σ hl.1.1]
  exact chainParts_eq σ hpos (Nat.succ_pos _) (by omega) fun j => hL _ _ j hy

/-! ## Closed forms -/

theorem chainSum_id (m k : Nat) : chainSum id m k = k * m := by
  induction k with
  | zero => simp [chainSum]
  | succ k ih => rw [chainSum, id, ih]; ring

theorem chainSum_shift (d m k : Nat) :
    2 * chainSum (· + d) m (k + 1) = (k + 1) * (2 * m + d * k) := by
  induction k generalizing m with
  | zero => simp [chainSum]
  | succ k ih => rw [chainSum, Nat.mul_add, ih]; ring

theorem chainSum_double (m k : Nat) : chainSum (2 * ·) m k + m = m * 2 ^ k := by
  induction k generalizing m with
  | zero => simp [chainSum]
  | succ k ih =>
    have h := ih (2 * m)
    rw [chainSum, pow_succ]
    linarith

/-- The greatest L with L(L + q) ≤ M. -/
theorem le_root_iff (q M L : Nat) :
    L ≤ (Nat.sqrt (q * q + 4 * M) - q) / 2 ↔ L * (L + q) ≤ M := by
  have hq : q ≤ Nat.sqrt (q * q + 4 * M) := Nat.le_sqrt.mpr (Nat.le_add_right _ _)
  rw [Nat.le_div_iff_mul_le (by decide), Nat.le_sub_iff_add_le hq, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

/-! ## The classes -/

/-- All partitions: this is `the-ak-pn` again, now from the bijection. -/
theorem partitions_sum {n : Nat} (hn : 0 < n) :
    2 * partitionCount n = 1 + ∑ l ∈ ascendingFinset n 1, (penult l + last l) / (penult l + 1) := by
  rw [← C_id_eq_partitionCount hn]
  refine class_sum id (fun _ h => h) (dipsByOne_of_mono fun _ _ _ h => h)
    (fun x y => (x + y) / (x + 1)) (fun x y j _ => ?_) hn
  rw [chainSum_id, Nat.le_div_iff_mul_le (Nat.succ_pos x)]

/-- The sum of ⌊(y-1)/(x+1)⌋ over all partitions of n, for largest part y and second largest
part x, is p(n) - 1. -/
theorem partitions_pred {n : Nat} (hn : 0 < n) :
    partitionCount n =
      1 + ∑ p : Nat.Partition n, (largest p - 1) / (secondLargest p + 1) := by
  rw [← C_id_eq_partitionCount hn, ← sum_last_two hn fun x y => (y - 1) / (x + 1),
    ← sum_inserted id (fun _ h => h) (dipsByOne_of_mono fun _ _ _ h => h) Nat.one_pos hn,
    Nat.add_comm]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have asc := mem_ascendingFinset_one.mp hl
  have hy : 0 < last l := last_pos asc.1.1 asc.1.2.2
  have h := chainParts_eq id (fun _ h => h) (n := penult l + last l) (m := penult l + 1)
    (L := (penult l + last l) / (penult l + 1)) (Nat.succ_pos _) (by omega)
    (fun j => by rw [chainSum_id, Nat.le_div_iff_mul_le (Nat.succ_pos _)])
  have e : (penult l + last l) / (penult l + 1) = (last l - 1) / (penult l + 1) + 1 := by
    rw [← Nat.add_div_right _ (Nat.succ_pos _)]
    congr 1
    omega
  rw [inserted_eq id asc.1.1]
  exact Nat.succ_injective (h.trans e)

/-- Partitions into distinct parts. -/
theorem distinct_sum {n : Nat} (hn : 0 < n) :
    2 * C (· + 1) n 1 = 1 + ∑ l ∈ (ircs (· + 1) n 1).toFinset,
      (Nat.sqrt ((2 * penult l + 1) * (2 * penult l + 1) + 4 * (2 * (penult l + last l))) -
        (2 * penult l + 1)) / 2 := by
  refine class_sum (· + 1) (fun _ _ => Nat.succ_pos _) (dipsByOne_of_mono fun _ _ _ h => by omega)
    (fun x y => (Nat.sqrt ((2 * x + 1) * (2 * x + 1) + 4 * (2 * (x + y))) - (2 * x + 1)) / 2)
    (fun x y j _ => ?_) hn
  have h := chainSum_shift 1 (x + 1) j
  have e : (j + 1) * (2 * (x + 1) + 1 * j) = (j + 1) * (j + 1 + (2 * x + 1)) := by ring
  rw [le_root_iff]
  omega

/-- Partitions whose parts differ by at least two, as in the first Rogers–Ramanujan identity. -/
theorem rogersRamanujan_sum {n : Nat} (hn : 0 < n) :
    2 * C (· + 2) n 1 = 1 + ∑ l ∈ (ircs (· + 2) n 1).toFinset,
      (Nat.sqrt (penult l * penult l + 4 * (penult l + last l)) - penult l) / 2 := by
  refine class_sum (· + 2) (fun _ _ => Nat.succ_pos _) (dipsByOne_of_mono fun _ _ _ h => by omega)
    (fun x y => (Nat.sqrt (x * x + 4 * (x + y)) - x) / 2) (fun x y j _ => ?_) hn
  have h := chainSum_shift 2 (x + 1) j
  have e : (j + 1) * (2 * (x + 1) + 2 * j) = 2 * ((j + 1) * (j + 1 + x)) := by ring
  rw [le_root_iff]
  omega

/-- 2-Hickerson partitions, where each part is at least twice the one before it. -/
theorem hickerson_sum {n : Nat} (hn : 0 < n) :
    2 * C (2 * ·) n 1 = 1 + ∑ l ∈ (ircs (2 * ·) n 1).toFinset,
      Nat.log 2 ((penult l + last l) / (penult l + 1) + 1) := by
  refine class_sum (2 * ·) (fun _ h => by omega) (dipsByOne_of_mono fun _ _ _ h => by omega)
    (fun x y => Nat.log 2 ((x + y) / (x + 1) + 1)) (fun x y j _ => ?_) hn
  have e : (2 ^ (j + 1) - 1) * (x + 1) = chainSum (2 * ·) (x + 1) (j + 1) := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, ← chainSum_double, Nat.add_sub_cancel]
  rw [Nat.le_log_iff_pow_le (by decide) (Nat.succ_ne_zero _), ← e,
    ← Nat.le_div_iff_mul_le (Nat.succ_pos x)]
  exact (Nat.sub_le_iff_le_add (b := 1)).symm

/-- Every restriction in the Chapter 3 identity table satisfies the identity, for every lower
bound m on the first part. -/
theorem table_sum (r : IdentityTable.Row) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ∑ l ∈ (ircs (IdentityTable.restriction r) n m).toFinset,
      (inserted (IdentityTable.restriction r) m l + 1) + 1 =
        2 * C (IdentityTable.restriction r) n m := by
  refine sum_written _ (fun x hx => ?_) (fun x hx => ?_) hm hmn
  · cases r <;> simp only [IdentityTable.restriction] <;> omega
  · cases r <;> simp only [IdentityTable.restriction, List.mem_cons, List.not_mem_nil, or_false]
      <;> (repeat' split) <;> omega

/-! ## Example -/

/-- The bijection on the partitions of 5. Each source is listed with its images. -/
theorem fill_five :
    (ircs id 5 1).map (fun l =>
      (l, (List.range (inserted id 1 l)).map fun j => fill id 1 l (j + 1))) =
        [([1, 1, 1, 1, 1], []), ([1, 1, 1, 2], []), ([1, 1, 3], [[1, 2, 2]]), ([1, 2, 2], []),
         ([1, 4], [[2, 3]]), ([2, 3], []),
         ([5], [[1, 4], [1, 1, 3], [1, 1, 1, 2], [1, 1, 1, 1, 1]])] := by
  rw [ascending_five]
  simp [inserted, chainParts, LexMin.greedy, fill, cut, List.range_succ]

end Extensions.PartitionTheory
