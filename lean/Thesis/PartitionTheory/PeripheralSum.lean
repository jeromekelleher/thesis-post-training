module

public import Thesis.PartitionTheory.LastParts

@[expose] public section

/-!
# The floor-sum identity for p(n)

Source: `thesis/gap/gap.tex`, lines 1238–1380. The thesis obtains `the-ak-pn` from the
write count of RuleAsc. The proof here is direct. `context_sum` follows the two-term
recurrence for ascending compositions and yields a version for every first-part bound m:

  ∑ ⌊(a_{k-1} + a_k) / (a_{k-1} + 1)⌋ = 2A(n, m) - 1 - ⌊n/m⌋

over S(n, m) without [n]. The theorem is the case m = 1.

| Source | Declarations |
|---|---|
| `the-ak-pn` | `ak_pn`, `ak_pn_half`, and for every m `ak_pn_bounded` |
| ∑ μ = p(n) - n, lines 1290–1300 | `sum_mu` |
| `eqn-ak-pn-simplified` | `ak_pn_simplified`, `ak_pn_prefixed`, `ak_pn_partitions` |
| the sum is odd, lines 1355–1364 | `ak_pn_odd`, `ak_pn_odd_partitions` |
| `fig-ak-pn-simplified-illustration` | `illustration_five` |

Wording. Lines 1332–1335, the adjacent figure caption and 1620–1623 say that p(n) is the sum of these floors over all
partitions. The sum is 2p(n) - 1, as in `eqn-ak-pn-simplified`. At n = 2 it is 3 while
p(2) = 2 (`prose_sum_false`).
-/

namespace Thesis.PartitionTheory

open Thesis.IRC

/-- The summand ⌊(a_{k-1} + a_k) / (a_{k-1} + 1)⌋, with a_{k-1} = 0 for a singleton. -/
def ratio (l : List Nat) : Nat := (penult l + last l) / (penult l + 1)

/-- For k ≥ 2 the summand uses the last two entries of the list. -/
theorem ratio_eq {l : List Nat} (h : 2 ≤ l.length) :
    ratio l = (l[l.length - 2] + l[l.length - 1]) / (l[l.length - 2] + 1) := by
  rw [ratio, (last_two_eq h).1, (last_two_eq h).2]

theorem ratio_singleton (n : Nat) : ratio [n] = n := by
  simp [ratio, penult_singleton, last_singleton]

private theorem ratio_pair (c n : Nat) : ratio [c, n] = (c + n) / (c + 1) := rfl

/-- With at least two parts the summand does not see an additional first part. -/
private theorem ratio_cons (c : Nat) {l : List Nat} (h : 2 ≤ l.length) :
    ratio (c :: l) = ratio l := by
  obtain ⟨front, a, z, rfl⟩ := Terminal.exists_last_pair h
  rw [← List.cons_append]
  simp only [ratio, penult_append_pair, last_append_pair]

private theorem ircs_split {n m : Nat} (hm : 0 < m) (hmn : m < n) :
    ircs id n m = (ircs id (n - m) m).map (m :: ·) ++ ircs id n (m + 1) := by
  conv_lhs => rw [ircs]
  rw [dite_eq_left (show 0 < m ∧ m < n from ⟨hm, hmn⟩)]
  rfl

private theorem ircs_diagonal {n : Nat} (hn : 0 < n) : ircs id n n = [[n]] := by
  rw [ircs, dite_eq_right (show ¬(0 < n ∧ n < n) by omega),
    ite_eq_left (show 0 < n ∧ n = n from ⟨hn, rfl⟩)]

/-- The sum over S(n, m) when every composition is read after a part c. Only [n] depends
on c, and it contributes the last term. -/
theorem context_sum (c : Nat) {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ((ircs id n m).map fun l => ratio (c :: l)).sum + 1 + n / m =
      2 * C id n m + (c + n) / (c + 1) := by
  by_cases h : m < n
  · have second := context_sum c (n := n) (m := m + 1) (by omega) h
    have tails : (ircs id (n - m) m).map ((fun l => ratio (c :: l)) ∘ (m :: ·)) =
        (ircs id (n - m) m).map fun t => ratio (m :: t) := by
      refine List.map_congr_left fun t ht => ratio_cons c ?_
      have ne := ((mem_ircs_iff id (fun _ h => h) (n - m) m hm t).mp ht).1.1
      have := List.length_pos_iff.mpr ne
      simp only [List.length_cons]
      omega
    have count : C id n m = C id (n - m) m + C id n (m + 1) :=
      C_two_term id (fun _ h => h) n m hm h
    rw [ircs_split hm h, List.map_append, List.sum_append, List.map_map, tails, count]
    by_cases h2 : 2 * m ≤ n
    · have first := context_sum m (n := n - m) (m := m) hm (by omega)
      have total : m + (n - m) = n := by omega
      have quot : n / m = (n - m) / m + 1 := by
        rw [← Nat.add_div_right _ hm, Nat.sub_add_cancel hmn]
      rw [total] at first
      omega
    · have none : ircs id (n - m) m = [] := by
        rw [ircs, dite_eq_right (by omega), ite_eq_right (by omega)]
      have zero : C id (n - m) m = 0 := C_above id (n - m) m (by omega)
      have q1 : n / m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have q2 : n / (m + 1) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [none, zero, q1]
      rw [q2] at second
      simp only [List.map_nil, List.sum_nil]
      omega
  · obtain rfl : m = n := by omega
    rw [ircs_diagonal hm, C_diagonal id m hm, Nat.div_self hm]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ratio_pair]
    omega
termination_by (n, n - m)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

/-- The sum over all of S(n, m), with a_0 = 0 for the singleton. -/
theorem sum_ratio {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ∑ l ∈ ascendingFinset n m, ratio l + 1 + n / m = 2 * AFrom n m + n := by
  have h := context_sum 0 hm hmn
  rw [← List.sum_toFinset _ (ircs_nodup id (fun _ h => h) n m hm), Nat.zero_add, Nat.zero_add,
    Nat.div_one, ← AFrom_eq_C n hm] at h
  rw [← h]
  congr 2
  refine Finset.sum_congr rfl fun l hl => ?_
  have ne := ((mem_ascendingFinset hm).mp hl).1.1.1
  rw [ratio, ratio, (last_two_zero_cons ne).1, (last_two_zero_cons ne).2]

theorem singleton_mem {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) : [n] ∈ ascendingFinset n m :=
  (mem_ascendingFinset hm).mpr ((mem_ascendingFrom_iff n m [n]).mpr
    ⟨(bounded_singleton id (show 0 < n by omega)).1, hmn⟩)

/-- `the-ak-pn` for an arbitrary lower bound m on the first part. -/
theorem ak_pn_bounded {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    2 * AFrom n m = 1 + n / m + ∑ l ∈ ascendingFinset n m \ {[n]}, ratio l := by
  have h := sum_ratio hm hmn
  have split := Finset.add_sum_erase (ascendingFinset n m) ratio (singleton_mem hm hmn)
  rw [ratio_singleton] at split
  rw [Finset.sdiff_singleton_eq_erase]
  omega

/-- `the-ak-pn`, multiplied by 2. -/
theorem ak_pn {n : Nat} (hn : 0 < n) :
    2 * partitionCount n = 1 + n + ∑ l ∈ ascendingFinset n 1 \ {[n]}, ratio l := by
  have h := ak_pn_bounded (n := n) (m := 1) (by decide) hn
  rwa [AFrom_one_eq_partitionCount hn, Nat.div_one] at h

/-- `the-ak-pn` as printed, with the factor 1/2 in the rationals. -/
theorem ak_pn_half {n : Nat} (hn : 0 < n) :
    (partitionCount n : Rat) =
      1 / 2 * (1 + n + (∑ l ∈ ascendingFinset n 1 \ {[n]}, ratio l : Nat)) := by
  have h := congrArg (Nat.cast : Nat → Rat) (ak_pn hn)
  simp only [Rat.natCast_mul, Rat.natCast_add] at h
  grind

private theorem one_le_ratio {n : Nat} {l : List Nat} (h : IsAscending n l) (hne : l ≠ [n]) :
    1 ≤ ratio l := by
  rcases singleton_or_pair h.1.1 with ⟨z, rfl⟩ | ⟨front, a, z, rfl⟩
  · have : z = n := by simpa using h.1.2.1
    exact (hne (by rw [this])).elim
  · have hz : 0 < z := h.1.2.2 z (by simp)
    rw [ratio, penult_append_pair, last_append_pair]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- Lines 1290–1300: over S(n) without [n], the number μ of copies inserted by the
succession rule `lexsuccA` sums to p(n) - n. -/
theorem sum_mu {n : Nat} (hn : 0 < n) :
    ((∑ l ∈ ascendingFinset n 1 \ {[n]}, (ratio l - 1) : Nat) : Int) = partitionCount n - n := by
  have h := ak_pn hn
  have shift : ∑ l ∈ ascendingFinset n 1 \ {[n]}, ratio l =
      ∑ l ∈ ascendingFinset n 1 \ {[n]}, (ratio l - 1) +
        (ascendingFinset n 1 \ {[n]}).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨mem, ne⟩ := Finset.mem_sdiff.mp hl
    have := one_le_ratio (mem_ascendingFinset_one.mp mem) (by simpa using ne)
    omega
  have single := singleton_mem (n := n) (m := 1) (by decide) hn
  have card : (ascendingFinset n 1 \ {[n]}).card + 1 = partitionCount n := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_add_one single,
      ← C_id_eq_partitionCount hn]
    rfl
  omega

/-! ## The simplified form and its parity -/

/-- `eqn-ak-pn-simplified`, multiplied by 2. The summand of [n] is (0 + n) / (0 + 1). -/
theorem ak_pn_simplified {n : Nat} (hn : 0 < n) :
    2 * partitionCount n = 1 + ∑ l ∈ ascendingFinset n 1, ratio l := by
  have h := sum_ratio (n := n) (m := 1) (by decide) hn
  rw [AFrom_one_eq_partitionCount hn, Nat.div_one] at h
  omega

/-- The printed index set S'(n), obtained by prefixing 0 to every ascending composition. -/
def prefixed (n : Nat) : Finset (List Nat) := (ascendingFinset n 1).image (0 :: ·)

/-- Every member of S'(n) has two last entries, so the sum uses no default value. -/
theorem two_le_length_prefixed {n : Nat} {l : List Nat} (h : l ∈ prefixed n) : 2 ≤ l.length := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
  have := List.length_pos_iff.mpr (mem_ascendingFinset_one.mp ht).1.1
  simp only [List.length_cons]
  omega

/-- `eqn-ak-pn-simplified` over S'(n). -/
theorem ak_pn_prefixed {n : Nat} (hn : 0 < n) :
    2 * partitionCount n = 1 + ∑ l ∈ prefixed n, ratio l := by
  rw [ak_pn_simplified hn, prefixed, Finset.sum_image fun _ _ _ _ h => List.cons_injective h]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have ne := (mem_ascendingFinset_one.mp hl).1.1
  rw [ratio, ratio, (last_two_zero_cons ne).1, (last_two_zero_cons ne).2]

/-- The simplified identity over Mathlib's partitions, for the largest part y and the second
largest part x (0 when there is only one part). -/
theorem ak_pn_partitions {n : Nat} (hn : 0 < n) :
    2 * partitionCount n =
      1 + ∑ p : Nat.Partition n, (secondLargest p + largest p) / (secondLargest p + 1) := by
  rw [ak_pn_simplified hn, ← sum_last_two hn fun x y => (x + y) / (x + 1)]
  rfl

/-- Lines 1355–1364: the sum over S'(n) is congruent to 1 modulo 2. -/
theorem ak_pn_odd {n : Nat} (hn : 0 < n) : (∑ l ∈ prefixed n, ratio l) % 2 = 1 := by
  have := ak_pn_prefixed hn
  omega

theorem ak_pn_odd_partitions {n : Nat} (hn : 0 < n) :
    (∑ p : Nat.Partition n, (secondLargest p + largest p) / (secondLargest p + 1)) % 2 = 1 := by
  have := ak_pn_partitions hn
  omega

/-! ## Finite checks -/

/-- `fig-ak-pn-simplified-illustration`: the seven floors, in the printed order from top to
bottom, with 1 + ∑ = 14 = 2p(5). -/
theorem illustration_five :
    (ircs id 5 1).map ratio = [1, 1, 2, 1, 2, 1, 5] ∧ partitionCount 5 = 7 := by
  constructor
  · rw [ascending_five]
    decide
  · rw [show (5 : Int) = ((5 : Nat) : Int) from rfl, ← C_id_eq_partitionCount (by decide), C,
      ascending_five]
    decide

/-- The prose reading, with the sum itself equal to p(n), fails at n = 2. -/
theorem prose_sum_false :
    ¬ ∀ n : Nat, 0 < n → partitionCount n = ∑ l ∈ ascendingFinset n 1, ratio l := by
  intro h
  have bad := h 2 (by decide)
  have exact := ak_pn_simplified (n := 2) (by decide)
  have two : partitionCount (2 : Nat) = 2 := by
    rw [← AFrom_one_eq_partitionCount (by decide), AFrom_two_one]
  omega

end Thesis.PartitionTheory
