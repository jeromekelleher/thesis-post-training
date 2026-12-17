module

public import Thesis.Algorithms.ListingMachine
public import Thesis.Algorithms.RuleAscCount
public import Thesis.Generation.Terminal
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Ordered enumerations behind the Chapter 5 generators

Source: `thesis/gap/gap.tex`.

| Source | Lines | Declarations |
|---|---|---|
| `def-ascending-composition-functions`, σ(x) = x | 108–115, 2003–2012 | `C_id` |
| `cor-nnac`, `cor-ntac` | 2219–2237 | `N_id`, `T_id` |
| p(n - 1) < p(n) for n > 1 | 754–755 | `partitionCount_pred_lt` |
| `def-descending-composition` | 136–142 | `IsDescending`, `isDescending_iff_mem` |
| reverse lexicographic order | 1390–1396 | `descs`, `descs_pairwise` |
| number of 1s in all partitions | 1546–1549 | `ones_in_partitions` |
| partitions containing a 2 | 2669–2672 | `twos_in_partitions` |

The counting facts are proved here from the recurrences of the two enumerations, so that the
cost theorems of this directory have no open mathematical hypotheses.
-/

namespace Thesis.PartitionAlgorithms

open Thesis.IRC

/-! ## Ascending compositions -/

theorem id_pos : ∀ x, 0 < x → 0 < id x := fun _ h => h

theorem id_mono : ∀ a b, 0 < a → a ≤ b → id a ≤ id b := fun _ _ _ h => h

/-- The enumeration used for RuleAsc is the Chapter 3 enumeration for σ(x) = x. -/
theorem parts_eq_ircs (x y : Nat) (hx : 0 < x) :
    RuleAsc.parts x y = ircs id (x + y) x := by
  rw [RuleAsc.parts]
  split
  · rename_i h
    rw [Listing.ircs_push id hx (by omega), parts_eq_ircs x (y - x) hx,
      parts_eq_ircs (x + 1) (y - 1) (by omega), show x + (y - x) = y by omega,
      show x + 1 + (y - 1) = x + y by omega]
    rfl
  · rename_i h
    rw [Listing.ircs_stop id id_mono hx (show y < id x by simp only [id]; omega)]
termination_by y
decreasing_by all_goals omega

/-- The compositions counted by C(n, 1) for σ(x) = x correspond to the partitions of n. -/
theorem C_id {n : Nat} (hn : 0 < n) : C id n 1 = partitionCount n := by
  rw [← counter_eq_C id id_pos n 1 (by omega), ← length_ircs, ← RuleAsc.visit_count n hn,
    RuleAsc.visits_parts, parts_eq_ircs 1 (n - 1) (by omega), show 1 + (n - 1) = n by omega]

theorem C_id_stop {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) (h : n < 2 * m) : C id n m = 1 := by
  rw [← counter_eq_C id id_pos n m hm, ← length_ircs,
    IRC.ircs_eq_singleton id id_mono n m hm hmn (by simp only [id]; omega)]
  rfl

/-- `the-ntac`, lines 2163–2211, in additive form. -/
theorem T_id_add (n m : Nat) (hm : 0 < m) (hmn : 2 * m ≤ n) (hn : 3 ≤ n) :
    Terminal.T id n m + C id (n - 2) m = C id n m := by
  have two := C_two_term id id_pos n m hm (by omega)
  simp only [id] at two
  by_cases h3 : 3 * m ≤ n
  · have step := Terminal.T_step id id_pos (n := n) (m := m) hm (by simp only [id]; omega)
    simp only [id] at step
    by_cases h4 : n = 3
    · obtain rfl : m = 1 := by omega
      subst h4
      have t1 := Terminal.T_base id id_pos id_mono (n := 2) (m := 1) (by omega) (by omega) (by simp)
      have t2 := Terminal.T_base id id_pos id_mono (n := 3) (m := 2) (by omega) (by omega) (by simp)
      have c0 := C_two_term id id_pos 2 1 (by omega) (by omega)
      have c1 := C_id_stop (n := 1) (m := 1) (by omega) (by omega) (by omega)
      have c2 := C_id_stop (n := 2) (m := 2) (by omega) (by omega) (by omega)
      have c3 := C_id_stop (n := 3) (m := 2) (by omega) (by omega) (by omega)
      simp [c1, c2] at c0
      simp [t1, t2, c0, c3] at step two ⊢
      omega
    · have small := C_two_term id id_pos (n - 2) m hm (by omega)
      simp only [id] at small
      have a := T_id_add (n - m) m hm (by omega) (by omega)
      have b := T_id_add n (m + 1) (by omega) (by omega) hn
      rw [show n - m - 2 = n - 2 - m by omega] at a
      omega
  · have base := Terminal.T_base id id_pos id_mono (n := n) (m := m) hm (by omega)
      (by simp only [id]; omega)
    have first := C_id_stop (n := n - m) (m := m) hm (by omega) (by omega)
    by_cases h2 : 2 * (m + 1) ≤ n
    · have small := C_two_term id id_pos (n - 2) m hm (by omega)
      simp only [id] at small
      have next := T_id_add n (m + 1) (by omega) h2 hn
      have base' := Terminal.T_base id id_pos id_mono (n := n) (m := m + 1) (by omega) (by omega)
        (by simp only [id]; omega)
      have first' := C_id_stop (n := n - 2 - m) (m := m) hm (by omega) (by omega)
      omega
    · have a := C_id_stop (n := n) (m := m + 1) (by omega) (by omega) (by omega)
      have b := C_id_stop (n := n - 2) (m := m) hm (by omega) (by omega)
      omega
termination_by (n, n - m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

theorem T_add_N {n : Nat} (hn : 0 < n) :
    Terminal.T id n 1 + Terminal.N id n 1 = partitionCount n := by
  rw [← C_id hn, Terminal.C_eq_T_add_N id id_pos n 1 (by omega)]

/-- `cor-nnac`, lines 2229–2237: n has p(n - 2) nonterminal ascending compositions. -/
theorem N_id {n : Nat} (hn : 0 < n) :
    Terminal.N id n 1 = partitionCount ((n : Int) - 2) := by
  have split := Terminal.C_eq_T_add_N id id_pos n 1 (by omega)
  by_cases h : 3 ≤ n
  · have t := T_id_add n 1 (by omega) (by omega) h
    have c := C_id (n := n - 2) (by omega)
    rw [show ((n - 2 : Nat) : Int) = (n : Int) - 2 by omega] at c
    omega
  · have t := Terminal.T_base id id_pos id_mono (n := n) (m := 1) (by omega) (by omega)
      (by simp only [id]; omega)
    obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
    · have c := C_id_stop (n := 1) (m := 1) (by omega) (by omega) (by omega)
      have p : partitionCount (((1 : Nat) : Int) - 2) = 0 := rfl
      omega
    · have c := C_two_term id id_pos 2 1 (by omega) (by omega)
      have c1 := C_id_stop (n := 1) (m := 1) (by omega) (by omega) (by omega)
      have c2 := C_id_stop (n := 2) (m := 2) (by omega) (by omega) (by omega)
      have p : partitionCount (((2 : Nat) : Int) - 2) = 1 := by
        change Fintype.card (Nat.Partition 0) = 1
        simp
      simp [c1, c2] at c
      omega

/-- `cor-ntac`, lines 2219–2227. -/
theorem T_id {n : Nat} (hn : 0 < n) :
    Terminal.T id n 1 = partitionCount n - partitionCount ((n : Int) - 2) := by
  have := T_add_N hn
  rw [N_id hn] at this
  omega

/-- Lines 754–755, quoted there as well known. -/
theorem partitionCount_pred_lt {n : Nat} (hn : 1 < n) :
    partitionCount ((n : Int) - 1) < partitionCount n := by
  have two := C_two_term id id_pos n 1 (by omega) hn
  have rest := C_sum id id_pos n (1 + 1) (by omega) (by omega)
  have c := C_id (n := n - 1) (by omega)
  rw [show ((n - 1 : Nat) : Int) = (n : Int) - 1 by omega] at c
  rw [C_id (by omega)] at two
  simp only [id] at two
  omega

theorem partitionCount_pos (n : Nat) : 0 < partitionCount n :=
  Fintype.card_pos (α := Nat.Partition n)

/-! ## Descending compositions -/

/-- `def-descending-composition`, lines 136–142. -/
def IsDescending (n : Nat) (l : List Nat) : Prop :=
  l.sum = n ∧ l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, 0 < x

/-- The descending compositions of n with all parts at most m, in reverse lexicographic
order. The first block has first part m. -/
def descs (n m : Nat) : List (List Nat) :=
  if _h0 : n = 0 then [[]]
  else if _hm : m = 0 then []
  else if _h : m ≤ n then (descs (n - m) m).map (m :: ·) ++ descs n (m - 1)
  else descs n (m - 1)
termination_by (n, m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

@[simp] theorem descs_zero (m : Nat) : descs 0 m = [[]] := by rw [descs]; simp

theorem descs_bound_zero {n : Nat} (hn : 0 < n) : descs n 0 = [] := by
  rw [descs]; simp [show n ≠ 0 by omega]

theorem descs_step {n m : Nat} (hm : 0 < m) (h : m ≤ n) :
    descs n m = (descs (n - m) m).map (m :: ·) ++ descs n (m - 1) := by
  conv_lhs => rw [descs]
  simp [show n ≠ 0 by omega, show m ≠ 0 by omega, h]

theorem descs_above {n m : Nat} (h : n ≤ m) : descs n m = descs n n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · by_cases e : m = n
    · rw [e]
    · rw [descs, ← descs_above (n := n) (m := m - 1) (by omega)]
      simp [show n ≠ 0 by omega, show m ≠ 0 by omega, show ¬ m ≤ n by omega]
termination_by m

theorem descs_self {n : Nat} (hn : 0 < n) : descs n n = [n] :: descs n (n - 1) := by
  rw [descs_step hn (Nat.le_refl n)]
  simp

theorem descs_one (n : Nat) : descs n 1 = [List.replicate n 1] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descs_step (by omega) (by omega), descs_bound_zero (by omega)]
    simp [ih, List.replicate_succ]

theorem mem_descs (n m : Nat) (l : List Nat) :
    l ∈ descs n m ↔ IsDescending n l ∧ ∀ x ∈ l, x ≤ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases l with
    | nil => simp [IsDescending]
    | cons a t =>
      simp only [descs_zero, List.mem_singleton, reduceCtorEq, false_iff]
      rintro ⟨⟨s, _, p⟩, _⟩
      have := p a (by simp)
      simp at s
      omega
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [descs_bound_zero hn]
      cases l with
      | nil => simp [IsDescending]; omega
      | cons a t =>
        simp only [List.not_mem_nil, false_iff]
        rintro ⟨⟨_, _, p⟩, b⟩
        have := p a (by simp)
        have := b a (by simp)
        omega
    · by_cases h : m ≤ n
      · rw [descs_step hm h, List.mem_append, List.mem_map, mem_descs n (m - 1) l]
        simp only [mem_descs (n - m) m]
        constructor
        · rintro (⟨t, ⟨⟨s, d, p⟩, b⟩, rfl⟩ | ⟨v, b⟩)
          · refine ⟨⟨by simp; omega, List.pairwise_cons.mpr ⟨b, d⟩, ?_⟩, ?_⟩
            · simpa using ⟨hm, p⟩
            · simpa using b
          · exact ⟨v, fun x hx => by have := b x hx; omega⟩
        · rintro ⟨⟨s, d, p⟩, b⟩
          cases l with
          | nil => simp at s; omega
          | cons a t =>
            have ha := b a (by simp)
            obtain ⟨da, dt⟩ := List.pairwise_cons.mp d
            by_cases e : a = m
            · subst e
              left
              refine ⟨t, ⟨⟨by simp at s; omega, dt, fun x hx => p x (by simp [hx])⟩, da⟩, rfl⟩
            · right
              refine ⟨⟨s, d, p⟩, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · have := da x hx
                omega
      · rw [descs_above (by omega), ← descs_above (n := n) (m := m - 1) (by omega),
          mem_descs n (m - 1) l]
        refine and_congr_right fun v => ⟨fun b x hx => by have := b x hx; omega, fun b x hx => ?_⟩
        have := List.single_le_sum (fun _ _ => Nat.zero_le _) x hx
        have := v.1
        omega
termination_by (n, m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-- The compositions listed for the bound n are exactly the descending compositions of n. -/
theorem isDescending_iff_mem (n : Nat) (l : List Nat) : IsDescending n l ↔ l ∈ descs n n := by
  rw [mem_descs]
  refine ⟨fun v => ⟨v, fun x hx => ?_⟩, fun h => h.1⟩
  have := List.single_le_sum (fun _ _ => Nat.zero_le _) x hx
  have := v.1
  omega

/-- The order is strictly decreasing in the lexicographic order. -/
theorem descs_pairwise (n m : Nat) :
    (descs n m).Pairwise (fun a b => List.Lex (· < ·) b a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [descs_bound_zero hn]
    · by_cases h : m ≤ n
      · rw [descs_step hm h, List.pairwise_append, List.pairwise_map]
        refine ⟨(descs_pairwise (n - m) m).imp fun h => List.Lex.cons h,
          descs_pairwise n (m - 1), ?_⟩
        intro a ha b hb
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨⟨s, _⟩, hb⟩ := (mem_descs n (m - 1) b).mp hb
        cases b with
        | nil => simp at s; omega
        | cons x xs => exact List.Lex.rel (by have := hb x (by simp); omega)
      · rw [descs_above (by omega), ← descs_above (n := n) (m := m - 1) (by omega)]
        exact descs_pairwise n (m - 1)
termination_by (n, m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

theorem descs_nodup (n m : Nat) : (descs n m).Nodup :=
  (descs_pairwise n m).imp fun {a b} h => (ne_of_lt (show b < a from h)).symm

/-! ### Counting -/

/-- The number of partitions of n with all parts at most m. -/
def P (n m : Nat) : Nat := (descs n m).length

@[simp] theorem P_zero (m : Nat) : P 0 m = 1 := by simp [P]

theorem P_one (n : Nat) : P n 1 = 1 := by simp [P, descs_one]

theorem P_step {n m : Nat} (hm : 0 < m) (h : m ≤ n) : P n m = P (n - m) m + P n (m - 1) := by
  simp [P, descs_step hm h]

theorem P_above {n m : Nat} (h : n ≤ m) : P n m = P n n := by simp [P, descs_above h]

theorem valid_one_iff (n : Nat) (hn : 0 < n) (l : List Nat) :
    RuleAsc.Valid n 1 l ↔ IsDescending n l.reverse := by
  simp only [RuleAsc.Valid, RuleAsc.ordered_iff, IsDescending, List.sum_reverse,
    List.pairwise_reverse, List.mem_reverse]
  constructor
  · rintro ⟨_, s, d, p⟩
    exact ⟨s, d, p⟩
  · rintro ⟨s, d, p⟩
    refine ⟨?_, s, d, p⟩
    rintro rfl
    simp at s
    omega

/-- Reversing the parts identifies the two classes, lines 161–165 and 198–212. -/
theorem P_self (n : Nat) : P n n = partitionCount n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [partitionCount]
  · have perm : ((RuleAsc.visits (RuleAsc.trace n)).map List.reverse).Perm (descs n n) := by
      refine (List.perm_ext_iff_of_nodup ?_ (descs_nodup n n)).mpr fun l => ?_
      · exact List.Nodup.map List.reverse_injective
          ((RuleAsc.visits_sorted n).imp fun h => ne_of_lt h)
      · rw [List.mem_map, ← isDescending_iff_mem]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact (valid_one_iff n hn t).mp ((RuleAsc.visits_iff n hn t).mp ht)
        · intro h
          refine ⟨l.reverse, (RuleAsc.visits_iff n hn _).mpr ((valid_one_iff n hn _).mpr ?_), ?_⟩
          · simpa using h
          · simp
    rw [P, ← perm.length_eq, List.length_map, RuleAsc.visit_count n hn]

theorem P_of_le {n m : Nat} (h : n ≤ m) : P n m = partitionCount n := by
  rw [P_above h, P_self]

/-- The total number of 1s in a list of compositions. -/
def ones (L : List (List Nat)) : Nat := (L.map (List.count 1)).sum

@[simp] theorem ones_append (K L : List (List Nat)) : ones (K ++ L) = ones K + ones L := by
  simp [ones]

theorem ones_map_cons {m : Nat} (hm : m ≠ 1) (L : List (List Nat)) :
    ones (L.map (m :: ·)) = ones L := by
  simp [ones, Function.comp_def, hm]

/-- Deleting a 1 in every possible way: the 1s in the partitions of n with parts at most m
are counted by the partitions of 0, …, n - 1 with parts at most m. -/
theorem ones_descs (n m : Nat) (hm : 0 < m) :
    ones (descs n m) = ∑ j ∈ Finset.range n, P j m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ones]
  by_cases h1 : m = 1
  · subst h1
    simp [ones, descs_one, P_one]
  by_cases h : m ≤ n
  · rw [descs_step hm h, ones_append, ones_map_cons h1, ones_descs (n - m) m hm,
      ones_descs n (m - 1) (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
    rw [Finset.sum_range_add, Finset.sum_range_add, show m + d - m = d by omega]
    have low : ∑ j ∈ Finset.range m, P j (m - 1) = ∑ j ∈ Finset.range m, P j m :=
      Finset.sum_congr rfl fun j hj => by
        have := Finset.mem_range.mp hj
        rw [P_above (n := j) (m := m - 1) (by omega), P_above (n := j) (m := m) (by omega)]
    have high : ∑ j ∈ Finset.range d, P (m + j) m =
        ∑ j ∈ Finset.range d, P j m + ∑ j ∈ Finset.range d, P (m + j) (m - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [P_step hm (by omega), show m + j - m = j by omega]
    omega
  · rw [descs_above (by omega), ← descs_above (n := n) (m := m - 1) (by omega),
      ones_descs n (m - 1) (by omega)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    rw [P_above (n := j) (m := m - 1) (by omega), P_above (n := j) (m := m) (by omega)]
termination_by (n, m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-- The sum p(1) + … + p(n - 1) in the thesis. -/
def partitionSum (n : Nat) : Nat := ∑ x ∈ Finset.Icc 1 n, partitionCount x

theorem range_sum_partitionCount {n : Nat} (hn : 0 < n) :
    ∑ j ∈ Finset.range n, partitionCount j = 1 + partitionSum (n - 1) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), partitionSum]
  congr 1

theorem partitionSum_pred {n : Nat} (hn : 0 < n) :
    partitionSum n = partitionSum (n - 1) + partitionCount n := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [partitionSum, partitionSum, Finset.sum_Icc_succ_top (by omega)]
  rfl

/-- Lines 1546–1549, cited there from Honsberger: the partitions of n contain
1 + p(1) + … + p(n - 1) parts of size 1 altogether. -/
theorem ones_in_partitions {n : Nat} (hn : 0 < n) :
    ones (descs n n) = 1 + partitionSum (n - 1) := by
  rw [ones_descs n n hn, ← range_sum_partitionCount hn]
  refine Finset.sum_congr rfl fun j hj => P_of_le ?_
  have := Finset.mem_range.mp hj
  omega

/-- The number of listed compositions which contain the part 2. -/
def twos (L : List (List Nat)) : Nat := L.countP (2 ∈ ·)

@[simp] theorem twos_append (K L : List (List Nat)) : twos (K ++ L) = twos K + twos L := by
  simp [twos]

theorem twos_map_cons {m : Nat} (hm : m ≠ 2) (L : List (List Nat)) :
    twos (L.map (m :: ·)) = twos L := by
  simp [twos, List.countP_map, Function.comp_def, hm.symm]

theorem twos_map_two (L : List (List Nat)) : twos (L.map (2 :: ·)) = L.length := by
  simp [twos, List.countP_map, Function.comp_def]

theorem twos_one (n : Nat) : twos (descs n 1) = 0 := by
  simp [twos, descs_one, List.mem_replicate]

/-- Deleting one part 2 is a bijection onto the partitions of n - 2. -/
theorem twos_descs (n m : Nat) (hn : 2 ≤ n) (hm : 2 ≤ m) : twos (descs n m) = P (n - 2) m := by
  by_cases h2 : m = 2
  · subst h2
    rw [descs_step (by omega) hn, twos_append, twos_map_two, twos_one]
    rfl
  by_cases h : m ≤ n
  · rw [descs_step (by omega) h, twos_append, twos_map_cons h2, twos_descs n (m - 1) hn (by omega)]
    by_cases h' : m + 2 ≤ n
    · rw [twos_descs (n - m) m (by omega) hm, P_step (n := n - 2) (m := m) (by omega) (by omega),
        show n - m - 2 = n - 2 - m by omega]
    · have none : twos (descs (n - m) m) = 0 := by
        rw [twos, List.countP_eq_zero]
        intro l hl
        have v := ((mem_descs _ _ _).mp hl).1.1
        simp only [decide_eq_true_eq]
        intro mem
        have := List.single_le_sum (fun _ _ => Nat.zero_le _) 2 mem
        omega
      rw [none, P_above (n := n - 2) (m := m - 1) (by omega),
        P_above (n := n - 2) (m := m) (by omega)]
      omega
  · rw [descs_above (by omega), ← descs_above (n := n) (m := m - 1) (by omega),
      twos_descs n (m - 1) hn (by omega), P_above (n := n - 2) (m := m - 1) (by omega),
      P_above (n := n - 2) (m := m) (by omega)]
termination_by (n, m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-- Lines 2669–2672, quoted there as well known. -/
theorem twos_in_partitions {n : Nat} (hn : 2 ≤ n) :
    twos (descs n n) = partitionCount ((n : Int) - 2) := by
  rw [twos_descs n n hn hn, P_of_le (by omega), show ((n - 2 : Nat) : Int) = (n : Int) - 2 by omega]

end Thesis.PartitionAlgorithms
