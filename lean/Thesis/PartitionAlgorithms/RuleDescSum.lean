module

public import Thesis.PartitionAlgorithms.RuleDesc
public import Thesis.PartitionTheory.Descending

@[expose] public section

/-!
# The sum implied by the analysis of RuleDesc (Chapter 5)

Source: `thesis/gap/gap.tex`, lines 1620–1653, equation `eqn-sum-pn-m-n'`:

  p(1) + … + p(n - 1) = ∑ (⌊n'/m⌋ - [n' mod m = 0])

over the descending compositions d_1 … d_k of n other than 1…1, where q is the index of the
rightmost part different from 1, m = d_q - 1 and n' = d_q + k - q.

| Source | Declarations |
|---|---|
| index set D(n) without 1…1 | `domain`, `mem_domain` |
| q, lines 1643–1645 | `IsRightmost`, `existsUnique_rightmost`, `rightmost` |
| 1…1 must be excluded, lines 1645–1648 | `no_rightmost_ones`, `RuleDesc.mainLoop_halt` |
| m, n' and the summand | `mOf`, `nOf`, `summand`, `bounds`, `le_quotient_iff` |
| the summand is ⌊(k - q)/(d_q - 1)⌋ + 1 | `summand_simplified` |
| `eqn-lexsuccD`, lines 1416–1430 | `lexsuccD`, `lexsuccD_form` |
| `eqn-sum-pn-m-n'` | `sum_pn_m_n`, `sum_pn_m_n_rightmost` |
| μ copies are inserted at each transition, lines 1625–1630 | `transition`, `mainLoop_halts` |
| the transition visits the successor | `transition_lexsuccD` |
| μ as a change of length | `length_lexsuccD`, `summand_eq_growth` |
| the sum is the frequency of the inner loop, lines 1630–1634 | `run_inner_loop` |
| examples on lines 1432–1443 | `example_32`, `example_5531111` |

The printed identity is correct for every positive n. At n = 1 both sides are empty sums.

Derivation. The proof counts directly and does not use RuleDesc. `block_sum` shows, for every
bound m on the parts, that the summands over the compositions of n with parts at most m add up
to the number of 1s in them minus ⌈n/m⌉. The case m = n is the identity, by the count of 1s in
all partitions. The thesis instead sums μ over the transitions of a run. That summation is not
formalised here. `transition` describes one step from an arbitrary composition in the index set,
and `run_inner_loop` equates two totals which are proved separately: the frequency of the inner
loop in a run, and the sum.

Interpretation. `summand_eq_growth` proves, for a single d, that μ is the growth in length from d
to `lexsuccD d` plus the number of 1s in d. `sum_eq_ones` proves that the sum is the number of 1s
in all partitions of n, minus 1. The second statement is not derived from the first. That would
need a proof that a run passes from each visited d to `lexsuccD d`, so that the lengths telescope
from 1 to n.

Wording. The thesis calls q a "value", but it is used as an index. Likewise line 1488 inserts the
copies "from index d_q onwards", where the index is q. The inner loop is on lines 13–17 of the
listing, not on lines 11–15. `RuleDesc` records the other corrections to the listing and to the
line numbers.
-/

namespace Thesis.RuleDescSum

open Thesis.Listing Thesis.PartitionAlgorithms
open Thesis.PartitionTheory (descendingFinset mem_descendingFinset)

/-! ## The printed terms -/

/-- The index set of the sum: all descending compositions of n except n copies of 1. -/
def domain (n : Nat) : Finset (List Nat) := descendingFinset n \ {List.replicate n 1}

/-- The one-based index q satisfies d_j > 1 for 1 ≤ j ≤ q and d_j = 1 for q < j ≤ k. The part
d_j is `d[j - 1]`, so the conditions are stated for i = j - 1. The range 1 ≤ q ≤ k is implicit in
the thesis. Without 1 ≤ q the two printed conditions would admit q = 0 for 1…1. -/
structure IsRightmost (d : List Nat) (q : Nat) : Prop where
  pos : 1 ≤ q
  le : q ≤ d.length
  big : ∀ i, (h : i < d.length) → i < q → 1 < d[i]
  ones : ∀ i, (h : i < d.length) → q ≤ i → d[i] = 1

/-- m = d_q - 1 -/
def mOf (d : List Nat) (q : Nat) : Int := (d[q - 1]?.getD 0 : Nat) - 1

/-- n' = d_q + (k - q) -/
def nOf (d : List Nat) (q : Nat) : Int := (d[q - 1]?.getD 0 : Nat) + ((d.length : Int) - q)

/-- ⌊n'/m⌋ - [n' mod m = 0], over the integers. -/
def summand (d : List Nat) (q : Nat) : Int :=
  nOf d q / mOf d q - if nOf d q % mOf d q = 0 then 1 else 0

/-- The right-hand side of `eqn-lexsuccD`: d_1 … d_{q-1}, then μ copies of m, then n' - μm. This
is the printed formula. The thesis introduces it as the immediate lexicographic predecessor of d,
which is not proved in this file. For q as in `IsRightmost` the conversions to `Nat` lose nothing,
by `lexsuccD_form`. -/
def lexsuccD (d : List Nat) (q : Nat) : List Nat :=
  d.take (q - 1) ++ List.replicate (summand d q).toNat (mOf d q).toNat ++
    [(nOf d q - summand d q * mOf d q).toNat]

/-- q computed by a scan from the right. -/
def rightmost (d : List Nat) : Nat := d.length - (d.reverse.takeWhile (· == 1)).length

/-! ## The index q -/

theorem IsRightmost.unique {d : List Nat} {q r : Nat} (hq : IsRightmost d q)
    (hr : IsRightmost d r) : q = r := by
  rcases Nat.lt_trichotomy q r with h | h | h
  · have l := hr.le
    have a := hq.ones q (by omega) (Nat.le_refl q)
    have b := hr.big q (by omega) h
    omega
  · exact h
  · have l := hq.le
    have a := hr.ones r (by omega) (Nat.le_refl r)
    have b := hq.big r (by omega) h
    omega

/-- The index splits the word into the parts before d_q, the part d_q and k - q parts 1. -/
theorem IsRightmost.split {d : List Nat} {q : Nat} (h : IsRightmost d q) :
    ∃ front v r, d = front ++ v :: List.replicate r 1 ∧ q = front.length + 1 ∧ 2 ≤ v ∧
      ∀ x ∈ front, 1 < x := by
  have pos := h.pos
  have le := h.le
  refine ⟨d.take (q - 1), d[q - 1], d.length - q, ?_, ?_, h.big (q - 1) (by omega) (by omega), ?_⟩
  · have tail : d.drop q = List.replicate (d.length - q) 1 := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop]
      exact h.ones _ _ (by omega)
    have cons := List.drop_eq_getElem_cons (l := d) (i := q - 1) (by omega)
    rw [show q - 1 + 1 = q by omega, tail] at cons
    rw [← cons, List.take_append_drop]
  · rw [List.length_take]
    omega
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_take] at hi
    rw [List.getElem_take]
    exact h.big _ _ (by omega)

theorem isRightmost_form {front : List Nat} {v : Nat} (r : Nat) (hf : ∀ x ∈ front, 1 < x)
    (hv : 2 ≤ v) : IsRightmost (front ++ v :: List.replicate r 1) (front.length + 1) where
  pos := by omega
  le := by simp
  big i h hi := by
    by_cases e : i < front.length
    · rw [List.getElem_append_left e]
      exact hf _ (List.getElem_mem e)
    · obtain rfl : i = front.length := by omega
      simp
      omega
  ones i h hi := by
    rw [List.getElem_append_right (by omega), List.getElem_cons]
    simp [show i - front.length ≠ 0 by omega]

theorem rightmost_form (front : List Nat) {v : Nat} (r : Nat) (hv : 2 ≤ v) :
    rightmost (front ++ v :: List.replicate r 1) = front.length + 1 := by
  have scan : ((front ++ v :: List.replicate r 1).reverse.takeWhile (· == 1)).length = r := by
    simp [show v ≠ 1 by omega]
  rw [rightmost, scan]
  simp
  omega

private theorem exists_form (d : List Nat) :
    (∃ x ∈ d, x ≠ 1) → ∃ front v r, d = front ++ v :: List.replicate r 1 ∧ v ≠ 1 := by
  induction d using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rintro ⟨y, hy, ne⟩
    by_cases hx : x = 1
    · subst hx
      obtain ⟨front, v, r, rfl, hv⟩ := ih ⟨y, by simpa [ne] using hy, ne⟩
      exact ⟨front, v, r + 1, by simp [List.replicate_succ'], hv⟩
    · exact ⟨l, x, 0, by simp, hx⟩

theorem mem_domain {n : Nat} {d : List Nat} :
    d ∈ domain n ↔ PartitionTheory.IsDescending n d ∧ d ≠ List.replicate n 1 := by
  rw [domain, Finset.mem_sdiff, Finset.mem_singleton, mem_descendingFinset]

private theorem eq_ones {n : Nat} {d : List Nat} (hs : d.sum = n) (h : ∀ x ∈ d, x = 1) :
    d = List.replicate n 1 := by
  have e := List.eq_replicate_of_mem h
  have len : d.length = n := by
    rw [e] at hs
    simpa using hs
  rw [← len]
  exact e

/-- Every index of the sum has exactly one q. -/
theorem existsUnique_rightmost {n : Nat} {d : List Nat} (hd : d ∈ domain n) :
    ∃! q, IsRightmost d q := by
  obtain ⟨⟨⟨_, hs, hp⟩, ho⟩, ne⟩ := mem_domain.mp hd
  have big : ∃ x ∈ d, x ≠ 1 := by
    by_contra none
    push Not at none
    exact ne (eq_ones hs none)
  obtain ⟨front, v, r, rfl, hv⟩ := exists_form d big
  have pv := hp v (by simp)
  have order := (List.pairwise_append.mp ho).2.2
  have hf : ∀ x ∈ front, 1 < x := fun x hx => by
    have := order x hx v (by simp)
    omega
  have form := isRightmost_form r hf (show 2 ≤ v by omega)
  exact ⟨_, form, fun _ h => h.unique form⟩

/-- The scan computes q. -/
theorem rightmost_spec {n : Nat} {d : List Nat} (hd : d ∈ domain n) :
    IsRightmost d (rightmost d) := by
  obtain ⟨q, h, _⟩ := existsUnique_rightmost hd
  obtain ⟨front, v, r, rfl, rfl, hv, _⟩ := h.split
  rw [rightmost_form front r hv]
  exact h

/-- The excluded word has no q, so its summand would be undefined. The thesis gives another reason:
RuleDesc terminates on reaching 1…1 and makes no transition from it, which is
`RuleDesc.mainLoop_halt`. -/
theorem no_rightmost_ones (n q : Nat) : ¬ IsRightmost (List.replicate n 1) q := by
  intro h
  have pos := h.pos
  have le := h.le
  have := h.big (q - 1) (by omega) (by omega)
  simp at this

/-! ## The summand -/

/-- For positive m and n' the printed difference is ⌊(n' - 1)/m⌋. -/
theorem floor_sub_indicator {m t : Nat} (ht : 0 < t) :
    (t : Int) / m - (if (t : Int) % m = 0 then 1 else 0) = ((t - 1) / m : Nat) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have step : (s + 1) / m = s / m + if m ∣ s + 1 then 1 else 0 := Nat.succ_div
  have dvd : ((s + 1 : Nat) : Int) % m = 0 ↔ m ∣ s + 1 := by
    rw [← Int.natCast_emod, Nat.dvd_iff_mod_eq_zero]
    omega
  rw [← Int.natCast_ediv, step, Nat.add_sub_cancel]
  by_cases h : m ∣ s + 1
  · rw [ite_eq_left h, ite_eq_left (dvd.mpr h)]
    omega
  · rw [ite_eq_right h, ite_eq_right (dvd.not.mpr h)]
    omega

/-- The values of m and n' depend only on d_q and the number of trailing 1s. -/
theorem values_form (front : List Nat) {v : Nat} (r : Nat) (hv : 2 ≤ v) :
    mOf (front ++ v :: List.replicate r 1) (front.length + 1) = (v - 1 : Nat) ∧
      nOf (front ++ v :: List.replicate r 1) (front.length + 1) = (v + r : Nat) := by
  constructor
  · simp [mOf]
    omega
  · simp [nOf]

theorem summand_form (front : List Nat) {v : Nat} (r : Nat) (hv : 2 ≤ v) :
    summand (front ++ v :: List.replicate r 1) (front.length + 1) =
      ((v + r - 1) / (v - 1) : Nat) := by
  rw [summand, (values_form front r hv).1, (values_form front r hv).2]
  exact floor_sub_indicator (by omega)

/-- In every term the divisor is positive and m < n', so the summand is at least 1. -/
theorem bounds {d : List Nat} {q : Nat} (h : IsRightmost d q) :
    1 ≤ mOf d q ∧ mOf d q < nOf d q ∧ 1 ≤ summand d q := by
  obtain ⟨front, v, r, rfl, rfl, hv, _⟩ := h.split
  have one : 1 ≤ (v + r - 1) / (v - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  rw [summand_form front r hv, (values_form front r hv).1, (values_form front r hv).2]
  omega

/-- The integer quotient is the floor of n'/m: it is the largest integer z with zm ≤ n'. -/
theorem le_quotient_iff {d : List Nat} {q : Nat} (h : IsRightmost d q) (z : Int) :
    z ≤ nOf d q / mOf d q ↔ z * mOf d q ≤ nOf d q :=
  Int.le_ediv_iff_mul_le (by have := (bounds h).1; omega)

/-- The summand simplifies for each d separately, since n' - 1 = m + (k - q). It is one more than
the floor of (k - q)/(d_q - 1), where k - q is the number of 1s in d. -/
theorem summand_simplified {d : List Nat} {q : Nat} (h : IsRightmost d q) :
    summand d q = ((d.length : Int) - q) / mOf d q + 1 := by
  obtain ⟨front, v, r, rfl, rfl, hv, _⟩ := h.split
  have len : ((front ++ v :: List.replicate r 1).length : Int) - (front.length + 1 : Nat) = r := by
    simp
  rw [summand_form front r hv, (values_form front r hv).1, len,
    show v + r - 1 = r + (v - 1) by omega, Nat.add_div_right _ (by omega)]
  push_cast
  rfl

/-! ## The successor -/

theorem lexsuccD_form (front : List Nat) {v : Nat} (r : Nat) (hv : 2 ≤ v) :
    lexsuccD (front ++ v :: List.replicate r 1) (front.length + 1) =
      front ++ List.replicate ((v + r - 1) / (v - 1)) (v - 1) ++
        [v + r - (v + r - 1) / (v - 1) * (v - 1)] := by
  rw [lexsuccD, summand_form front r hv, (values_form front r hv).1, (values_form front r hv).2,
    ← Int.natCast_mul, Int.toNat_sub, Int.toNat_natCast, Int.toNat_natCast, Nat.add_sub_cancel,
    List.take_left]

/-- The successor keeps q - 1 parts and gets μ + 1 new ones. -/
theorem length_lexsuccD {d : List Nat} {q : Nat} (h : IsRightmost d q) :
    ((lexsuccD d q).length : Int) = q + summand d q := by
  obtain ⟨front, v, r, rfl, rfl, hv, _⟩ := h.split
  rw [lexsuccD_form front r hv, summand_form front r hv]
  simp
  omega

theorem count_ones {d : List Nat} {q : Nat} (h : IsRightmost d q) : q + d.count 1 = d.length := by
  obtain ⟨front, v, r, rfl, rfl, hv, hf⟩ := h.split
  have none : front.count 1 = 0 := List.count_eq_zero.mpr fun one => by
    have := hf 1 one
    omega
  simp [none, show v ≠ 1 by omega]
  omega

/-- The interpretation of one summand: the length of the successor minus the length of d, plus the
number of 1s in d. The step removes d_q and every 1, and appends μ + 1 parts. -/
theorem summand_eq_growth {d : List Nat} {q : Nat} (h : IsRightmost d q) :
    summand d q = ((lexsuccD d q).length : Int) - d.length + d.count 1 := by
  have := length_lexsuccD h
  have := count_ones h
  omega

/-! ## The count -/

/-- The summand by recursion on the word, with value 0 for a word of 1s. -/
def copies : List Nat → Nat
  | [] => 0
  | v :: t =>
    if ∀ x ∈ t, x = 1 then if v = 1 then 0 else (v + t.length - 1) / (v - 1) else copies t

theorem copies_ones (n : Nat) : copies (List.replicate n 1) = 0 := by
  cases n <;> simp [copies, List.replicate_succ]

theorem copies_form (front : List Nat) {v : Nat} (r : Nat) (hv : 2 ≤ v) :
    copies (front ++ v :: List.replicate r 1) = (v + r - 1) / (v - 1) := by
  induction front with
  | nil => simp [copies, show v ≠ 1 by omega]
  | cons a front ih =>
    rw [List.cons_append, copies, ite_eq_right, ih]
    intro h
    have := h v (by simp)
    omega

/-- The word 1…1 is the last one listed, and it is listed once. -/
theorem descs_last (n : Nat) : ∀ m, 0 < m →
    ∃ L, descs n m = L ++ [List.replicate n 1] ∧ ∀ l ∈ L, l ≠ List.replicate n 1 := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    intro _
    by_cases h1 : m = 0
    · subst h1
      exact ⟨[], by simp [descs_one], by simp⟩
    obtain ⟨L, e, ne⟩ := ih (by omega)
    by_cases h : m + 1 ≤ n
    · refine ⟨(descs (n - (m + 1)) (m + 1)).map ((m + 1) :: ·) ++ L, ?_, ?_⟩
      · rw [descs_step (by omega) h, Nat.add_sub_cancel, e, List.append_assoc]
      · intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
          intro bad
          have := List.eq_of_mem_replicate (bad ▸ List.mem_cons_self : m + 1 ∈ List.replicate n 1)
          omega
        · exact ne l hl
    · rw [descs_above (by omega), ← descs_above (n := n) (m := m) (by omega)]
      exact ⟨L, e, ne⟩

/-- A part v ≥ 2 placed in front changes only the term of 1…1. -/
theorem sum_prefix (k : Nat) {b v : Nat} (hb : 0 < b) (hv : 2 ≤ v) :
    ((descs k b).map fun t => copies (v :: t)).sum =
      ((descs k b).map copies).sum + (v + k - 1) / (v - 1) := by
  obtain ⟨L, e, ne⟩ := descs_last k b hb
  have same : L.map (fun t => copies (v :: t)) = L.map copies := by
    refine List.map_congr_left fun t ht => ?_
    have mem : t ∈ descs k b := by rw [e]; simp [ht]
    have s := ((mem_descs k b t).mp mem).1.1
    rw [copies, ite_eq_right fun h => ne t ht (eq_ones s h)]
  have last : copies (v :: List.replicate k 1) = (v + k - 1) / (v - 1) := copies_form [] k hv
  rw [e, List.map_append, List.map_append, same]
  simp [last, copies_ones]

/-- For every bound m on the parts, the summands and ⌈n/m⌉ add up to the number of 1s. Here
⌈n/m⌉ = (n - 1)/m + 1 is the length of the first composition listed. -/
theorem block_sum (n m : Nat) (hn : 0 < n) (hm : 0 < m) :
    ((descs n m).map copies).sum + ((n - 1) / m + 1) = ones (descs n m) := by
  by_cases h1 : m = 1
  · subst h1
    simp [descs_one, copies_ones, ones]
    omega
  rcases Nat.lt_trichotomy m n with h | h | h
  · have first := block_sum (n - m) m (by omega) hm
    have second := block_sum n (m - 1) hn (by omega)
    have quot : (n - 1) / m = (n - m - 1) / m + 1 := by
      rw [← Nat.add_div_right _ hm]
      congr 1
      omega
    rw [descs_step hm (by omega), List.map_append, List.sum_append, List.map_map, ones_append,
      ones_map_cons h1]
    have pre := sum_prefix (n - m) (b := m) (v := m) hm (by omega)
    rw [show m + (n - m) - 1 = n - 1 by omega] at pre
    simp only [Function.comp_def]
    omega
  · have rest := block_sum n (m - 1) hn (by omega)
    subst h
    have one : copies [m] = 1 := by
      have := copies_form [] (v := m) 0 (by omega)
      simpa [Nat.div_self (show 0 < m - 1 by omega)] using this
    have zero : (m - 1) / m = 0 := Nat.div_eq_of_lt (by omega)
    have self : (m - 1) / (m - 1) = 1 := Nat.div_self (by omega)
    have o : ones ([m] :: descs m (m - 1)) = ones (descs m (m - 1)) := by simp [ones, h1]
    rw [descs_self hn, o, List.map_cons, List.sum_cons]
    omega
  · have whole := block_sum n n hn hn
    have a : (n - 1) / m = 0 := Nat.div_eq_of_lt (by omega)
    have b : (n - 1) / n = 0 := Nat.div_eq_of_lt (by omega)
    rw [descs_above (by omega)]
    omega
termination_by (n, m)
decreasing_by all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

/-- The two enumerations of the descending compositions of positive n agree. -/
theorem descendingFinset_eq {n : Nat} (hn : 0 < n) : descendingFinset n = (descs n n).toFinset := by
  ext d
  rw [mem_descendingFinset, List.mem_toFinset, ← isDescending_iff_mem]
  constructor
  · exact fun ⟨⟨_, s, p⟩, o⟩ => ⟨s, o, p⟩
  · rintro ⟨s, o, p⟩
    refine ⟨⟨?_, s, p⟩, o⟩
    rintro rfl
    simp at s
    omega

theorem sum_copies {n : Nat} (hn : 0 < n) : ∑ d ∈ domain n, copies d = partitionSum (n - 1) := by
  have total := block_sum n n hn hn
  have zero : (n - 1) / n = 0 := Nat.div_eq_of_lt (by omega)
  rw [ones_in_partitions hn, zero] at total
  rw [domain, Finset.sdiff_singleton_eq_erase, Finset.sum_erase _ (copies_ones n),
    descendingFinset_eq hn, List.sum_toFinset _ (descs_nodup n n)]
  change ((descs n n).map copies).sum = _
  omega

theorem summand_eq_copies {d : List Nat} {q : Nat} (h : IsRightmost d q) :
    summand d q = copies d := by
  obtain ⟨front, v, r, rfl, rfl, hv, _⟩ := h.split
  rw [summand_form front r hv, copies_form front r hv]

/-! ## The identity -/

/-- `eqn-sum-pn-m-n'`, for every positive n and for every function q which picks the index of
the rightmost part different from 1. -/
theorem sum_pn_m_n {n : Nat} (hn : 0 < n) (q : List Nat → Nat)
    (hq : ∀ d ∈ domain n, IsRightmost d (q d)) :
    ((∑ x ∈ Finset.Icc 1 (n - 1), partitionCount x : Nat) : Int) =
      ∑ d ∈ domain n, (nOf d (q d) / mOf d (q d) -
        if nOf d (q d) % mOf d (q d) = 0 then 1 else 0) := by
  change (partitionSum (n - 1) : Int) = ∑ d ∈ domain n, summand d (q d)
  rw [← sum_copies hn, Nat.cast_sum]
  exact Finset.sum_congr rfl fun d hd => (summand_eq_copies (hq d hd)).symm

/-- The identity for the computed index. It has no hypothesis on q. -/
theorem sum_pn_m_n_rightmost {n : Nat} (hn : 0 < n) :
    ((∑ x ∈ Finset.Icc 1 (n - 1), partitionCount x : Nat) : Int) =
      ∑ d ∈ domain n, summand d (rightmost d) :=
  sum_pn_m_n hn rightmost fun _ hd => rightmost_spec hd

/-- The identity is the count of 1s in another form: the summands add up to the number of 1s
in all descending compositions of n, minus 1. -/
theorem sum_eq_ones {n : Nat} (hn : 0 < n) :
    ∑ d ∈ domain n, summand d (rightmost d) + 1 = (ones (descs n n) : Int) := by
  rw [← sum_pn_m_n_rightmost hn, ones_in_partitions hn, partitionSum]
  omega

/-! ## The inner loop of RuleDesc -/

/-- The loop on lines 13–17 inserts (t - 1)/m copies of m and leaves the rest in n'. -/
theorem fill_run {m : Nat} (hm : 0 < m) (t : Nat) (front spare : List Nat) (log : List Op)
    (ht : 0 < t) (room : t ≤ spare.length) :
    ∃ ops, RuleDesc.fill m t (front.length + 1) ⟨(front ++ spare).toArray, log⟩ =
        some ((t - (t - 1) / m * m, front.length + (t - 1) / m + 1),
          ⟨(front ++ (List.replicate ((t - 1) / m) m ++ spare.drop ((t - 1) / m))).toArray,
            ops.reverse ++ log⟩) ∧
      freq ops 14 = (t - 1) / m ∧ freq ops 16 = (t - 1) / m ∧ freq ops 8 = 0 ∧
      outputs ops = [] := by
  by_cases h : m < t
  · obtain ⟨c, spare, rfl⟩ : ∃ c rest, spare = c :: rest :=
      List.exists_cons_of_length_pos (by omega)
    simp only [List.length_cons] at room
    obtain ⟨ops, run, f14, f16, f8, out⟩ := fill_run hm (t - m) (front ++ [m]) spare
      (.assign 16 :: .assign 15 :: .write 14 (front.length + 1) m :: .test 13 true :: log)
      (by omega) (by omega)
    have quot : (t - 1) / m = (t - m - 1) / m + 1 := by
      rw [← Nat.add_div_right _ hm]
      congr 1
      omega
    rw [quot]
    generalize (t - m - 1) / m = u at *
    refine ⟨.test 13 true :: .write 14 (front.length + 1) m :: .assign 15 :: .assign 16 :: ops,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [RuleDesc.fill]
      have rest : t - (u + 1) * m = t - m - u * m := by
        rw [Nat.add_mul]
        omega
      simp [h, write_at, minus_run (show m ≤ t by omega)] at run ⊢
      rw [run]
      simp [rest, List.replicate_succ]
      omega
    all_goals simp_all [Op.line, outputs]
  · have zero : (t - 1) / m = 0 := Nat.div_eq_of_lt (by omega)
    refine ⟨[.test 13 false], ?_, ?_⟩
    · rw [RuleDesc.fill]
      simp [h, zero]
    · simp [zero, Op.line, outputs]
termination_by t

private theorem block_form {n : Nat} (front : List Nat) (v r : Nat) (tail : List Nat)
    (log : List Op) (hv : 2 ≤ v) (hf : ∀ x ∈ front, 1 < x) (hs : front.sum + (v + r) = n)
    (room : n ≤ front.length + 1 + r + tail.length) :
    ∃ tail' log', tail'.length = 1 + r + tail.length - (v + r) ∧
      RuleDesc.mainLoop n (front.length + 1 + r)
          ⟨(front ++ v :: (List.replicate r 1 ++ tail)).toArray, log⟩ =
        RuleDesc.mainLoop n (front.length + (v + r))
          ⟨(front ++ (List.replicate (v + r) 1 ++ tail')).toArray, log'⟩ := by
  have len : front.length ≤ front.sum :=
    List.length_le_sum_of_one_le front fun x hx => (hf x hx).le
  obtain ⟨tail', ops, eq, size, _⟩ := RuleDesc.block_run n (v + r) (v - 1) front
    (v :: (List.replicate r 1 ++ tail)) ((RuleDesc.enterOps (front.length + 1) v r).reverse ++ log)
    (by omega) (by omega) (by simp; omega) (by omega)
  exact ⟨tail', _, by simp at size; omega,
    (RuleDesc.mainLoop_enter n front tail v r hv (by omega) log).trans eq⟩

private theorem halts_form {n : Nat} (front : List Nat) : ∀ (v r : Nat) (tail : List Nat)
    (log : List Op), 2 ≤ v → (∀ x ∈ front, 1 < x) → front.sum + (v + r) = n →
    n ≤ front.length + 1 + r + tail.length →
    ∃ final, RuleDesc.mainLoop n (front.length + 1 + r)
      ⟨(front ++ v :: (List.replicate r 1 ++ tail)).toArray, log⟩ = some ((), final) := by
  induction front using List.reverseRecOn with
  | nil =>
    intro v r tail log hv hf hs room
    obtain ⟨tail', log', _, eq⟩ := block_form [] v r tail log hv hf hs room
    have last : ([] : List Nat).length + (v + r) = n := by simpa using hs
    rw [eq, last]
    exact ⟨_, RuleDesc.mainLoop_halt n _⟩
  | append_singleton front w ih =>
    intro v r tail log hv hf hs room
    obtain ⟨tail', log', size, eq⟩ := block_form (front ++ [w]) v r tail log hv hf hs room
    have len : (front ++ [w]).length ≤ (front ++ [w]).sum :=
      List.length_le_sum_of_one_le _ fun x hx => (hf x hx).le
    simp only [List.length_append, List.length_singleton, List.sum_append,
      List.sum_singleton] at hs room len
    obtain ⟨final, done⟩ := ih w (v + r) tail' log' (hf w (by simp))
      (fun x hx => hf x (by simp [hx])) (by omega) (by omega)
    refine ⟨final, ?_⟩
    rw [eq, ← done]
    simp

/-- From every composition in the index set the main loop halts, so the equation in
`transition` relates two successful runs. -/
theorem mainLoop_halts {n q : Nat} {d : List Nat} (hd : d ∈ domain n) (hq : IsRightmost d q)
    (tail : List Nat) (room : n ≤ (d ++ tail).length) (log : List Op) :
    ∃ final, RuleDesc.mainLoop n d.length ⟨(d ++ tail).toArray, log⟩ = some ((), final) := by
  obtain ⟨⟨⟨_, hs, _⟩, _⟩, _⟩ := mem_domain.mp hd
  obtain ⟨front, v, r, rfl, rfl, hv, hf⟩ := hq.split
  simp at hs room
  obtain ⟨final, done⟩ := halts_form front v r tail log hv hf hs (by omega)
  refine ⟨final, ?_⟩
  rw [← done]
  simp
  congr 1
  omega

/-- One transition of RuleDesc. From a composition d in the index set, the main loop visits
d_1 … d_{q-1}, then μ copies of m, then n' - μm. Lines 14 and 16 are executed μ times, where
μ is the summand of d, and line 8 is executed k - q times. -/
theorem transition {n q : Nat} {d : List Nat} (hd : d ∈ domain n) (hq : IsRightmost d q)
    (tail : List Nat) (room : n ≤ (d ++ tail).length) (log : List Op) :
    ∃ (μ m rest : Nat) (tail' : List Nat) (ops : List Op),
      (m : Int) = mOf d q ∧ (μ : Int) = summand d q ∧ (rest : Int) = nOf d q - μ * m ∧
      RuleDesc.mainLoop n d.length ⟨(d ++ tail).toArray, log⟩ =
        RuleDesc.mainLoop n (d.take (q - 1) ++ List.replicate μ m ++ [rest]).length
          ⟨(d.take (q - 1) ++ List.replicate μ m ++ [rest] ++ tail').toArray,
            ops.reverse ++ log⟩ ∧
      outputs ops = [d.take (q - 1) ++ List.replicate μ m ++ [rest]] ∧
      freq ops 14 = μ ∧ freq ops 16 = μ ∧ freq ops 8 + q = d.length := by
  obtain ⟨⟨⟨_, hs, hp⟩, _⟩, _⟩ := mem_domain.mp hd
  obtain ⟨front, v, r, rfl, rfl, hv, hf⟩ := hq.split
  have len : front.length ≤ front.sum :=
    List.length_le_sum_of_one_le front fun x hx => (hf x hx).le
  simp at hs room
  obtain ⟨fops, run, f14, f16, f8, fout⟩ := fill_run (m := v - 1) (by omega) (v + r) front
    (v :: (List.replicate r 1 ++ tail))
    ((RuleDesc.enterOps (front.length + 1) v r).reverse ++ log) (by omega) (by simp; omega)
  have enter := RuleDesc.mainLoop_enter n front tail v r hv (by omega) log
  have small : (v + r - 1) / (v - 1) ≤ v + r - 1 := Nat.div_le_self _ _
  have mul : (v + r - 1) / (v - 1) * (v - 1) ≤ v + r - 1 := Nat.div_mul_le_self _ _
  have value := summand_form front r hv
  have values := values_form front r hv
  generalize (v + r - 1) / (v - 1) = μ at *
  obtain ⟨c, tail', e⟩ : ∃ c rest, (v :: (List.replicate r 1 ++ tail)).drop μ = c :: rest :=
    List.exists_cons_of_length_pos (by simp; omega)
  rw [e] at run
  have write := write_at 18 (v + r - μ * (v - 1)) c (front ++ List.replicate μ (v - 1)) tail'
  have out := output_at 19 (front ++ List.replicate μ (v - 1) ++ [v + r - μ * (v - 1)]) tail'
  have sout := RuleDesc.outputs_scanOps (front.length + 1) v r
  refine ⟨μ, v - 1, v + r - μ * (v - 1), tail', RuleDesc.enterOps (front.length + 1) v r ++ fops ++
    [.write 18 (front.length + μ + 1) (v + r - μ * (v - 1)),
      .output 19 (front ++ List.replicate μ (v - 1) ++ [v + r - μ * (v - 1)])],
    values.1.symm, value.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [values.2]
    push_cast [Nat.cast_sub (show μ * (v - 1) ≤ v + r by omega)]
    rfl
  · simp at enter run write out ⊢
    rw [show front.length + (r + 1) = front.length + 1 + r by omega, enter, RuleDesc.resume]
    simp [run, write]
    rw [Nat.add_assoc, out]
    rfl
  · simp only [outputs] at sout fout
    simp [RuleDesc.enterOps, outputs, sout, fout]
  · simp [RuleDesc.enterOps, RuleDesc.freq_scanOps, Op.line, f14]
  · simp [RuleDesc.enterOps, RuleDesc.freq_scanOps, Op.line, f16]
  · simp [RuleDesc.enterOps, RuleDesc.freq_scanOps, Op.line, f8]
    omega

/-- The same transition in terms of `lexsuccD`: the main loop visits the successor of d, and
continues from an array which holds it. -/
theorem transition_lexsuccD {n q : Nat} {d : List Nat} (hd : d ∈ domain n) (hq : IsRightmost d q)
    (tail : List Nat) (room : n ≤ (d ++ tail).length) (log : List Op) :
    ∃ (tail' : List Nat) (ops : List Op),
      RuleDesc.mainLoop n d.length ⟨(d ++ tail).toArray, log⟩ =
        RuleDesc.mainLoop n (lexsuccD d q).length
          ⟨(lexsuccD d q ++ tail').toArray, ops.reverse ++ log⟩ ∧
      outputs ops = [lexsuccD d q] ∧ (freq ops 14 : Int) = summand d q := by
  obtain ⟨μ, m, rest, tail', ops, hm, hμ, hr, run, out, f14, _⟩ := transition hd hq tail room log
  have e : lexsuccD d q = d.take (q - 1) ++ List.replicate μ m ++ [rest] := by
    rw [lexsuccD, ← hm, ← hμ, ← hr]
    simp only [Int.toNat_natCast]
  rw [e]
  exact ⟨tail', ops, run, out, by rw [f14, hμ]⟩

/-- Over a whole run of RuleDesc, the assignments `d_k ← m` and `k ← k + 1` of the inner loop
are executed as often as the right-hand side of the identity says. The two totals are computed
separately: the proof combines `RuleDesc.run_frequencies` with the identity, and does not add up
`transition` over the run. -/
theorem run_inner_loop {n : Nat} (hn : 0 < n) (cells : Array Nat) (hsize : n ≤ cells.size) :
    ∃ final, RuleDesc.run n cells = some final ∧
      (freq final.log 14 : Int) = ∑ d ∈ domain n, summand d (rightmost d) ∧
      (freq final.log 16 : Int) = ∑ d ∈ domain n, summand d (rightmost d) := by
  obtain ⟨final, s, eq, o, f⟩ := RuleDesc.run_frequencies hn cells hsize
  have a := f.fillWrite
  have b := f.increment
  refine ⟨final, eq, ?_, ?_⟩
  all_goals
    rw [← sum_pn_m_n_rightmost hn]
    change _ = ((partitionSum (n - 1) : Nat) : Int)
    omega

/-! ## Finite checks -/

/-- At n = 1 the only composition is excluded, and both sides are 0. -/
theorem domain_one : domain 1 = ∅ := by
  rw [domain, descendingFinset_eq (by decide), descs_one]
  simp

/-- Lines 1432–1439: q = 2, m = 1, n' = 2 and μ = 1, and the successor of 32 is 311. -/
theorem example_32 : rightmost [3, 2] = 2 ∧ mOf [3, 2] 2 = 1 ∧ nOf [3, 2] 2 = 2 ∧
    summand [3, 2] 2 = 1 ∧ lexsuccD [3, 2] 2 = [3, 1, 1] := by decide

/-- Lines 1439–1443: q = 3, m = 2, n' = 7 and μ = 3, and the successor of 5531111 is 552221. -/
theorem example_5531111 : rightmost [5, 5, 3, 1, 1, 1, 1] = 3 ∧
    mOf [5, 5, 3, 1, 1, 1, 1] 3 = 2 ∧ nOf [5, 5, 3, 1, 1, 1, 1] 3 = 7 ∧
    summand [5, 5, 3, 1, 1, 1, 1] 3 = 3 ∧
    lexsuccD [5, 5, 3, 1, 1, 1, 1] 3 = [5, 5, 2, 2, 2, 1] := by decide

end Thesis.RuleDescSum
