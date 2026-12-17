module

public import Thesis.Examples.Additive
public import Thesis.IRC.Alladi
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

@[expose] public section

/-!
# Identity table of Chapter 3: universal results

Source: `thesis/irc/irc.tex`, lines 1104–1241. `Thesis.IRC.IdentityTable` evaluates both
sides of all thirteen rows for bounded n. Partition correspondences use positive n.
At n = 0 the list-based counters give zero and the partition type contains the empty partition.

| Row | Result here |
|---|---|
| distinct | proved: `distinct_row`, from Mathlib's Glaisher theorem |
| Rogers–Ramanujan 1, 2 | `rogersRamanujan_first_row_iff`, `rogersRamanujan_second_row_iff` reduce each row to the published identity |
| Alladi | `alladi_lhs` identifies the repaired formula with `Alladi.withoutTwo` |
| Göllnitz big theorem | `gollnitz_exclusion` proves the signed count; `gollnitz_row_iff` reduces the row to the published identity |

`RogersRamanujanFirst`, `RogersRamanujanSecond` and `GollnitzBigIdentity` are propositions.
This module does not prove them.
-/

namespace Thesis.Examples

open Thesis.IRC Thesis.PartitionTheory Thesis.IdentityTable Finset

/-! ## Both sides of the table as sets of partitions -/

/-- The congruence side of a row counts partitions with permitted parts, distinct where the
table carries the lozenge. -/
theorem rhs_eq_card (r : Row) {n : Nat} (hn : 0 < n) :
    rhs r n = #{p : Nat.Partition n | (∀ a ∈ p.parts, permitted r a = true) ∧
      (requiresDistinct r = true → p.parts.Nodup)} := by
  let P : Multiset Nat → Prop := fun s =>
    (∀ a ∈ s, permitted r a = true) ∧ (requiresDistinct r = true → s.Nodup)
  have hf : (ircs id n 1).filter (fun l =>
      l.all (permitted r) && (!requiresDistinct r || decide l.Nodup)) =
      (ircs id n 1).filter fun l : List Nat => decide (P (l : Multiset Nat)) := by
    refine List.filter_congr fun l _ => ?_
    rw [Bool.eq_iff_iff]
    by_cases h : requiresDistinct r = true <;> simp [P, h]
  have nd := ircs_nodup id (fun _ h => h) n 1 (by decide)
  rw [rhs, hf, ← List.toFinset_card_of_nodup (nd.filter _), List.toFinset_filter,
    Finset.card_filter, Finset.card_filter]
  simp only [decide_eq_true_eq]
  exact sum_ascending_parts hn fun s => if P s then 1 else 0

theorem counter_zero (σ : Nat → Nat) (m : Nat) : counter σ 0 m = 0 := by
  rw [counter, dite_eq_right (by omega), ite_eq_right (by omega)]

theorem rhs_zero (r : Row) : rhs r 0 = 0 := by simp [rhs, ircs]

/-- Partitions whose parts differ by at least d, with all parts at least m. -/
theorem gap_count {d : Nat} (hd : 0 < d) {n m : Nat} (hn : 0 < n) (hm : 0 < m) :
    counter (fun x => x + d) n m =
      #{p : Nat.Partition n | GapAtLeast d p.parts ∧ ∀ a ∈ p.parts, m ≤ a} := by
  rw [counter_eq_C _ (fun _ _ => by omega) n m hm]
  exact C_eq_card_partitions _ (fun _ _ => by omega) hn hm
    (fun s => GapAtLeast d s ∧ ∀ a ∈ s, m ≤ a) fun s hs => by rw [separated_gap hd hs]

theorem conditional_count {d : Nat} (hd : 0 < d) (P : Nat → Prop) [DecidablePred P] {n m : Nat}
    (hn : 0 < n) (hm : 0 < m) :
    counter (fun x => x + d + (if P x then 1 else 0)) n m =
      #{p : Nat.Partition n | ConditionalGap d P p.parts ∧ ∀ a ∈ p.parts, m ≤ a} := by
  rw [counter_eq_C _ (fun _ _ => by omega) n m hm]
  exact C_eq_card_partitions _ (fun _ _ => by omega) hn hm
    (fun s => ConditionalGap d P s ∧ ∀ a ∈ s, m ≤ a) fun s hs => by
      rw [separated_conditional hd P hs]

theorem one_le_parts {n : Nat} (p : Nat.Partition n) : ∀ a ∈ p.parts, 1 ≤ a :=
  fun _ h => p.parts_pos h

/-! ## Row 1: distinct parts and odd parts -/

/-- The compositions with σ(x) = x + 1 are counted by Mathlib's `distincts`. -/
theorem distinct_count {n : Nat} (hn : 0 < n) :
    C distinct n 1 = #(Nat.Partition.distincts n) := by
  rw [← counter_eq_C distinct (fun _ _ => Nat.succ_pos _) n 1 (by decide)]
  refine (gap_count (by decide) hn (by decide)).trans (congrArg _ ?_)
  ext p
  simp only [Nat.Partition.distincts, mem_filter, mem_univ, true_and, gapAtLeast_one]
  exact and_iff_left (one_le_parts p)

/-- Euler's theorem in the thesis's form, for every positive n. -/
theorem distinct_eq_odd {n : Nat} (hn : 0 < n) :
    C distinct n 1 = #{p : Nat.Partition n | ∀ a ∈ p.parts, a % 2 = 1} := by
  rw [distinct_count hn, ← Nat.Partition.card_odds_eq_card_distincts]
  refine congrArg _ ?_
  ext p
  simp only [Nat.Partition.odds, Nat.Partition.restricted, mem_filter, mem_univ, true_and,
    Nat.not_even_iff]

/-- The first row of the table holds for every n. -/
theorem distinct_row (n : Nat) : lhs .distinct n = (rhs .distinct n : Int) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [rhs_zero]
    exact congrArg Nat.cast (counter_zero _ 1)
  · rw [rhs_eq_card _ hn]
    change ((counter distinct n 1 : Nat) : Int) = _
    rw [counter_eq_C distinct (fun _ _ => Nat.succ_pos _) n 1 (by decide), distinct_eq_odd hn]
    simp [permitted, requiresDistinct]

/-! ## Rows 2 and 3: Rogers–Ramanujan -/

/-- A gap of at least 2 means no repeated part and no two consecutive integers. The right
side is the definition of `Nat.Partition.IsGapTwo` in PaperLib. -/
theorem gapAtLeast_two_iff (s : Multiset Nat) :
    GapAtLeast 2 s ↔ (∀ a, s.count a ≤ 1) ∧ ∀ a ∈ s, a + 1 ∉ s := by
  rw [GapAtLeast, Multiset.nodup_iff_count_le_one]
  refine and_congr_right fun _ => ⟨fun h a ha hb => ?_, fun h a ha b hb hab => ?_⟩
  · have := h a ha _ hb (by omega)
    omega
  · have hne : b ≠ a + 1 := fun he => h a ha (he ▸ hb)
    omega

/-- The first Rogers–Ramanujan identity, as a statement about partitions. -/
def RogersRamanujanFirst : Prop := ∀ n : Nat,
  #{p : Nat.Partition n | GapAtLeast 2 p.parts} =
    #{p : Nat.Partition n | ∀ a ∈ p.parts, a % 5 = 1 ∨ a % 5 = 4}

/-- The second Rogers–Ramanujan identity, as a statement about partitions. -/
def RogersRamanujanSecond : Prop := ∀ n : Nat,
  #{p : Nat.Partition n | GapAtLeast 2 p.parts ∧ ∀ a ∈ p.parts, 2 ≤ a} =
    #{p : Nat.Partition n | ∀ a ∈ p.parts, a % 5 = 2 ∨ a % 5 = 3}

theorem rogersRamanujan_first_lhs {n : Nat} (hn : 0 < n) : lhs .rogersRamanujan1 n =
    (#{p : Nat.Partition n | GapAtLeast 2 p.parts} : Int) := by
  refine congrArg Nat.cast ((gap_count (by decide) hn (by decide)).trans (congrArg _ ?_))
  ext p
  simp only [mem_filter, mem_univ, true_and]
  exact and_iff_left (one_le_parts p)

theorem rogersRamanujan_second_lhs {n : Nat} (hn : 0 < n) : lhs .rogersRamanujan2 n =
    (#{p : Nat.Partition n | GapAtLeast 2 p.parts ∧ ∀ a ∈ p.parts, 2 ≤ a} : Int) :=
  congrArg Nat.cast (gap_count (by decide) hn (by decide))

theorem rogersRamanujan_first_rhs {n : Nat} (hn : 0 < n) : rhs .rogersRamanujan1 n =
    #{p : Nat.Partition n | ∀ a ∈ p.parts, a % 5 = 1 ∨ a % 5 = 4} := by
  rw [rhs_eq_card _ hn]
  simp [permitted, requiresDistinct]

theorem rogersRamanujan_second_rhs {n : Nat} (hn : 0 < n) : rhs .rogersRamanujan2 n =
    #{p : Nat.Partition n | ∀ a ∈ p.parts, a % 5 = 2 ∨ a % 5 = 3} := by
  rw [rhs_eq_card _ hn]
  simp [permitted, requiresDistinct]

/-- The second row of the table is the first identity, nothing more and nothing less. -/
theorem rogersRamanujan_first_row_iff :
    (∀ n, lhs .rogersRamanujan1 n = (rhs .rogersRamanujan1 n : Int)) ↔ RogersRamanujanFirst := by
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [GapAtLeast]
    · have := h n
      rw [rogersRamanujan_first_lhs hn, rogersRamanujan_first_rhs hn] at this
      exact_mod_cast this
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [rhs_zero]
      exact congrArg Nat.cast (counter_zero _ 1)
    · rw [rogersRamanujan_first_lhs hn, rogersRamanujan_first_rhs hn, h n]

/-- The third row of the table is the second identity. -/
theorem rogersRamanujan_second_row_iff :
    (∀ n, lhs .rogersRamanujan2 n = (rhs .rogersRamanujan2 n : Int)) ↔
      RogersRamanujanSecond := by
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [GapAtLeast]
    · have := h n
      rw [rogersRamanujan_second_lhs hn, rogersRamanujan_second_rhs hn] at this
      exact_mod_cast this
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [rhs_zero]
      exact congrArg Nat.cast (counter_zero _ 2)
    · rw [rogersRamanujan_second_lhs hn, rogersRamanujan_second_rhs hn, h n]

/-! ## Alladi's row -/

/-- The composition rows of `Thesis.Alladi` have the table's cardinality C(n, m). -/
theorem alladi_rows_card {n m : Nat} (hn : 0 < n) (hm : 0 < m) :
    #(Alladi.rows n m) = counter Alladi.gap n m := by
  have hpos : ∀ x, 0 < x → 0 < Alladi.gap x := fun _ _ => by unfold Alladi.gap; omega
  rw [counter_eq_C _ hpos n m hm]
  refine Finset.card_bij (fun c _ => c.blocks) ?_ ?_ ?_
  · intro c hc
    rw [List.mem_toFinset, mem_ircs_iff _ hpos n m hm]
    exact (Alladi.mem_rows_iff hn c).mp hc
  · exact fun a _ b _ h => Composition.ext h
  · intro l hl
    rw [List.mem_toFinset, mem_ircs_iff _ hpos n m hm] at hl
    exact ⟨⟨l, fun h => hl.1.2.2.1 _ h, hl.1.2.1⟩, (Alladi.mem_rows_iff hn _).mpr hl, rfl⟩

/-- The repaired table formula counts the compositions of `Alladi.repaired_count`. The
published identity with distinct odd parts is a separate statement. -/
theorem alladi_lhs {n : Nat} (hn : 0 < n) :
    lhs .alladi n = (#(Alladi.withoutTwo n) : Int) := by
  rw [Alladi.repaired_count, alladi_rows_card hn (by decide), alladi_rows_card hn (by decide),
    alladi_rows_card hn (by decide)]
  rfl

/-! ## The last row: Göllnitz's big theorem -/

/-- The partitions of Göllnitz's big theorem: the Göllnitz gap condition with no part equal
to 1 or 3. -/
def gollnitzClass (n : Nat) : Finset (Nat.Partition n) :=
  {p | ConditionalGap 6 (· % 6 ∈ [0, 1, 3]) p.parts ∧ 1 ∉ p.parts ∧ 3 ∉ p.parts}

/-- The partitions counted by C(n, m) for the Göllnitz restriction. -/
def gollnitzFrom (n m : Nat) : Finset (Nat.Partition n) :=
  {p | ConditionalGap 6 (· % 6 ∈ [0, 1, 3]) p.parts ∧ ∀ a ∈ p.parts, m ≤ a}

theorem gollnitzFrom_card {n m : Nat} (hn : 0 < n) (hm : 0 < m) :
    #(gollnitzFrom n m) = C gollnitz n m := by
  rw [← counter_eq_C gollnitz (fun _ _ => by unfold gollnitz; omega) n m hm]
  exact (conditional_count (by decide) _ hn hm).symm

/-- A partition of the class either contains 2 or has every part at least 4. -/
theorem gollnitzClass_eq (n : Nat) :
    gollnitzClass n = (gollnitzFrom n 2 \ gollnitzFrom n 3) ∪ gollnitzFrom n 4 := by
  ext p
  simp only [gollnitzClass, gollnitzFrom, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
  constructor
  · rintro ⟨hg, h1, h3⟩
    have ge2 : ∀ a ∈ p.parts, 2 ≤ a := fun a ha => by
      have := p.parts_pos ha
      have : a ≠ 1 := fun h => h1 (h ▸ ha)
      omega
    by_cases h2 : 2 ∈ p.parts
    · exact Or.inl ⟨⟨hg, ge2⟩, fun h => absurd (h.2 2 h2) (by decide)⟩
    · refine Or.inr ⟨hg, fun a ha => ?_⟩
      have := ge2 a ha
      have : a ≠ 2 := fun h => h2 (h ▸ ha)
      have : a ≠ 3 := fun h => h3 (h ▸ ha)
      omega
  · rintro (⟨⟨hg, ge2⟩, hn3⟩ | ⟨hg, ge4⟩)
    · refine ⟨hg, fun h => absurd (ge2 1 h) (by decide), fun h3 => hn3 ⟨hg, fun a ha => ?_⟩⟩
      have := ge2 a ha
      by_contra hlt
      have ha2 : a = 2 := by omega
      exact absurd (hg.1.2 2 (ha2 ▸ ha) 3 h3 (by decide)) (by decide)
    · exact ⟨hg, fun h => absurd (ge4 1 h) (by decide), fun h => absurd (ge4 3 h) (by decide)⟩

/-- The signed count for every positive n. Excluding the parts 1 and 3 gives
C(n,2) - C(n,3) + C(n,4). -/
theorem gollnitz_exclusion {n : Nat} (hn : 0 < n) :
    (#(gollnitzClass n) : Int) = (C gollnitz n 2 : Int) - C gollnitz n 3 + C gollnitz n 4 := by
  have nested : ∀ {a b : Nat}, a ≤ b → gollnitzFrom n b ⊆ gollnitzFrom n a := fun hab p hp => by
    simp only [gollnitzFrom, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, fun a ha => hab.trans (hp.2 a ha)⟩
  have hd : Disjoint (gollnitzFrom n 2 \ gollnitzFrom n 3) (gollnitzFrom n 4) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp hx).2 (nested (by decide : 3 ≤ 4) hy)
  have hsub := nested (by decide : 2 ≤ 3)
  have hle := Finset.card_le_card hsub
  rw [gollnitzClass_eq, Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hsub,
    ← gollnitzFrom_card hn (by decide : 0 < 2), ← gollnitzFrom_card hn (by decide : 0 < 3),
    ← gollnitzFrom_card hn (by decide : 0 < 4)]
  omega

/-- The repaired table formula is that signed count. -/
theorem gollnitz_lhs {n : Nat} (hn : 0 < n) : lhs .gollnitzBig n = (#(gollnitzClass n) : Int) := by
  have hpos : ∀ x, 0 < x → 0 < gollnitz x := fun _ _ => by unfold gollnitz; omega
  rw [gollnitz_exclusion hn, ← counter_eq_C gollnitz hpos n 2 (by decide),
    ← counter_eq_C gollnitz hpos n 3 (by decide), ← counter_eq_C gollnitz hpos n 4 (by decide)]
  rfl

/-- The printed signs give -1 at n = 2, where the class contains the single partition 2. -/
theorem gollnitz_printed_counterexample :
    printedGollnitzBig 2 = -1 ∧ #(gollnitzClass 2) = 1 := by
  refine ⟨printed_witnesses.2.2.1, ?_⟩
  have h := gollnitz_lhs (n := 2) (by decide)
  have : lhs .gollnitzBig 2 = 1 := by simp [lhs, counter]
  omega

/-- Göllnitz's big theorem as a statement about partitions. It is cited in the thesis and
is not proved in this development. -/
def GollnitzBigIdentity : Prop := ∀ n : Nat,
  #(gollnitzClass n) =
    #{p : Nat.Partition n | (∀ a ∈ p.parts, a % 6 = 2 ∨ a % 6 = 4 ∨ a % 6 = 5) ∧ p.parts.Nodup}

/-- The repaired last row of the table is equivalent to the published identity. -/
theorem gollnitz_row_iff :
    (∀ n, lhs .gollnitzBig n = (rhs .gollnitzBig n : Int)) ↔ GollnitzBigIdentity := by
  have hr : ∀ {n : Nat}, 0 < n → rhs .gollnitzBig n = #{p : Nat.Partition n |
      (∀ a ∈ p.parts, a % 6 = 2 ∨ a % 6 = 4 ∨ a % 6 = 5) ∧ p.parts.Nodup} := fun hn => by
    rw [rhs_eq_card _ hn]
    simp [permitted, requiresDistinct]
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [gollnitzClass, ConditionalGap, GapAtLeast]
    · have := h n
      rw [gollnitz_lhs hn, hr hn] at this
      exact_mod_cast this
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [rhs_zero]
      simp [lhs, counter_zero]
    · rw [gollnitz_lhs hn, hr hn, h n]

/-- The first Rogers–Ramanujan table equality at one positive total. -/
theorem rogersRamanujan_first_at {n : Nat} (hn : 0 < n) :
    lhs .rogersRamanujan1 n = (rhs .rogersRamanujan1 n : Int) ↔
    #{p : Nat.Partition n | GapAtLeast 2 p.parts} =
      #{p : Nat.Partition n | ∀ a ∈ p.parts, a % 5 = 1 ∨ a % 5 = 4} := by
  rw [rogersRamanujan_first_lhs hn, rogersRamanujan_first_rhs hn, Int.natCast_inj]

/-- The second Rogers–Ramanujan table equality at one positive total. -/
theorem rogersRamanujan_second_at {n : Nat} (hn : 0 < n) :
    lhs .rogersRamanujan2 n = (rhs .rogersRamanujan2 n : Int) ↔
    #{p : Nat.Partition n | GapAtLeast 2 p.parts ∧ ∀ a ∈ p.parts, 2 ≤ a} =
      #{p : Nat.Partition n | ∀ a ∈ p.parts, a % 5 = 2 ∨ a % 5 = 3} := by
  rw [rogersRamanujan_second_lhs hn, rogersRamanujan_second_rhs hn, Int.natCast_inj]

/-- The remaining content of Alladi's row equates two explicitly specified finite classes. -/
theorem alladi_row_at {n : Nat} (hn : 0 < n) :
    lhs .alladi n = (rhs .alladi n : Int) ↔
    #(Alladi.withoutTwo n) =
      #{p : Nat.Partition n | (∀ a ∈ p.parts, a % 2 = 1) ∧ p.parts.Nodup} := by
  rw [alladi_lhs hn, rhs_eq_card _ hn, Int.natCast_inj]
  simp [permitted, requiresDistinct]

end Thesis.Examples
