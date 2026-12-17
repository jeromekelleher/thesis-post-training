module

public import Extensions.SuccessorSums

@[expose] public section

/-!
# Terminal compositions and the succession rule

Source: `thesis/girc/girc.tex`, `def-terminal-compositions` (lines 1300–1308) and the question
after `the-ntirc` (lines 1466–1479) of how T(n, m) relates to C(n, m), raised again in
`thesis/cfw/cfw.tex`.

Call l a leaf if the succession rule writes a single part after it, so that μ(l) = 0. The
terminal compositions are different from the leaves in general, but there are as many of them.
A leaf is recognised by its last two parts x, y alone: y ≤ σ(x+1). When σ(x) = rx + d this
leaves out exactly the compositions whose last part can be lowered by r + 1.

The argument counts compositions b ≠ [n] by whether the second last part is σ of the one
before it. Such b are the terminal compositions with at least two parts, after merging their
last two parts. The other b are the first children `fill l 1`, one for each l that is not a leaf.

| Statement | Declarations |
|---|---|
| T(n, m) is the number of leaves | `T_eq_leaves` |
| T(n) = #{l : y ≤ σ(x+1)}, with x = 0 for [n] | `T_eq_card_last_two` |
| T(n, m) + C(n-r-1, m) = C(n, m) for σ(x) = rx + d | `T_affine` |
| T(n) + p(n-2) = p(n) for partitions, as in `the-ntac` | `T_partitions` |
-/

namespace Extensions.Terminal

open Extensions.IRC Extensions.SuccessorBijection

/-! ## Compositions whose second last part continues the chain -/

/-- There are at least three parts and the second last is σ of the one before it. -/
def Chained (σ : Nat → Nat) : List Nat → Prop
  | [x, c, _] => c = σ x
  | _ :: y :: z :: w :: t => Chained σ (y :: z :: w :: t)
  | _ => False

instance chainedDecidable (σ : Nat → Nat) : (l : List Nat) → Decidable (Chained σ l)
  | [] | [_] | [_, _] => isFalse id
  | [x, c, _] => inferInstanceAs (Decidable (c = σ x))
  | _ :: y :: z :: w :: t => chainedDecidable σ (y :: z :: w :: t)

private theorem chained_of_tight (σ : Nat → Nat) {x y z : Nat} {t : List Nat}
    (h : Tight σ (σ x) (y :: z :: t)) : Chained σ (x :: y :: z :: t) := by
  induction t generalizing x y z with
  | nil => exact h.1
  | cons w t ih => exact ih (h.1 ▸ h.2)

/-- A first child is one whose second last part does not continue the chain. -/
theorem unfill_snd_eq_one_iff (σ : Nat → Nat) {m : Nat} {b : List Nat} (two : 2 ≤ b.length) :
    (unfill σ m b).2 = 1 ↔ ¬ Chained σ b := by
  match b, two with
  | [x, y], _ =>
    rw [unfill, ite_eq_left (show Tight σ (σ x) [y] from trivial)]
    split <;> simp [Chained]
  | x :: y :: z :: t, _ =>
    rw [unfill]
    by_cases h : Tight σ (σ x) (y :: z :: t)
    · rw [ite_eq_left h]
      have := chained_of_tight σ h
      split <;> simp [this]
    · rw [ite_eq_right h]
      change (unfill σ (σ x) (y :: z :: t)).2 = 1 ↔ _
      rw [unfill_snd_eq_one_iff σ (by simp)]
      cases t with
      | nil =>
        have : ¬ y = σ x := fun e => h ⟨e, trivial⟩
        simp [Chained, this]
      | cons w t => rfl

/-! ## Splitting the last part of a terminal composition -/

/-- Split the last part y after a as σ(a), y - σ(a). -/
def split (σ : Nat → Nat) : List Nat → List Nat
  | [a, y] => [a, σ a, y - σ a]
  | x :: y :: z :: t => x :: split σ (y :: z :: t)
  | l => l

/-- Add the last part to the one before it. -/
def merge : List Nat → List Nat
  | [a, c, z] => [a, c + z]
  | x :: y :: z :: w :: t => x :: merge (y :: z :: w :: t)
  | l => l

theorem split_spec (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m : Nat} (hm : 0 < m)
    {l : List Nat} (hl : Bounded σ n m l) (two : 2 ≤ l.length) (ht : IsTerminal σ l) :
    Bounded σ n m (split σ l) ∧ 3 ≤ (split σ l).length ∧ Chained σ (split σ l) ∧
      merge (split σ l) = l := by
  match l, two with
  | [a, y], _ =>
    obtain ⟨hma, han, tail⟩ := (bounded_cons_iff σ hm).mp hl
    have ht : σ a + σ (σ a) ≤ y := (isTerminal_append_pair σ [] a y).mp ht
    have hs := hpos a (by omega)
    have hss := hpos _ hs
    have total : y = n - a := by simpa using tail.1.2.1
    refine ⟨(bounded_cons_iff σ hm).mpr ⟨hma, han, (bounded_cons_iff σ hs).mpr
      ⟨Nat.le_refl _, by omega, ?_⟩⟩, by simp [split], rfl, ?_⟩
    · rw [← total]
      exact ⟨(bounded_singleton σ (by omega)).1, show σ (σ a) ≤ y - σ a by omega⟩
    · rw [split, merge]
      congr 2
      omega
  | x :: y :: z :: t, _ =>
    obtain ⟨hmx, hxn, tail⟩ := (bounded_cons_iff σ hm).mp hl
    obtain ⟨b, len, ch, eq⟩ := split_spec σ hpos (hpos x (by omega)) tail (by simp)
      ((isTerminal_cons σ x (by simp)).mp ht)
    rw [split]
    match hs : split σ (y :: z :: t), len with
    | p :: q :: r :: u, _ =>
      rw [hs] at b ch eq
      exact ⟨(bounded_cons_iff σ hm).mpr ⟨hmx, hxn, b⟩, by simp, ch, by rw [merge, eq]⟩

theorem merge_spec (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m : Nat} (hm : 0 < m)
    {b : List Nat} (hb : Bounded σ n m b) (hc : Chained σ b) :
    Bounded σ n m (merge b) ∧ 2 ≤ (merge b).length ∧ IsTerminal σ (merge b) ∧
      split σ (merge b) = b := by
  match b with
  | [] | [_] | [_, _] => exact hc.elim
  | [a, c, z] =>
    obtain ⟨hma, han, tail⟩ := (bounded_cons_iff σ hm).mp hb
    obtain rfl : c = σ a := hc
    have hs := hpos a (by omega)
    obtain ⟨-, hcn, last⟩ := (bounded_cons_iff σ hs).mp tail
    have low := bounded_le σ last
    have total : z = n - a - σ a := by simpa using last.1.2.1
    refine ⟨(bounded_cons_iff σ hm).mpr ⟨hma, han, ?_⟩, by simp [merge],
      (isTerminal_append_pair σ [] a _).mpr (by omega), by simp [merge, split]⟩
    have e : σ a + z = n - a := by omega
    rw [e]
    exact ⟨(bounded_singleton σ (by omega)).1, show σ a ≤ n - a by omega⟩
  | x :: y :: z :: w :: t =>
    obtain ⟨hmx, hxn, tail⟩ := (bounded_cons_iff σ hm).mp hb
    obtain ⟨b, len, ht, eq⟩ := merge_spec σ hpos (hpos x (by omega)) tail hc
    rw [merge]
    match hs : merge (y :: z :: w :: t), len with
    | p :: q :: u, _ =>
      rw [hs] at b ht eq
      exact ⟨(bounded_cons_iff σ hm).mpr ⟨hmx, hxn, b⟩, by simp,
        (isTerminal_cons σ x (by simp)).mpr ht, by rw [split, eq]⟩

/-! ## Terminal compositions and leaves -/

/-- There are as many terminal compositions as there are leaves. -/
theorem T_eq_leaves (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (hdip : DipsByOne σ)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    T σ n m = ((ircs σ n m).toFinset.filter (inserted σ m · = 0)).card := by
  classical
  have mem : ∀ l, l ∈ (ircs σ n m).toFinset ↔ Bounded σ n m l := fun l => by
    rw [List.mem_toFinset, mem_ircs_iff σ hpos n m hm]
  have hn : 0 < n := by omega
  set S := (ircs σ n m).toFinset with hS
  have single : [n] ∈ S := (mem _).mpr ⟨(bounded_singleton σ hn).1, hmn⟩
  have hT : T σ n m = (S.filter (IsTerminal σ)).card := by
    rw [T, ← Set.ncard_coe_finset]
    congr 1
    ext l
    simp [terminalSet, mem]
  have first : (S.filter (0 < inserted σ m ·)).card =
      ((S.erase [n]).filter (¬ Chained σ ·)).card := by
    refine Finset.card_nbij' (fun l => fill σ m l 1) (fun b => (unfill σ m b).1) ?_ ?_ ?_ ?_
    · intro l h
      simp only [Finset.mem_coe, Finset.mem_filter, mem] at h
      have hb := fill_bounded σ hpos hm h.1 Nat.one_pos h.2
      have back := unfill_fill σ hpos hm h.1 Nat.one_pos h.2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, mem]
      exact ⟨⟨(two_le_length_iff hb.1).mp hb.2, hb.1⟩,
        (unfill_snd_eq_one_iff σ hb.2).mp (by rw [back])⟩
    · intro b h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, mem] at h
      have two := (two_le_length_iff h.1.2).mpr h.1.1
      have h' := fill_unfill σ hpos hdip hm h.1.2 two
      simp only [Finset.mem_coe, Finset.mem_filter, mem]
      exact ⟨h'.1, by omega⟩
    · intro l h
      simp only [Finset.mem_coe, Finset.mem_filter, mem] at h
      simp only [unfill_fill σ hpos hm h.1 Nat.one_pos h.2]
    · intro b h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, mem] at h
      have two := (two_le_length_iff h.1.2).mpr h.1.1
      have h' := (fill_unfill σ hpos hdip hm h.1.2 two).2.2.2
      rwa [(unfill_snd_eq_one_iff σ two).mpr h.2] at h'
  have long : ((S.filter (IsTerminal σ)).erase [n]).card =
      ((S.erase [n]).filter (Chained σ ·)).card := by
    refine Finset.card_nbij' (split σ) merge ?_ ?_ ?_ ?_
    · intro l h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, mem] at h
      have h' := split_spec σ hpos hm h.2.1 ((two_le_length_iff h.2.1).mpr h.1) h.2.2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, mem]
      exact ⟨⟨(two_le_length_iff h'.1).mp (by omega), h'.1⟩, h'.2.2.1⟩
    · intro b h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, mem] at h
      have h' := merge_spec σ hpos hm h.1.2 h.2
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, mem]
      exact ⟨(two_le_length_iff h'.1).mp h'.2.1, h'.1, h'.2.2.1⟩
    · intro l h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, mem] at h
      exact (split_spec σ hpos hm h.2.1 ((two_le_length_iff h.2.1).mpr h.1) h.2.2).2.2.2
    · intro b h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, mem] at h
      exact (merge_spec σ hpos hm h.1.2 h.2).2.2.2
  have t1 := Finset.card_erase_add_one
    (Finset.mem_filter.mpr ⟨single, Or.inl rfl⟩ : [n] ∈ S.filter (IsTerminal σ))
  have t2 := Finset.card_erase_add_one single
  have t3 := Finset.card_filter_add_card_filter_not (s := S.erase [n]) (Chained σ ·)
  have t4 := Finset.card_filter_add_card_filter_not (s := S) (inserted σ m · = 0)
  simp only [← Nat.pos_iff_ne_zero] at t4
  omega

/-- A leaf is recognised by its last two parts x, y, with x = 0 for a single part. -/
theorem leaf_iff (σ : Nat → Nat) {l : List Nat} (hne : l ≠ []) :
    inserted σ 1 l = 0 ↔
      PartitionTheory.last l ≤ σ (PartitionTheory.penult l + 1) := by
  rw [PartitionTheory.inserted_eq σ hne]
  have h := lt_chainParts_iff (σ := σ)
    (n := PartitionTheory.penult l + PartitionTheory.last l) (m := PartitionTheory.penult l + 1)
    (j := 0)
  simp only [Nat.zero_le, and_true] at h
  omega

/-- T(n) is the number of compositions whose last two parts x, y satisfy y ≤ σ(x+1). -/
theorem T_eq_card_last_two (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (hdip : DipsByOne σ)
    {n : Nat} (hn : 0 < n) :
    T σ n 1 = ((ircs σ n 1).toFinset.filter fun l =>
      PartitionTheory.last l ≤ σ (PartitionTheory.penult l + 1)).card := by
  rw [T_eq_leaves σ hpos hdip Nat.one_pos hn]
  congr 1
  refine Finset.filter_congr fun l hl => ?_
  rw [List.mem_toFinset, mem_ircs_iff σ hpos n 1 Nat.one_pos] at hl
  exact leaf_iff σ hl.1.1

/-! ## Affine restrictions -/

/-- Apply f to the last part. -/
def mapLast (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | [z] => [f z]
  | x :: y :: t => x :: mapLast f (y :: t)

theorem mapLast_mapLast (f g : Nat → Nat) : (l : List Nat) →
    mapLast f (mapLast g l) = mapLast (f ∘ g) l
  | [] | [_] => rfl
  | x :: y :: t => by
    have ih := mapLast_mapLast f g (y :: t)
    rw [mapLast, mapLast]
    cases h : mapLast g (y :: t) with
    | nil => cases t <;> simp [mapLast] at h
    | cons p u => rw [mapLast, ← h, ih]

private theorem mapLast_cons {f : Nat → Nat} {x : Nat} {t : List Nat} (h : t ≠ []) :
    mapLast f (x :: t) = x :: mapLast f t := by
  cases t with
  | nil => exact (h rfl).elim
  | cons => rfl

private theorem mapLast_ne_nil {f : Nat → Nat} {t : List Nat} (h : t ≠ []) :
    mapLast f t ≠ [] := by
  match t with
  | [] => exact (h rfl).elim
  | [_] | _ :: _ :: _ => simp [mapLast]

private theorem bounded_cons_iff' (σ : Nat → Nat) {n m x : Nat} {t : List Nat} (hm : 0 < m)
    (ht : t ≠ []) : Bounded σ n m (x :: t) ↔ m ≤ x ∧ x < n ∧ Bounded σ (n - x) (σ x) t := by
  cases t with
  | nil => exact (ht rfl).elim
  | cons => exact bounded_cons_iff σ hm

/-- Raising the last part by r + 1 gives a composition which is not a leaf. -/
private theorem raise_spec {r d n m : Nat} (hpos : ∀ x, 0 < x → 0 < r * x + d) (hm : 0 < m)
    (hs : m + (r * m + d) ≤ n + r + 1) {l : List Nat} (hl : Bounded (fun x => r * x + d) n m l) :
    Bounded (fun x => r * x + d) (n + r + 1) m (mapLast (· + (r + 1)) l) ∧
      0 < inserted (fun x => r * x + d) m (mapLast (· + (r + 1)) l) := by
  match l with
  | [] => exact (hl.1.1 rfl).elim
  | [z] =>
    obtain rfl : z = n := by simpa using hl.1.2.1
    have low : m ≤ z := hl.2
    exact ⟨⟨(bounded_singleton _ (show 0 < z + (r + 1) by omega)).1,
      show m ≤ z + (r + 1) by omega⟩, lt_chainParts_iff.mpr ⟨⟨hm, by dsimp only; omega⟩, Nat.zero_le _⟩⟩
  | [a, z] =>
    obtain ⟨hma, han, tail⟩ := (bounded_cons_iff _ hm).mp hl
    have low : r * a + d ≤ z := tail.2
    have total : z = n - a := by simpa using tail.1.2.1
    refine ⟨(bounded_cons_iff _ hm).mpr ⟨hma, by omega, ?_⟩, lt_chainParts_iff.mpr
      ⟨⟨Nat.succ_pos a, ?_⟩, Nat.zero_le _⟩⟩
    · rw [show n + r + 1 - a = z + (r + 1) by omega]
      exact ⟨(bounded_singleton _ (Nat.succ_pos _)).1, show r * a + d ≤ z + (r + 1) by omega⟩
    · show a + 1 + (r * (a + 1) + d) ≤ a + (z + (r + 1))
      rw [Nat.mul_succ]
      omega
  | x :: y :: w :: t =>
    obtain ⟨hmx, hxn, tail⟩ := (bounded_cons_iff _ hm).mp hl
    have low := bounded_le _ tail
    have hy := tail.2
    obtain ⟨b, i⟩ := raise_spec hpos (hpos x (by omega)) (n := n - x) (by
      obtain ⟨hy, hyn, rest⟩ := (bounded_cons_iff _ (hpos x (by omega))).mp tail
      have := bounded_le _ rest
      have : r * (r * x + d) ≤ r * y := Nat.mul_le_mul_left r hy
      omega) tail
    rw [show n - x + r + 1 = n + r + 1 - x by omega] at b
    refine ⟨?_, ?_⟩
    · rw [mapLast_cons (by simp)]
      exact (bounded_cons_iff' _ hm (mapLast_ne_nil (by simp))).mpr ⟨hmx, by omega, b⟩
    · cases t <;> exact i

/-- A composition which is not a leaf can have its last part lowered by r + 1. -/
private theorem lower_spec {r d n m : Nat} (hpos : ∀ x, 0 < x → 0 < r * x + d) (hm : 0 < m)
    (hn : m + r + 1 ≤ n) {l : List Nat} (hl : Bounded (fun x => r * x + d) n m l)
    (hi : 0 < inserted (fun x => r * x + d) m l) :
    Bounded (fun x => r * x + d) (n - r - 1) m (mapLast (· - (r + 1)) l) ∧
      mapLast (· + (r + 1)) (mapLast (· - (r + 1)) l) = l := by
  match l with
  | [] => exact (hl.1.1 rfl).elim
  | [z] =>
    obtain rfl : z = n := by simpa using hl.1.2.1
    refine ⟨⟨?_, show m ≤ z - (r + 1) by omega⟩, ?_⟩
    · rw [show z - r - 1 = z - (r + 1) by omega]
      exact (bounded_singleton _ (show 0 < z - (r + 1) by omega)).1
    · simp only [mapLast]
      congr 1
      omega
  | [a, z] =>
    obtain ⟨hma, han, tail⟩ := (bounded_cons_iff _ hm).mp hl
    have total : z = n - a := by simpa using tail.1.2.1
    have high := (lt_chainParts_iff.mp (show 0 + 1 ≤ _ from hi)).1.2
    rw [Nat.mul_succ] at high
    have := hpos a (by omega)
    refine ⟨(bounded_cons_iff _ hm).mpr ⟨hma, by omega, ?_⟩, ?_⟩
    · rw [show n - r - 1 - a = z - (r + 1) by omega]
      exact ⟨(bounded_singleton _ (by omega)).1, show r * a + d ≤ z - (r + 1) by omega⟩
    · simp only [mapLast]
      congr 2
      omega
  | x :: y :: w :: t =>
    obtain ⟨hmx, hxn, tail⟩ := (bounded_cons_iff _ hm).mp hl
    have hs := hpos x (by omega)
    have hi' : 0 < inserted (fun x => r * x + d) (r * x + d) (y :: w :: t) := hi
    have room : r * x + d + r + 1 ≤ n - x := by
      obtain ⟨front, a, z, e⟩ := exists_last_pair (l := y :: w :: t) (by simp)
      have hb := tail
      rw [e] at hi' hb
      rw [inserted_append_pair] at hi'
      have high := (lt_chainParts_iff.mp (show 0 + 1 ≤ _ from hi')).1.2
      rw [Nat.mul_succ] at high
      have total := hb.1.2.1
      simp only [List.sum_append, List.sum_cons, List.sum_nil] at total
      cases front with
      | nil =>
        have : r * x + d ≤ a := hb.2
        omega
      | cons p u =>
        have : r * x + d ≤ p := hb.2
        have := hb.1.2.2.1 a (by simp)
        simp only [List.sum_cons] at total
        omega
    obtain ⟨b, e⟩ := lower_spec hpos hs room tail hi'
    rw [show n - x - r - 1 = n - r - 1 - x by omega] at b
    have low := bounded_le _ b
    rw [mapLast_cons (by simp), mapLast_cons (mapLast_ne_nil (by simp)), e]
    exact ⟨(bounded_cons_iff' _ hm (mapLast_ne_nil (by simp))).mpr ⟨hmx, by omega, b⟩, rfl⟩

/-- For σ(x) = rx + d there are C(n, m) - C(n-r-1, m) terminal compositions. The case r = 1,
d = 0 is `the-ntac`, and r = 0, d = 1 says that half of all compositions are terminal. -/
theorem T_affine {r d : Nat} (hrd : 0 < r + d) {n m : Nat} (hm : 0 < m) (hn : m + r + 1 ≤ n)
    (hs : m + (r * m + d) ≤ n) :
    T (fun x => r * x + d) n m + C (fun x => r * x + d) (n - r - 1) m =
      C (fun x => r * x + d) n m := by
  have hpos : ∀ x, 0 < x → 0 < r * x + d := fun x hx => by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · omega
    · have := Nat.mul_pos hr hx
      omega
  have hdip : DipsByOne (fun x => r * x + d) := dipsByOne_of_mono fun a b _ h => by
    have := Nat.mul_le_mul_left r h
    omega
  rw [T_eq_leaves _ hpos hdip hm (by omega), C, C,
    ← Finset.card_filter_add_card_filter_not (s := (ircs _ n m).toFinset) (inserted _ m · = 0)]
  congr 1
  refine (Finset.card_nbij' (mapLast (· - (r + 1))) (mapLast (· + (r + 1))) ?_ ?_ ?_ ?_).symm
  all_goals intro l h
  all_goals simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset,
    mem_ircs_iff (fun x => r * x + d) hpos _ m hm, ← Nat.pos_iff_ne_zero] at h ⊢
  · exact (lower_spec hpos hm hn h.1 h.2).1
  · have := raise_spec hpos hm (by omega) h
    rwa [show n - r - 1 + r + 1 = n by omega] at this
  · exact (lower_spec hpos hm hn h.1 h.2).2
  · rw [mapLast_mapLast]
    have : ((· - (r + 1)) ∘ (· + (r + 1)) : Nat → Nat) = id := by
      funext z
      simp
    rw [this]
    clear h
    induction l with
    | nil => rfl
    | cons x t ih => cases t with
      | nil => rfl
      | cons => exact congrArg (x :: ·) ih

/-- The count of terminal partitions from `the-ntac`, as a case of `T_affine`. -/
theorem T_partitions {n : Nat} (hn : 3 ≤ n) :
    T id n 1 + partitionCount (n - 2 : Nat) = partitionCount n := by
  have h := T_affine (r := 1) (d := 0) (by decide) (n := n) (m := 1) (by decide) hn (by omega)
  rw [show (fun x => 1 * x + 0) = id by funext x; simp, Nat.sub_sub] at h
  rwa [← PartitionTheory.C_id_eq_partitionCount (by omega),
    ← PartitionTheory.C_id_eq_partitionCount (by omega)]

end Extensions.Terminal
