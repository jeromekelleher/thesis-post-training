module

public import Extensions.SuccessorSums
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# The tree behind the succession rule

`SuccessorBijection` obtains every composition b other than [n] from one pair (l, j). Calling l
the parent of b makes S(n, m) a rooted tree with root [n], in which l has μ(l) children. The
identity ∑ μ(l) = C(n, m) - 1 says that a tree has one edge fewer than it has vertices.

The leaves are the compositions at which the succession rule writes a single part.
`TerminalCount` shows that there are as many of them as terminal compositions.

| Statement | Declarations |
|---|---|
| the graph is a tree, and l has μ(l) children | `graph_isTree`, `card_children` |
| every child of l ≠ [n] is lexicographically larger than l | `lt_fill` |
-/

namespace Extensions.SuccessorTree

open Extensions.IRC Extensions.SuccessorBijection

/-! ## The tree -/

/-- The compositions in S(n, m). -/
abbrev Vertex (σ : Nat → Nat) (n m : Nat) : Type := {l : List Nat // Bounded σ n m l}

/-- b is obtained from l by the cut succession rule. -/
def IsChild (σ : Nat → Nat) (m : Nat) (l b : List Nat) : Prop :=
  ∃ j, 0 < j ∧ j ≤ inserted σ m l ∧ fill σ m l j = b

/-- Each composition is joined to its children. -/
def graph (σ : Nat → Nat) (n m : Nat) : SimpleGraph (Vertex σ n m) :=
  SimpleGraph.fromRel fun l b => IsChild σ m l.1 b.1

theorem finite_vertex (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (n : Nat) {m : Nat}
    (hm : 0 < m) : Finite (Vertex σ n m) :=
  Finite.of_injective (β := (ircs σ n m).toFinset)
    (fun l => ⟨l.1, List.mem_toFinset.mpr ((mem_ircs_iff σ hpos n m hm _).mpr l.2)⟩)
    fun _ _ h => Subtype.ext (congrArg (fun x => x.1) h)

theorem card_vertex (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (n : Nat) {m : Nat}
    (hm : 0 < m) : Nat.card (Vertex σ n m) = C σ n m := by
  rw [C, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun l => ?_)
  rw [List.mem_toFinset, mem_ircs_iff σ hpos n m hm]

/-- A child of a composition with at least two parts is lexicographically larger. -/
theorem lt_fill (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m j : Nat} {l : List Nat}
    (hl : Bounded σ n m l) (two : 2 ≤ l.length) (hji : j ≤ inserted σ m l) :
    l < fill σ m l j := by
  obtain ⟨front, a, z, rfl⟩ := Terminal.exists_last_pair two
  have hz : 0 < z := hl.1.2.2.1 z (by simp)
  rw [inserted_append_pair] at hji
  rw [fill_append_pair]
  exact (LexSucc.replace_pair front hl (cut_bounded σ hpos (Nat.succ_pos a) (by omega) hji)).2

/-- Every composition other than [n] is a child. -/
theorem exists_parent (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (hdip : DipsByOne σ)
    {n m : Nat} (hm : 0 < m) {b : List Nat} (hb : Bounded σ n m b) (ne : b ≠ [n]) :
    Bounded σ n m (unfill σ m b).1 ∧ IsChild σ m (unfill σ m b).1 b := by
  have h := fill_unfill σ hpos hdip hm hb ((two_le_length_iff hb).mpr ne)
  exact ⟨h.1, _, h.2⟩

theorem IsChild.parent_eq {σ : Nat → Nat} (hpos : ∀ x, 0 < x → 0 < σ x) {n m : Nat} (hm : 0 < m)
    {l b : List Nat} (hl : Bounded σ n m l) (h : IsChild σ m l b) : (unfill σ m b).1 = l := by
  obtain ⟨j, hj, hji, rfl⟩ := h
  rw [unfill_fill σ hpos hm hl hj hji]

theorem IsChild.two_le_length {σ : Nat → Nat} (hpos : ∀ x, 0 < x → 0 < σ x) {n m : Nat}
    (hm : 0 < m) {l b : List Nat} (hl : Bounded σ n m l) (h : IsChild σ m l b) :
    2 ≤ b.length := by
  obtain ⟨j, hj, hji, rfl⟩ := h
  exact (fill_bounded σ hpos hm hl hj hji).2

/-- A composition is never its own child. -/
theorem IsChild.ne {σ : Nat → Nat} (hpos : ∀ x, 0 < x → 0 < σ x) {n m : Nat} (hm : 0 < m)
    {l b : List Nat} (hl : Bounded σ n m l) (h : IsChild σ m l b) : l ≠ b := by
  have two := h.two_le_length hpos hm hl
  obtain ⟨j, hj, hji, rfl⟩ := h
  intro e
  exact (lt_fill σ hpos hl (e ▸ two) hji).ne e

/-- The number of children of l is the number μ(l) of chain parts that the rule inserts. -/
theorem card_children (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) {n m : Nat} (hm : 0 < m)
    {l : List Nat} (hl : Bounded σ n m l) : {b | IsChild σ m l b}.ncard = inserted σ m l := by
  have e : {b | IsChild σ m l b} = (fill σ m l) '' (Finset.Icc 1 (inserted σ m l)) := by
    ext b
    simp [IsChild, Nat.lt_iff_add_one_le, and_assoc]
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]
  intro i hi j hj h
  simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
  have := congrArg (unfill σ m) h
  rw [unfill_fill σ hpos hm hl hi.1 hi.2, unfill_fill σ hpos hm hl hj.1 hj.2] at this
  exact congrArg Prod.snd this

/-- The compositions in S(n, m) form a tree under the cut succession rule. -/
theorem graph_isTree (σ : Nat → Nat) (hpos : ∀ x, 0 < x → 0 < σ x) (hdip : DipsByOne σ)
    {n m : Nat} (hm : 0 < m) (hmn : m ≤ n) : (graph σ n m).IsTree := by
  classical
  have fin := finite_vertex σ hpos n hm
  have order : WellFoundedLT (Vertex σ n m) := Finite.to_wellFoundedLT
  let root : Vertex σ n m := ⟨[n], (bounded_singleton σ (show 0 < n by omega)).1, hmn⟩
  have step : ∀ b : Vertex σ n m, b ≠ root →
      ∃ l : Vertex σ n m, l.1 = (unfill σ m b.1).1 ∧ IsChild σ m l.1 b.1 := fun b ne => by
    have h := exists_parent σ hpos hdip hm b.2 fun e => ne (Subtype.ext e)
    exact ⟨⟨_, h.1⟩, rfl, h.2⟩
  have adj : ∀ l b : Vertex σ n m, IsChild σ m l.1 b.1 → (graph σ n m).Adj l b := fun l b h =>
    ⟨fun e => h.ne hpos hm l.2 (congrArg Subtype.val e), Or.inl h⟩
  have reach : ∀ b : Vertex σ n m, (graph σ n m).Reachable b root := by
    intro b
    induction b using (wellFounded_lt (α := Vertex σ n m)).induction with
    | _ b ih =>
      by_cases hb : b = root
      · rw [hb]
      · obtain ⟨l, -, h⟩ := step b hb
        refine (adj l b h).symm.reachable.trans ?_
        by_cases hl : l = root
        · rw [hl]
        · refine ih l ?_
          obtain ⟨j, hj, hji, e⟩ := h
          have two := (two_le_length_iff l.2).mpr fun e => hl (Subtype.ext e)
          have lt := lt_fill σ hpos l.2 two hji
          rw [e] at lt
          exact lt
  have conn : (graph σ n m).Connected :=
    { preconnected := fun a b => (reach a).trans (reach b).symm, nonempty := ⟨root⟩ }
  refine SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨conn, Nat.le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  have parent : ∀ b : Vertex σ n m, ∃ l : Vertex σ n m, b ≠ root →
      l.1 = (unfill σ m b.1).1 := fun b => by
    by_cases hb : b = root
    · exact ⟨root, fun h => (h hb).elim⟩
    · obtain ⟨l, hl, -⟩ := step b hb
      exact ⟨l, fun _ => hl⟩
  choose up hup using parent
  have cover : (graph σ n m).edgeSet ⊆ (fun b => s(up b, b)) '' {b | b ≠ root} := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet]
      have key : ∀ l c : Vertex σ n m, IsChild σ m l.1 c.1 → c ≠ root ∧ up c = l := fun l c h => by
        have two := h.two_le_length hpos hm l.2
        have ne : c ≠ root := fun e => by simp [e, root] at two
        exact ⟨ne, Subtype.ext ((hup c ne).trans (h.parent_eq hpos hm l.2))⟩
      rintro ⟨-, h | h⟩
      · exact ⟨b, (key a b h).1, by simp only [(key a b h).2]⟩
      · exact ⟨a, (key b a h).1, by simp only [(key b a h).2, Sym2.eq_swap]⟩
  have bound := (Set.ncard_le_ncard cover).trans (Set.ncard_image_le (Set.toFinite _))
  have count : {b : Vertex σ n m | b ≠ root}.ncard + 1 = Nat.card (Vertex σ n m) := by
    have e : {b : Vertex σ n m | b ≠ root} = Set.univ \ {root} := by ext; simp
    rw [e, Set.ncard_sdiff_singleton_add_one (Set.mem_univ root), Set.ncard_univ]
  rw [Nat.card_coe_set_eq]
  omega

end Extensions.SuccessorTree
