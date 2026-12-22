module

public import Leiden.Guarantees.Refinement

/-! # The guarantees in each iteration (Appendix D.1)

One iteration of the Leiden algorithm, from any partition, returns a `γ`-separated (Theorem 4,
`theorem4`) and `γ`-connected (Theorem 5, `theorem5`) partition, whose communities
are connected. -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- A partition with as many communities as nodes is the one into single nodes. -/
theorem eq_bot_of_card_parts {P : Partition V} (h : #P.parts = Fintype.card V) : P = ⊥ := by
  have h1 : ∀ A ∈ P.parts, 1 ≤ #A := fun A hA => card_pos.2 (P.nonempty_of_mem_parts hA)
  have h2 : ∑ A ∈ P.parts, #A = ∑ _A ∈ P.parts, 1 := by
    rw [P.sum_card_parts, sum_const, smul_eq_mul, mul_one, h, card_univ]
  refine eq_of_parts_subset fun A hA => ?_
  obtain ⟨v, rfl⟩ := card_eq_one.1 ((sum_eq_sum_iff_of_le h1).1 h2.symm A hA).symm
  exact Finpartition.mem_bot_iff.2 ⟨v, mem_univ v, rfl⟩

/-- Separation of a partition of the aggregate graph is separation of the flattened partition. -/
theorem separated_flatten {R : Partition V} {Q : Partition R.parts} :
    Separated G γ (flatten R Q) ↔ Separated (G.aggregate R) γ Q := by
  constructor
  · intro h 𝒞 h𝒞 𝒟 h𝒟
    rw [G.delta_aggregate]
    exact h _ (mem_parts_flatten.2 ⟨𝒞, h𝒞, rfl⟩) _ (mem_parts_flatten.2 ⟨𝒟, h𝒟, rfl⟩)
  · intro h C hC D hD
    obtain ⟨𝒞, h𝒞, rfl⟩ := mem_parts_flatten.1 hC
    obtain ⟨𝒟, h𝒟, rfl⟩ := mem_parts_flatten.1 hD
    rw [← G.delta_aggregate]
    exact h 𝒞 h𝒞 𝒟 h𝒟

/-- **Theorem 4** (`thm:gamma_separation`): each iteration of the Leiden algorithm returns a
`γ`-separated partition. -/
theorem theorem4 (hγ : 0 < γ) {P P' : Partition V} (h : LeidenIteration γ G P P') :
    Separated G γ P' := by
  induction h with
  | @done V _ _ G P P' h hdone =>
    -- at the highest level all communities are single nodes
    intro C hC D hD
    have hcard : ∀ A ∈ (⊥ : Partition V).parts, #A = 1 := fun A hA => by
      obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.1 hA
      exact card_singleton v
    exact (lemma3 hγ h hC hD (hcard C (eq_bot_of_card_parts hdone ▸ hC))
      (hcard D (eq_bot_of_card_parts hdone ▸ hD))).2
  | aggregate _ _ _ _ ih => exact separated_flatten.2 ih

/-- The graph `G` is the graph at some level of an iteration of the Leiden algorithm on the base
graph `G₀`, and `F` flattens sets of its nodes into sets of nodes of `G₀`. -/
structure Level {V₀ V : Type u} [Fintype V₀] [DecidableEq V₀] [Fintype V] [DecidableEq V]
    (G₀ : Graph V₀) (G : Graph V) (F : Finset V → Finset V₀) : Prop where
  union : ∀ C D, F (C ∪ D) = F C ∪ F D
  disjoint : ∀ {C D}, Disjoint C D → Disjoint (F C) (F D)
  edges : ∀ C D, G.edges C D = G₀.edges (F C) (F D)
  setSize : ∀ C, G.setSize C = G₀.setSize (F C)

section Level

variable {V₀ : Type u} [Fintype V₀] [DecidableEq V₀] {G₀ : Graph V₀} {F : Finset V → Finset V₀}

theorem Level.refl (G : Graph V) : Level G G id :=
  ⟨fun _ _ => rfl, id, fun _ _ => rfl, fun _ => rfl⟩

theorem Level.aggregate (h : Level G₀ G F) (R : Partition V) :
    Level G₀ (G.aggregate R) fun 𝒞 => F (flat 𝒞) where
  union 𝒞 𝒟 := by rw [flat_union, h.union]
  disjoint h' := h.disjoint (disjoint_flat.2 h')
  edges 𝒞 𝒟 := by rw [G.edges_aggregate, h.edges]
  setSize 𝒞 := by rw [G.setSize_aggregate, h.setSize]

theorem Level.excess (h : Level G₀ G F) (C D : Finset V) :
    G.excess γ C D = G₀.excess γ (F C) (F D) := by
  simp only [Graph.excess, h.edges, h.setSize]

theorem Level.sdiff (h : Level G₀ G F) {S C : Finset V} (hS : S ⊆ C) : F (C \ S) = F C \ F S := by
  have h1 : F C = F S ∪ F (C \ S) := by rw [← h.union, union_sdiff_of_subset hS]
  rw [h1, union_sdiff_cancel_left (h.disjoint disjoint_sdiff)]

/-- The sets `S_i` of the refinement phase are `γ`-connected if the nodes of the level are. -/
theorem Grown.connectedSet (h : Level G₀ G F) (hF : ∀ v, ConnectedSet G₀ γ (F {v})) {S C : Finset V}
    (hC : Grown G γ S C) : ConnectedSet G₀ γ (F C) := by
  induction hC with
  | single _ => exact hF _
  | @add C u _ _ huC _ hu ih =>
    rw [insert_eq, h.union]
    refine .union (hF u) ih (h.disjoint (by simpa using huC)) ?_
    rw [← h.setSize, ← h.setSize, ← h.edges]
    exact sub_nonneg.1 hu

/-- If the nodes of a level are `γ`-connected, so are the communities that the iteration returns:
each node of the next level is, being one of the sets that the refinement phase builds. -/
theorem LeidenIteration.connectedSet {P P' : Partition V} (h : LeidenIteration γ G P P') :
    ∀ {F : Finset V → Finset V₀}, Level G₀ G F → (∀ v, ConnectedSet G₀ γ (F {v})) →
      ∀ C ∈ P'.parts, ConnectedSet G₀ γ (F C) := by
  induction h with
  | done _ hdone =>
    intro F _ hF' C hC
    obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.1 (eq_bot_of_card_parts hdone ▸ hC)
    exact hF' v
  | @aggregate V _ _ G P P₁ R Q _ _ hR _ ih =>
    intro F hF hF' C hC
    obtain ⟨𝒞, h𝒞, rfl⟩ := mem_parts_flatten.1 hC
    refine ih (hF.aggregate R) (fun A => ?_) 𝒞 h𝒞
    obtain ⟨D, _, _, hg⟩ := hR.exists_grown A.1 A.2
    simpa [flat] using hg.connectedSet hF hF'

end Level

/-- **Theorem 5** (`thm:gamma_connectedness`): each iteration of the Leiden algorithm returns a
`γ`-connected partition. -/
theorem theorem5 {P P' : Partition V} (h : LeidenIteration γ G P P') :
    ∀ C ∈ P'.parts, ConnectedSet G γ C :=
  h.connectedSet (.refl G) fun v => .single v

/-- **The communities found by the Leiden algorithm are connected** (`leiden-connected`), whatever
the partition it starts from, when every node has a positive size. The paper does not state this
hypothesis: for modularity it excludes isolated nodes, with which the claim fails
(`leiden_disconnected_isolated`). -/
theorem leiden_isConnected (hpos : ∀ v, 0 < G.size v) (hγ : 0 < γ) {P P' : Partition V}
    (h : LeidenIteration γ G P P') : ∀ C ∈ P'.parts, IsConnected G C :=
  fun C hC => (theorem5 h C hC).isConnected hpos hγ

end Leiden

end
