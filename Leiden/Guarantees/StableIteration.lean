module

public import Leiden.Guarantees.EachIteration

/-! # The guarantees in stable iterations (Appendix D.2)

An iteration of the Leiden algorithm keeps the partition or strictly increases the quality
(`LeidenIteration.eq_or_lt`). When it keeps the partition, the partition is subpartition `γ`-dense
(Theorem 6, `theorem6`) and node optimal (Theorem 7, `theorem7`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- **Strict improvements** (`strict-improvement`): an iteration of the Leiden algorithm keeps the
partition or strictly increases the quality; in particular `H(P_{t+1}) = H(P_t)` implies
`P_{t+1} = P_t`. -/
theorem LeidenIteration.eq_or_lt {P P' : Partition V} (h : LeidenIteration γ G P P') :
    P' = P ∨ G.quality γ P < G.quality γ P' := by
  induction h with
  | done h _ => exact h.eq_or_lt
  | @aggregate V _ _ G P P₁ R Q h _ hR _ ih =>
    rw [← G.quality_flatten, ← G.quality_flatten, flatten_maintain hR.le] at ih
    have hQ : flatten R Q = P₁ ∨ G.quality γ P₁ < G.quality γ (flatten R Q) :=
      ih.imp (fun h => by rw [h, flatten_maintain hR.le]) id
    rcases h.eq_or_lt with rfl | h
    · exact hQ
    · rcases hQ with hQ | hQ
      · exact Or.inr (hQ ▸ h)
      · exact Or.inr (h.trans hQ)

/-- In a stable iteration, neither `MoveNodesFast` nor the following levels change the partition. -/
theorem stable_aggregate {P P₁ R : Partition V} {Q : Partition R.parts} (h : MoveNodesFast G γ P P₁)
    (hR : R ≤ P₁) (hQ : LeidenIteration γ (G.aggregate R) (maintain R P₁) Q)
    (hP : flatten R Q = P) : P₁ = P ∧ Q = maintain R P₁ := by
  have hlt : Q = maintain R P₁ ∨ G.quality γ P₁ < G.quality γ P := by
    have := hQ.eq_or_lt
    rwa [← G.quality_flatten, ← G.quality_flatten, flatten_maintain hR, hP] at this
  have hP₁ : P₁ = P := by
    rcases h.eq_or_lt with h | h
    · exact h
    · rcases hlt with hlt | hlt
      · rw [← hP, hlt, flatten_maintain hR]
      · exact absurd h hlt.not_gt
  exact ⟨hP₁, hlt.resolve_right (by rw [hP₁]; exact lt_irrefl _)⟩

/-- In a stable iteration, no level of aggregation changes the partition. -/
theorem LeidenIteration.stable {P P' : Partition V} (h : LeidenIteration γ G P P') (hP : P' = P) :
    MoveNodesFast G γ P P ∧ (#P.parts = Fintype.card V ∨ ∃ R, RefinePartition G γ P R ∧
      LeidenIteration γ (G.aggregate R) (maintain R P) (maintain R P)) := by
  cases h with
  | done h hdone =>
    subst hP
    exact ⟨h, Or.inl hdone⟩
  | @aggregate _ _ _ _ _ P₁ R Q h _ hR hQ =>
    obtain ⟨rfl, rfl⟩ := stable_aggregate h hR.le hQ hP
    exact ⟨h, Or.inr ⟨R, hR, hQ⟩⟩

section Level

variable {V₀ : Type u} [Fintype V₀] [DecidableEq V₀] {G₀ : Graph V₀} {F : Finset V → Finset V₀}

/-- Separating a set from its community has the same effect at every level. -/
theorem Level.delta_empty (h : Level G₀ G F) {P₀ : Partition V₀} {S C : Finset V}
    (hC₀ : F C ∈ P₀.parts) (hS : S ⊆ C) :
    G₀.delta γ P₀ (F S) ∅ = - G.excess γ S (C \ S) := by
  have hF : F S ⊆ F C := by
    conv_rhs => rw [← union_sdiff_of_subset hS, h.union]
    exact subset_union_left
  rw [G₀.delta_empty γ hC₀ hF, ← h.sdiff hS, ← h.excess]

/-- The sets `S_i` of the refinement phase are subpartition `γ`-dense if the nodes of the level are,
as long as they are well connected within their community. -/
theorem Grown.subpartitionDenseSet (h : Level G₀ G F) {P₀ : Partition V₀}
    (hF : ∀ v, SubpartitionDenseSet G₀ γ P₀ (F {v})) {S C : Finset V}
    (hS₀ : F S ∈ P₀.parts) (hC : Grown G γ S C) (hwell : 0 ≤ G.excess γ C (S \ C)) :
    C ⊆ S ∧ SubpartitionDenseSet G₀ γ P₀ (F C) := by
  induction hC with
  | single hv => exact ⟨singleton_subset_iff.2 hv, hF _⟩
  | @add C u _ huS huC hCwell hu ih =>
    obtain ⟨hCS, ih⟩ := ih hCwell
    have hsub : insert u C ⊆ S := insert_subset huS hCS
    refine ⟨hsub, ?_⟩
    have hd : G₀.delta γ P₀ (F (insert u C)) ∅ ≤ 0 := by
      rw [h.delta_empty hS₀ hsub]
      linarith
    rw [insert_eq, h.union] at hd ⊢
    refine .union (hF u) ih (h.disjoint (by simpa using huC)) ?_ hd
    rw [← h.setSize, ← h.setSize, ← h.edges]
    exact sub_nonneg.1 hu

/-- If the nodes of a level of a stable iteration are subpartition `γ`-dense, so are the
communities: each node of the next level is, being one of the sets that the refinement phase builds,
which cannot be separated from its community, or `MoveNodesFast` would have moved it. -/
theorem LeidenIteration.subpartitionDenseSet {P P' : Partition V} (h : LeidenIteration γ G P P') :
    ∀ {F : Finset V → Finset V₀} {P₀ : Partition V₀}, P' = P → Level G₀ G F →
      (∀ C ∈ P.parts, F C ∈ P₀.parts) → (∀ v, SubpartitionDenseSet G₀ γ P₀ (F {v})) →
      ∀ C ∈ P.parts, SubpartitionDenseSet G₀ γ P₀ (F C) := by
  induction h with
  | done _ hdone =>
    intro F P₀ hP _ _ hF' C hC
    subst hP
    obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.1 (eq_bot_of_card_parts hdone ▸ hC)
    exact hF' v
  | @aggregate V _ _ G P P₁ R Q h _ hR hQ ih =>
    intro F P₀ hP hF hP₀ hF' C hC
    obtain ⟨rfl, hQP⟩ := stable_aggregate h hR.le hQ hP
    have hpart : ∀ 𝒞 ∈ (maintain R P₁).parts, flat 𝒞 ∈ P₁.parts := fun 𝒞 h𝒞 => by
      have := mem_parts_flatten.2 ⟨𝒞, h𝒞, rfl⟩
      rwa [flatten_maintain hR.le] at this
    -- the nodes of the next level cannot be separated from their communities
    have hopt : NodeOptimal (G.aggregate R) γ (maintain R P₁) := by
      subst hQP
      exact (hQ.stable rfl).1.nodeOptimal
    have hnode : ∀ A : R.parts, SubpartitionDenseSet G₀ γ P₀ (F (flat {A})) := fun A => by
      obtain ⟨D, hD, hAD, hg⟩ := hR.exists_grown A.1 A.2
      have hA : flat {A} = A.1 := by simp [flat]
      rw [hA]
      refine (hg.subpartitionDenseSet hF hF' (hP₀ D hD) ?_).2
      have := hopt A ∅ (mem_insert_self _ _)
      rw [G.delta_aggregate, flatten_maintain hR.le, hA, flat_empty, G.delta_empty γ hD hAD] at this
      linarith
    obtain ⟨𝒞, h𝒞, rfl⟩ := mem_parts_flatten.1 (show C ∈ (flatten R Q).parts from hP ▸ hC)
    exact ih hQP (hF.aggregate R) (fun 𝒟 h𝒟 => hP₀ _ (hpart 𝒟 h𝒟)) hnode 𝒞 (hQP ▸ h𝒞)

end Level

/-- **Theorem 6** (`thm:subpartition_gamma_density`): a stable partition of the Leiden algorithm is
subpartition `γ`-dense. -/
theorem theorem6 {P : Partition V} (h : LeidenIteration γ G P P) :
    ∀ C ∈ P.parts, SubpartitionDenseSet G γ P C :=
  h.subpartitionDenseSet rfl (.refl G) (fun _ hC => hC) fun v =>
    .single v ((h.stable rfl).1.nodeOptimal v ∅ (mem_insert_self _ _))

/-- **Theorem 7** (`thm:node_optimality`): a stable partition of the Leiden algorithm is node
optimal. -/
theorem theorem7 {P : Partition V} (h : LeidenIteration γ G P P) :
    NodeOptimal G γ P :=
  (h.stable rfl).1.nodeOptimal

end Leiden

end
