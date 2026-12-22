module

public import Leiden.Guarantees.Properties

/-! # The function `MoveNodesFast`

Every evaluation of a node keeps the partition or strictly increases the quality; the queue always
empties (`exists_moveNodesFast`); at any point a node that is disconnected from the rest of its
community is in the queue (Lemma 2, `lemma2`); and no two single nodes of the final
partition can be merged with a gain (Lemma 3, `lemma3`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

theorem mem_orders {α : Type*} [DecidableEq α] {S : Finset α} {l : List α} :
    l ∈ orders S ↔ l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ S := by
  sorry

theorem orders_nonempty {α : Type*} [DecidableEq α] (S : Finset α) : (orders S).Nonempty := by
  sorry

theorem mem_bestCommunities {P : Partition V} {v : V} {C : Finset V} :
    C ∈ bestCommunities G γ P v ↔ C ∈ insert ∅ P.parts ∧
      ∀ D ∈ insert ∅ P.parts, G.delta γ P {v} D ≤ G.delta γ P {v} C := by
  simp [bestCommunities]

theorem bestCommunities_nonempty (P : Partition V) (v : V) : (bestCommunities G γ P v).Nonempty := by
  sorry

/-- An evaluation of a node keeps the partition or strictly increases the quality. -/
theorem FastStep.eq_or_lt {s t : Partition V × List V} (h : FastStep G γ s t) :
    t.1 = s.1 ∨ G.quality γ s.1 < G.quality γ t.1 := by
  sorry

/-- `MoveNodesFast` keeps the partition or strictly increases the quality. -/
theorem MoveNodesFast.eq_or_lt {P P' : Partition V} (h : MoveNodesFast G γ P P') :
    P' = P ∨ G.quality γ P < G.quality γ P' := by
  sorry

/-- The queue of `MoveNodesFast` empties, whatever the choices. -/
theorem exists_moveNodesFast (G : Graph V) (γ : ℝ) (P : Partition V) :
    ∃ P', MoveNodesFast G γ P P' := by
  sorry

/-- When `MoveNodesFast` keeps the partition, all nodes have been evaluated without a gain. -/
theorem MoveNodesFast.nodeOptimal {P : Partition V} (h : MoveNodesFast G γ P P) :
    NodeOptimal G γ P := by
  sorry

/-- `MoveNodesFast` keeps a node optimal partition. -/
theorem NodeOptimal.eq_of_moveNodesFast {P P' : Partition V} (h : NodeOptimal G γ P)
    (h' : MoveNodesFast G γ P P') : P' = P := by
  sorry

/-- **The first visit to all nodes is the same as in the Louvain algorithm** (`fast-first-visit`):
the first evaluations of `MoveNodesFast`, one for each node, are a round of `MoveNodes`. -/
theorem visit_moveStep_iff {P P' : Partition V} {l : List V} (hl : l ∈ orders univ) :
    visit (MoveStep G γ) l P P' ↔
      ∃ Q, visit (fun _ : V => FastStep G γ) l (P, l) (P', Q) := by
  sorry

/-- The invariant behind Lemma 2, for nodes of any size: at any point of `MoveNodesFast`, a node `v`
is in the queue, or the rest of its community has size `0`, or `v` has an edge to it, or `v` has
size `0`. -/
theorem queue_invariant (hγ : 0 < γ) {P P' : Partition V} {l Q : List V} (hl : l ∈ orders univ)
    (h : Relation.ReflTransGen (FastStep G γ) (P, l) (P', Q)) (v : V) :
    v ∈ Q ∨ G.setSize (P'.part v \ {v}) = 0 ∨ 0 < G.edges {v} (P'.part v \ {v}) ∨ G.size v = 0 := by
  sorry

/-- **Lemma 2** (`lem:move_nodes_fast1`): at any point of `MoveNodesFast`, a node `v` is in the queue,
or is alone in its community, or has an edge to the rest of its community. -/
theorem lemma2 (hpos : ∀ v, 0 < G.size v) (hγ : 0 < γ) {P P' : Partition V}
    {l Q : List V} (hl : l ∈ orders univ)
    (h : Relation.ReflTransGen (FastStep G γ) (P, l) (P', Q)) (v : V) :
    v ∈ Q ∨ #(P'.part v) = 1 ∨ 0 < G.edges {v} (P'.part v \ {v}) := by
  sorry

/-- **Lemma 3** (`lem:move_nodes_fast2`): in the partition returned by `MoveNodesFast`, two communities
of one node each cannot be merged with a gain. -/
theorem lemma3 (hγ : 0 < γ) {P P' : Partition V} (h : MoveNodesFast G γ P P')
    {C D : Finset V} (hC : C ∈ P'.parts) (hD : D ∈ P'.parts) (hC1 : #C = 1) (hD1 : #D = 1) :
    G.delta γ P' C D = G.delta γ P' D C ∧ G.delta γ P' C D ≤ 0 := by
  sorry

end Leiden

end
