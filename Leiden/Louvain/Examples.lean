module

public import Leiden.Louvain.Guarantees

/-! # Disconnected and badly connected communities of the Louvain algorithm (Appendix B)

The graph of Appendix B, with an extra edge of weight `δ` between nodes 2 and 5 (`δ = 0` in the
paper), and the partition that the Louvain algorithm finds from single nodes: nodes 1 to 6 are a
community, disconnected for `δ = 0` (`louvain_disconnected`) and held together by an edge as weak as
one wants otherwise (`louvain_badlyConnected`). The partition is stable, so the Louvain algorithm
never repairs it (`louvain_guarantees_fail`). The same happens in an unweighted graph
(`louvain_unweighted`), for modularity (`louvain_modularity`), and in the second iteration after a
first one that returned connected communities (`louvain_iterated`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

theorem mem_examplePartition : {1, 2, 3, 4, 5, 6} ∈ examplePartition.parts := by
  sorry

/-- **The benefits computed in Appendix B** (`example-benefits`). In order: node 4 joining nodes 0
and 1, and joining node 5; node 6 joining nodes 0 to 5; node 0 joining nodes 7 to 11, and staying
with nodes 1 to 6; node 1 joining nodes 0, 7, …, 11, and staying with nodes 2 to 6; node 2 staying
with nodes 1, 3, …, 6. -/
theorem example_benefits :
    (exampleGraph 0 le_rfl).excess (1 / 7) {4} {0, 1} = 12 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {4} {5} = 6 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {6} {0, 1, 2, 3, 4, 5} = 1 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {0} {7, 8, 9, 10, 11} = 30 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {0} {1, 2, 3, 4, 5, 6} = 22 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {1} {0, 7, 8, 9, 10, 11} = 8 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {1} {2, 3, 4, 5, 6} = 9 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {2} {1, 3, 4, 5, 6} = 2 / 7 := by
  sorry

/-- **The Louvain algorithm finds the partition of the example** (`example-louvain`) from single
nodes, for every weight `δ ≤ 1/2` of the edge between nodes 2 and 5. The nodes are visited in the
order 1, 4, 2, 3, 5, 6, …, 11, 0. -/
theorem example_louvain {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    LouvainIteration (1 / 7) (exampleGraph δ hδ) ⊥ examplePartition := by
  sorry

/-- The partition of the example is node optimal. -/
theorem example_nodeOptimal {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    NodeOptimal (exampleGraph δ hδ) (1 / 7) examplePartition := by
  sorry

/-- For `δ = 0`, nodes 1 to 6 are disconnected. -/
theorem example_not_isConnected : ¬ IsConnected (exampleGraph 0 le_rfl) {1, 2, 3, 4, 5, 6} := by
  sorry

/-- **The Louvain algorithm may return disconnected communities** (`louvain-disconnected`). -/
theorem louvain_disconnected :
    LouvainIteration (1 / 7) (exampleGraph 0 le_rfl) ⊥ examplePartition ∧
      {1, 2, 3, 4, 5, 6} ∈ examplePartition.parts ∧
      ¬ IsConnected (exampleGraph 0 le_rfl) {1, 2, 3, 4, 5, 6} := by
  sorry

/-- **It would be better to split the community** (`example-split`) into nodes 1 to 3 and nodes
4 to 6. -/
theorem example_split :
    0 < (exampleGraph 0 le_rfl).delta (1 / 7) examplePartition {1, 2, 3} ∅ ∧
      ({4, 5, 6} : Finset (Fin 12)) ∈ (move examplePartition {1, 2, 3} ∅).parts := by
  sorry

/-- **What the Louvain algorithm does not guarantee** (`louvain-guarantees-fail`), the empty cells of
Table 1: the partition of the example is stable, and remains so in all later iterations, but its
communities are not all `γ`-connected, subpartition `γ`-dense, uniformly `γ`-dense or subset
optimal. -/
theorem louvain_guarantees_fail :
    LouvainIteration (1 / 7) (exampleGraph 0 le_rfl) examplePartition examplePartition ∧
      (∀ X : ℕ → Partition (Fin 12), X 0 = examplePartition →
        (∀ t, LouvainIteration (1 / 7) (exampleGraph 0 le_rfl) (X t) (X (t + 1))) →
        ∀ t, X t = examplePartition) ∧
      (¬ ∀ C ∈ examplePartition.parts, ConnectedSet (exampleGraph 0 le_rfl) (1 / 7) C) ∧
      (¬ ∀ C ∈ examplePartition.parts,
        SubpartitionDenseSet (exampleGraph 0 le_rfl) (1 / 7) examplePartition C) ∧
      ¬ UniformlyDense (exampleGraph 0 le_rfl) (1 / 7) examplePartition ∧
      ¬ SubsetOptimal (exampleGraph 0 le_rfl) (1 / 7) examplePartition := by
  sorry

/-- **The Louvain algorithm may return arbitrarily badly connected communities**
(`louvain-badly-connected`): for every `ε > 0` there is a graph for which it returns, from single
nodes, a connected community `C` with a part `S` such that `E(S, C - S) ≤ ε γ ‖S‖ ‖C - S‖`. -/
theorem louvain_badlyConnected {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : Sym2 (Fin 12) → ℝ) (hw : ∀ e, 0 ≤ w e) (P : Partition (Fin 12)),
      LouvainIteration (1 / 7) (cpm w hw) ⊥ P ∧ ∃ C ∈ P.parts, IsConnected (cpm w hw) C ∧
        ∃ S ⊆ C, S.Nonempty ∧ (C \ S).Nonempty ∧ (cpm w hw).edges S (C \ S) ≤
          ε * (1 / 7 * ((cpm w hw).setSize S * (cpm w hw).setSize (C \ S))) := by
  sorry

/-- **Iterating the Louvain algorithm may disconnect communities** (`louvain-iterated`): a first
iteration, from single nodes, returns connected communities, and a second one, which increases the
quality, returns a disconnected community. -/
theorem louvain_iterated : ∃ (w : Sym2 (Fin 13) → ℝ) (hw : ∀ e, 0 ≤ w e) (P₁ P₂ : Partition (Fin 13)),
    LouvainIteration (1 / 7) (cpm w hw) ⊥ P₁ ∧ (∀ C ∈ P₁.parts, IsConnected (cpm w hw) C) ∧
      LouvainIteration (1 / 7) (cpm w hw) P₁ P₂ ∧
      (cpm w hw).quality (1 / 7) P₁ < (cpm w hw).quality (1 / 7) P₂ ∧
      ∃ C ∈ P₂.parts, ¬ IsConnected (cpm w hw) C := by
  sorry

/-- **Disconnected communities in an unweighted graph** (`louvain-unweighted`). -/
theorem louvain_unweighted : ∃ (H : SimpleGraph (Fin 14)) (_ : DecidableRel H.Adj)
    (P : Partition (Fin 14)), LouvainIteration (1 / 8) (unweighted H) ⊥ P ∧
      ∃ C ∈ P.parts, ¬ IsConnected (unweighted H) C := by
  sorry

/-- **Disconnected communities for modularity** (`louvain-modularity`), with the usual resolution
`γ = 1`. -/
theorem louvain_modularity : ∃ (w : Sym2 (Fin 15) → ℝ) (hw : ∀ e, 0 ≤ w e) (P : Partition (Fin 15)),
    0 < totalWeight w ∧ LouvainIteration (1 / (2 * totalWeight w)) (modularity w hw) ⊥ P ∧
      ∃ C ∈ P.parts, ¬ IsConnected (modularity w hw) C := by
  sorry

end Leiden

end
