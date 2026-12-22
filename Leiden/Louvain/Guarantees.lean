module

public import Leiden.Guarantees.StableIteration

/-! # The guarantees of the Louvain algorithm

`MoveNodes` returns a node optimal partition (`MoveNodes.nodeOptimal`), so each iteration of the
Louvain algorithm returns a `γ`-separated partition (`louvain_separated`). A stable partition is node
optimal (`louvain_nodeOptimal`) and stays stable (`louvain_stable`). Aggregation never splits a
community (`LouvainIteration.exists_le`), which is why a disconnected community is not repaired. -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- **`MoveNodes` returns a node optimal partition** (`move-nodes-optimal`). -/
theorem MoveNodes.nodeOptimal {P P' : Partition V} (h : MoveNodes G γ P P') :
    NodeOptimal G γ P' := by
  sorry

theorem MoveNodes.eq_or_lt {P P' : Partition V} (h : MoveNodes G γ P P') :
    P' = P ∨ G.quality γ P < G.quality γ P' := by
  sorry

theorem NodeOptimal.moveNodes_iff {P P' : Partition V} (h : NodeOptimal G γ P) :
    MoveNodes G γ P P' ↔ P' = P := by
  sorry

/-- **Each iteration of the Louvain algorithm returns a `γ`-separated partition**
(`louvain-separated`). -/
theorem louvain_separated {P P' : Partition V} (h : LouvainIteration γ G P P') :
    Separated G γ P' := by
  sorry

/-- An iteration of the Louvain algorithm keeps the partition or strictly increases the quality
(`louvain-strict`). -/
theorem LouvainIteration.eq_or_lt {P P' : Partition V} (h : LouvainIteration γ G P P') :
    P' = P ∨ G.quality γ P < G.quality γ P' := by
  sorry

/-- **A stable partition of the Louvain algorithm is node optimal** (`louvain-node-optimal`). -/
theorem louvain_nodeOptimal {P : Partition V} (h : LouvainIteration γ G P P) :
    NodeOptimal G γ P := by
  sorry

/-- An iteration of the Louvain algorithm from a node optimal and `γ`-separated partition returns
this partition, and no other. -/
theorem louvainIteration_iff_eq {P P' : Partition V} (h : NodeOptimal G γ P)
    (h' : Separated G γ P) : LouvainIteration γ G P P' ↔ P' = P := by
  sorry

/-- If `MoveNodes` returns a `γ`-separated partition, so does the iteration of the Louvain
algorithm. -/
theorem LouvainIteration.of_moveNodes {P P' : Partition V} (h : MoveNodes G γ P P')
    (h' : Separated G γ P') : LouvainIteration γ G P P' := by
  sorry

/-- **After a stable iteration of the Louvain algorithm, all later iterations are stable**
(`louvain-stable`), whatever their choices. -/
theorem louvain_stable {P : Partition V} (h : LouvainIteration γ G P P) {X : ℕ → Partition V}
    (h0 : X 0 = P) (hX : ∀ t, LouvainIteration γ G (X t) (X (t + 1))) : ∀ t, X t = P := by
  sorry

/-- **The Louvain algorithm cannot split a community after the first aggregation**
(`louvain-no-repair`): its result is coarser than the partition of its first local moving phase. -/
theorem LouvainIteration.exists_le {P P' : Partition V} (h : LouvainIteration γ G P P') :
    ∃ P₁, MoveNodes G γ P P₁ ∧ P₁ ≤ P' := by
  sorry

end Leiden

end
