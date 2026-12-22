module

public import Leiden.Guarantees.Asymptotic

/-! # The guarantees that fail

Small unweighted graphs that separate the properties of Appendix D from one another, and the
guarantees of one phase or iteration of the Leiden algorithm from the later ones. -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

/-- The path 0, 1, 2. -/
abbrev path3 : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}

/-- The path 3, 0, 2, 1. -/
abbrev path4 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 3), s(0, 2), s(1, 2)}

/-- The triangle 0, 2, 3 with the edge from 0 to 1. -/
abbrev paw : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(2, 3)}

/-- **A connected community need not be `γ`-connected** (`connected-not-gamma`): the path of three
nodes for `γ = 3/5`. -/
theorem connected_not_connectedSet [DecidableRel path3.Adj] :
    IsConnected (unweighted path3) univ ∧ ¬ ConnectedSet (unweighted path3) (3 / 5) univ := by
  sorry

/-- **Subpartition `γ`-density does not imply node optimality** (`subpartition-not-node`): in the
partition `{0, 1}, {2, 3}` of the triangle 0, 2, 3 with the edge from 0 to 1, node 0 should move, for
`γ = 1/2`. -/
theorem subpartitionDense_not_nodeOptimal [DecidableRel paw.Adj] : ∃ P : Partition (Fin 4),
    (∀ C ∈ P.parts, SubpartitionDenseSet (unweighted paw) (1 / 2) P C) ∧
      ¬ NodeOptimal (unweighted paw) (1 / 2) P := by
  sorry

/-- **`MoveNodesFast` need not return a node optimal partition** (`fast-not-optimal`), even from
single nodes: the path 3, 0, 2, 1 for `γ = 1/3`. -/
theorem moveNodesFast_not_nodeOptimal [DecidableRel path4.Adj] : ∃ P : Partition (Fin 4),
    MoveNodesFast (unweighted path4) (1 / 3) ⊥ P ∧ ¬ NodeOptimal (unweighted path4) (1 / 3) P := by
  sorry

/-- **After a stable iteration, the Leiden algorithm may still improve the partition**
(`stable-improvable`): on the path 3, 0, 2, 1 for `γ = 1/3`, an iteration may keep the partition into
one community, and may also improve it. -/
theorem stable_improvable [DecidableRel path4.Adj] : ∃ P P' : Partition (Fin 4),
    LeidenIteration (1 / 3) (unweighted path4) P P ∧
      LeidenIteration (1 / 3) (unweighted path4) P P' ∧ P' ≠ P := by
  sorry

end Leiden

end
