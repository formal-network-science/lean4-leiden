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
  sorry

/-- **Theorem 6** (`thm:subpartition_gamma_density`): a stable partition of the Leiden algorithm is
subpartition `γ`-dense. -/
theorem theorem6 {P : Partition V} (h : LeidenIteration γ G P P) :
    ∀ C ∈ P.parts, SubpartitionDenseSet G γ P C := by
  sorry

/-- **Theorem 7** (`thm:node_optimality`): a stable partition of the Leiden algorithm is node
optimal. -/
theorem theorem7 {P : Partition V} (h : LeidenIteration γ G P P) :
    NodeOptimal G γ P := by
  sorry

end Leiden

end
