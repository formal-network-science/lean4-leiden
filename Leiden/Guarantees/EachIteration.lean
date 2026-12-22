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

/-- **Theorem 4** (`thm:gamma_separation`): each iteration of the Leiden algorithm returns a
`γ`-separated partition. -/
theorem theorem4 (hγ : 0 < γ) {P P' : Partition V} (h : LeidenIteration γ G P P') :
    Separated G γ P' := by
  sorry

/-- **Theorem 5** (`thm:gamma_connectedness`): each iteration of the Leiden algorithm returns a
`γ`-connected partition. -/
theorem theorem5 {P P' : Partition V} (h : LeidenIteration γ G P P') :
    ∀ C ∈ P'.parts, ConnectedSet G γ C := by
  sorry

/-- **The communities found by the Leiden algorithm are connected** (`leiden-connected`), whatever the
partition it starts from. -/
theorem leiden_isConnected (hpos : ∀ v, 0 < G.size v) (hγ : 0 < γ) {P P' : Partition V}
    (h : LeidenIteration γ G P P') : ∀ C ∈ P'.parts, IsConnected G C := by
  sorry

end Leiden

end
