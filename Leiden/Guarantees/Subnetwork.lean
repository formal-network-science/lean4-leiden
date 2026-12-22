module

public import Leiden.Guarantees.EachIteration

/-! # Splitting a community with the Leiden algorithm (Section IV.A)

When the Leiden algorithm runs on the subnetwork of a community and finds subcommunities, splitting
the community does not decrease the quality (`Separated.quality_le`), and it may leave it unchanged
(`split_tie`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- **Splitting a community into the subcommunities that the Leiden algorithm finds does not decrease
the quality** (`split-gain`): a `γ`-separated partition is at least as good as the one into a single
community. -/
theorem Separated.quality_le {P P₁ : Partition V} (h : Separated G γ P) (h₁ : #P₁.parts = 1) :
    G.quality γ P₁ ≤ G.quality γ P := by
  sorry

/-- **The split may leave the quality unchanged** (`split-tie`): for two nodes joined by an edge and
`γ = 1`, the Leiden algorithm returns two communities, as good as one. -/
theorem split_tie [DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj] :
    LeidenIteration 1 (unweighted (⊤ : SimpleGraph (Fin 2))) ⊥ ⊥ ∧
      ∀ P : Partition (Fin 2), (unweighted (⊤ : SimpleGraph (Fin 2))).quality 1 P =
        (unweighted (⊤ : SimpleGraph (Fin 2))).quality 1 ⊥ := by
  sorry

end Leiden

end
