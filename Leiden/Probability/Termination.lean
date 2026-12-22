module

public import Leiden.Probability.Laws

/-! # An iteration of the Leiden algorithm stops with probability one

The refined partition may consist of single nodes, and the aggregate graph is then the graph itself,
so an iteration has runs that never stop. They have probability `0` (`sum_leidenLaw`). -/

@[expose] public section

open Finset ENNReal

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

variable {θ : ℝ}

/-- **An iteration of the Leiden algorithm stops with probability one** (`leiden-stops`): the
probabilities of its outputs add up to `1`. -/
theorem sum_leidenLaw (G : Graph V) (γ θ : ℝ) (P : Partition V) :
    ∑ P', leidenLaw G γ θ P P' = 1 := by
  sorry

end Leiden

end
