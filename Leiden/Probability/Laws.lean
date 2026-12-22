module

public import Leiden.Guarantees.Asymptotic

/-! # The probabilities of the outputs

The relations of `Leiden.Defs` are the supports of the laws: a partition is a possible output of an
iteration of the Leiden algorithm if and only if its probability is not `0`
(`leidenLaw_ne_zero_iff`). -/

@[expose] public section

open Finset ENNReal

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

variable {θ : ℝ}

/-- **The larger the increase of the quality, the more likely the merger** (`merge-likely`). -/
theorem mergeWeight_lt (hθ : 0 < θ) {P : Partition V} {v : V} {C D : Finset V}
    (hC : 0 ≤ G.delta γ P {v} C) (h : G.delta γ P {v} C < G.delta γ P {v} D) :
    mergeWeight G γ θ P v C < mergeWeight G γ θ P v D := by
  sorry

theorem moveNodesFastLaw_ne_zero_iff {P P' : Partition V} :
    moveNodesFastLaw G γ P P' ≠ 0 ↔ MoveNodesFast G γ P P' := by
  sorry

theorem refinePartitionLaw_ne_zero_iff {P P' : Partition V} :
    refinePartitionLaw G γ θ P P' ≠ 0 ↔ RefinePartition G γ P P' := by
  sorry

theorem sum_moveNodesFastLaw (P : Partition V) : ∑ P', moveNodesFastLaw G γ P P' = 1 := by
  sorry

theorem sum_refinePartitionLaw (P : Partition V) : ∑ P', refinePartitionLaw G γ θ P P' = 1 := by
  sorry

/-- **The possible outputs are those of positive probability** (`law-support`). -/
theorem leidenLaw_ne_zero_iff {P P' : Partition V} :
    leidenLaw G γ θ P P' ≠ 0 ↔ LeidenIteration γ G P P' := by
  sorry

end Leiden

end
