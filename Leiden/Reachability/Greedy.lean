module

public import Leiden.Guarantees.Properties
public import Leiden.Reachability.NonDecreasing

/-! # Greedy move sequences (Appendix C.2)

A greedy move sequence is non-decreasing (`IsGreedySequence.quality_le`), but for some graphs none
reaches the optimal partition: in the graph of Fig. C.1, nodes 0 and 1 are always joined to each
other (`greedy_example`). A smaller example does the same for modularity (`greedy_modularity`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- **A greedy move sequence is non-decreasing** (`greedy-non-decreasing`). -/
theorem IsGreedySequence.quality_le {X : ℕ → Partition V} {τ : ℕ} (h : IsGreedySequence G γ X τ) :
    ∀ t < τ, G.quality γ (X t) ≤ G.quality γ (X (t + 1)) := by
  sorry

/-- A greedy move sequence is a move sequence. -/
theorem IsGreedySequence.isMoveSequence {X : ℕ → Partition V} {τ : ℕ}
    (h : IsGreedySequence G γ X τ) : IsMoveSequence X τ := by
  sorry

theorem quality_greedyPartition : greedyGraph.quality 1 greedyPartition = 14 := by
  sorry

theorem quality_greedyOptimum : greedyGraph.quality 1 greedyOptimum = 15 := by
  sorry

/-- The partition of Fig. C.1(b) is the only optimal one. -/
theorem isOptimal_iff_greedyOptimum {P : Partition (Fin 8)} :
    IsOptimal greedyGraph 1 P ↔ P = greedyOptimum := by
  sorry

/-- In a greedy move sequence from single nodes, nodes 0 and 1 are only ever joined to each other. -/
theorem greedy_part {X : ℕ → Partition (Fin 8)} {τ : ℕ} (h0 : X 0 = ⊥)
    (h : IsGreedySequence greedyGraph 1 X τ) :
    (X τ).part 0 ⊆ {0, 1} ∧ (X τ).part 1 ⊆ {0, 1} := by
  sorry

/-- **An optimal partition that no greedy move sequence reaches** (`greedy-unreachable`): from single
nodes, a greedy move sequence that cannot be continued with a gain ends in the partition of
Fig. C.1(a), of quality 14, and none reaches the optimal partition of Fig. C.1(b), of quality 15. -/
theorem greedy_example : IsOptimal greedyGraph 1 greedyOptimum ∧
    ∀ (X : ℕ → Partition (Fin 8)) (τ : ℕ), X 0 = ⊥ → IsGreedySequence greedyGraph 1 X τ →
      X τ ≠ greedyOptimum ∧ (NodeOptimal greedyGraph 1 (X τ) → X τ = greedyPartition) := by
  sorry

/-- **A subset optimal partition need not be optimal** (`subset-optimal-not-optimal`): the partition
of Fig. C.1(a). -/
theorem subsetOptimal_not_isOptimal :
    SubsetOptimal greedyGraph 1 greedyPartition ∧ ¬ IsOptimal greedyGraph 1 greedyPartition := by
  sorry

/-- **An optimal partition for modularity that no greedy move sequence reaches**
(`greedy-modularity`), with the usual resolution `γ = 1`. -/
theorem greedy_modularity : ∃ (w : Sym2 (Fin 4) → ℝ) (hw : ∀ e, 0 ≤ w e), 0 < totalWeight w ∧
    ∃ Pstar, IsOptimal (modularity w hw) (1 / (2 * totalWeight w)) Pstar ∧
      ∀ (X : ℕ → Partition (Fin 4)) (τ : ℕ), X 0 = ⊥ →
        IsGreedySequence (modularity w hw) (1 / (2 * totalWeight w)) X τ →
        ¬ IsOptimal (modularity w hw) (1 / (2 * totalWeight w)) (X τ) := by
  sorry

end Leiden

end
