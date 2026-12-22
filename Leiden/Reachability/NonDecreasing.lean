module

public import Leiden.Guarantees.MoveNodesFast

/-! # Non-decreasing move sequences (Appendix C.1)

From the partition into single nodes, any partition can be reached by a move sequence
(`exists_moveSequence`), and an optimal one by a non-decreasing move sequence of length `n - |P*|`
(Theorem 1, `theorem1`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- **Every partition can be reached** (`reach-any`) from the partition into single nodes when all
moves are allowed. -/
theorem exists_moveSequence (P : Partition V) :
    ∃ (X : ℕ → Partition V) (τ : ℕ), X 0 = ⊥ ∧ X τ = P ∧ IsMoveSequence X τ := by
  sorry

/-- **Theorem 1** (`thm:optimal_seq`): for an optimal partition `P*` there is a non-decreasing move
sequence of `n - |P*|` moves from the partition into single nodes to `P*`. -/
theorem theorem1 {Pstar : Partition V} (h : IsOptimal G γ Pstar) :
    ∃ X : ℕ → Partition V, X 0 = ⊥ ∧ X (Fintype.card V - #Pstar.parts) = Pstar ∧
      IsMoveSequence X (Fintype.card V - #Pstar.parts) ∧
      ∀ t < Fintype.card V - #Pstar.parts, G.quality γ (X t) ≤ G.quality γ (X (t + 1)) := by
  sorry

end Leiden

end
