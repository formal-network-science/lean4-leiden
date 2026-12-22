module

public import Leiden.Notation.Quality

/-! # The resolution parameter (Introduction)

Of two optimal partitions, the one for the higher resolution has fewer pairs of nodes together,
counted with their sizes (`resolution_antitone`). The number of communities itself may decrease
(`resolution_card`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- **Higher resolutions separate more pairs** (`resolution-monotone`): if `P₁` is optimal for `γ₁`
and `P₂` for a higher resolution `γ₂`, then `∑_C ‖C‖ (‖C‖ - 1) / 2`, the number of pairs of nodes
that are together when all nodes have size `1`, is at most as large for `P₂` as for `P₁`. -/
theorem resolution_antitone {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂) {P₁ P₂ : Partition V}
    (h₁ : IsOptimal G γ₁ P₁) (h₂ : IsOptimal G γ₂ P₂) :
    ∑ C ∈ P₂.parts, G.setSize C * (G.setSize C - 1) / 2 ≤
      ∑ C ∈ P₁.parts, G.setSize C * (G.setSize C - 1) / 2 := by
  sorry

/-- **A higher resolution may give fewer communities** (`resolution-communities`): a weighted graph
of seven nodes whose only optimal partition has 4 communities for `γ = 19/20` and 3 for
`γ = 21/20`. -/
theorem resolution_card : ∃ (w : Sym2 (Fin 7) → ℝ) (hw : ∀ e, 0 ≤ w e) (P₁ P₂ : Partition (Fin 7)),
    (∀ P, IsOptimal (cpm w hw) (19 / 20) P ↔ P = P₁) ∧ #P₁.parts = 4 ∧
      (∀ P, IsOptimal (cpm w hw) (21 / 20) P ↔ P = P₂) ∧ #P₂.parts = 3 := by
  sorry

end Leiden

end
