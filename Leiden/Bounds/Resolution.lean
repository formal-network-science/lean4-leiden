module

public import Leiden.Notation.Quality
public import Leiden.Reachability.IntegerGains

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
  have key : ∀ (γ : ℝ) (P : Partition V), G.quality γ P = ∑ C ∈ P.parts, G.edges C C -
      γ * ∑ C ∈ P.parts, G.setSize C * (G.setSize C - 1) / 2 := fun γ P => by
    rw [Graph.quality, sum_sub_distrib, mul_sum]
  have h1 := h₁ P₂
  have h2 := h₂ P₁
  rw [key, key] at h1 h2
  exact le_of_mul_le_mul_left (by linarith) (sub_pos.2 hγ)

/-- Twice the weights of the graph of `resolution_card`. -/
private def resolutionWeight (e : Sym2 (Fin 7)) : ℕ :=
  if e ∈ ({s(0, 1), s(0, 4), s(1, 5)} : Finset (Sym2 (Fin 7))) then 4
  else if e ∈ ({s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(2, 6), s(3, 6)} :
    Finset (Sym2 (Fin 7))) then 3
  else if e ∈ ({s(2, 4), s(2, 5), s(3, 4), s(3, 5)} : Finset (Sym2 (Fin 7))) then 1 else 0

private theorem resolutionWeight_nonneg (e : Sym2 (Fin 7)) :
    0 ≤ (resolutionWeight e : ℝ) / 2 := by positivity

/-- The numbers `20 (w(u, v) - 19/20)`. -/
private def resolutionGain₁ : ℕ → ℕ → ℤ := Finpartition.Search.entry
  [[], [21], [11, 11], [11, 11, 11], [21, -19, -9, -9], [-19, 21, -9, -9, -19],
    [-19, -19, 11, 11, -19, -19]]

/-- The numbers `20 (w(u, v) - 21/20)`. -/
private def resolutionGain₂ : ℕ → ℕ → ℤ := Finpartition.Search.entry
  [[], [19], [9, 9], [9, 9, 9], [19, -21, -11, -11], [-21, 19, -11, -11, -21],
    [-21, -21, 9, 9, -21, -21]]

private theorem resolution_hasIntGains {γ : ℝ} {k : ℤ} (hk : 20 * γ = k) {g : ℕ → ℕ → ℤ}
    (hg : ∀ u v : Fin 7, u ≠ v → 10 * (resolutionWeight s(u, v) : ℤ) - k = g u v) :
    (cpm (fun e => (resolutionWeight e : ℝ) / 2) resolutionWeight_nonneg).HasIntGains γ 20
      fun u v => g u v := by
  refine ⟨by norm_num, fun u v h => ?_⟩
  simp only [cpm, ← hg u v h]
  push_cast
  rw [← hk]
  ring

/-- **A higher resolution may give fewer communities** (`resolution-communities`): a weighted graph
of seven nodes whose only optimal partition has 4 communities for `γ = 19/20` and 3 for
`γ = 21/20`. -/
theorem resolution_card : ∃ (w : Sym2 (Fin 7) → ℝ) (hw : ∀ e, 0 ≤ w e) (P₁ P₂ : Partition (Fin 7)),
    (∀ P, IsOptimal (cpm w hw) (19 / 20) P ↔ P = P₁) ∧ #P₁.parts = 4 ∧
      (∀ P, IsOptimal (cpm w hw) (21 / 20) P ↔ P = P₂) ∧ #P₂.parts = 3 := by
  have h1 := resolution_hasIntGains (γ := 19 / 20) (k := 19) (g := resolutionGain₁) (by norm_num)
    (by decide +kernel)
  have h2 := resolution_hasIntGains (γ := 21 / 20) (k := 21) (g := resolutionGain₂) (by norm_num)
    (by decide +kernel)
  refine ⟨_, resolutionWeight_nonneg, partitionBy ![0, 0, 0, 0, 1, 2, 3],
    partitionBy ![0, 1, 2, 2, 0, 1, 2], fun P => ?_, ?_, fun P => ?_, ?_⟩
  · exact h1.isOptimal_iff (c := fun i => [0, 0, 0, 0, 1, 2, 3].getD i 0) (by decide)
      (by decide +kernel)
  · rw [card_parts_partitionBy]; decide
  · exact h2.isOptimal_iff (c := fun i => [0, 1, 2, 2, 0, 1, 2].getD i 0) (by decide)
      (by decide +kernel)
  · rw [card_parts_partitionBy]; decide

end Leiden

end
