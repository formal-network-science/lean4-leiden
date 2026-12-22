module

public import Leiden.Probability.Termination

/-! # Convergence of the iterated Leiden algorithm

The partitions of the successive iterations are a Markov chain, with the probabilities `leidenLaw`
of one iteration (`IsLeidenProcess`). Almost surely it is constant from some iteration on, and the
final partition is subset optimal (`leiden_converges`). -/

@[expose] public section

open Finset ENNReal

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

variable {θ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- The iterated Leiden algorithm exists as a process. -/
theorem exists_isLeidenProcess (G : Graph V) (γ θ : ℝ) (P₀ : Partition V) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure μ) (X : ℕ → Ω → Partition V),
      IsLeidenProcess G γ θ P₀ μ X := by
  sorry

/-- **The iterated Leiden algorithm converges to a subset optimal partition** (`leiden-converges`),
almost surely, from any partition. -/
theorem leiden_converges {P₀ : Partition V} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {X : ℕ → Ω → Partition V}
    (h : IsLeidenProcess G γ θ P₀ μ X) :
    ∀ᵐ ω ∂μ, ∃ τ, (∀ t ≥ τ, X t ω = X τ ω) ∧ SubsetOptimal G γ (X τ ω) := by
  sorry

end Leiden

end
