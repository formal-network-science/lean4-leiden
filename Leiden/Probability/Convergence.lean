module

public import Leiden.Basic.Probability.MarkovChain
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
  obtain ⟨Ω, m, μ, hμ, X, h1, h2, h3⟩ := ProbabilityTheory.exists_markovChain
    (fun P => PMF.ofFintype (leidenLaw G γ θ P) (sum_leidenLaw G γ θ P)) P₀
  exact ⟨Ω, m, μ, hμ, X, h1, h2, h3⟩

/-- From a partition that is not subset optimal, an iteration changes the partition with positive
probability. -/
theorem leidenLaw_self_lt_one {P : Partition V} (h : ¬ SubsetOptimal G γ P) :
    leidenLaw G γ θ P P < 1 := by
  -- by Theorem 11, some sequence of iterations leaves `P`; consider the first one that does
  obtain ⟨P', hP', hne⟩ : ∃ P', LeidenIteration γ G P P' ∧ P' ≠ P := by
    by_contra! hstay
    refine h (theorem11.1 fun X h0 hX t => ?_)
    induction t with
    | zero => exact h0
    | succ t ih => exact hstay _ (ih ▸ hX t)
  exact lt_one_of_sum_eq_one (sum_leidenLaw G γ θ P) hne (leidenLaw_ne_zero_iff.2 hP')

/-- **The iterated Leiden algorithm converges to a subset optimal partition** (`leiden-converges`),
almost surely, from any partition. -/
theorem leiden_converges {P₀ : Partition V} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {X : ℕ → Ω → Partition V}
    (h : IsLeidenProcess G γ θ P₀ μ X) :
    ∀ᵐ ω ∂μ, ∃ τ, (∀ t ≥ τ, X t ω = X τ ω) ∧ SubsetOptimal G γ (X τ ω) := by
  have hleave : ∀ᵐ ω ∂μ, ∀ P : Partition V, ¬ SubsetOptimal G γ P → ∀ τ, ¬ ∀ t ≥ τ, X t ω = P := by
    refine MeasureTheory.ae_all_iff.2 fun P => ?_
    by_cases hP : SubsetOptimal G γ P
    · exact .of_forall fun _ h' => absurd hP h'
    · filter_upwards [ProbabilityTheory.ae_not_eventually_eq h.succ (leidenLaw_self_lt_one hP)]
        with ω hω _ using hω
  filter_upwards [ProbabilityTheory.ae_transition_ne_zero h.succ, hleave] with ω hstep hleave
  obtain ⟨τ, hτ⟩ := lemma8 fun t => leidenLaw_ne_zero_iff.1 (hstep t)
  exact ⟨τ, hτ, by_contra fun hP => hleave _ hP τ hτ⟩

end Leiden

end
