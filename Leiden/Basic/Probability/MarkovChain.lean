module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Markov chains on a countable state space

A process `X` on a countable state space is a Markov chain with the transition probabilities `K`
when the probability of a path of length `t + 1` is that of its first `t` steps times the
probability of the last one. Such a process exists for all transition probabilities and any starting
state (`exists_markovChain`). Almost surely, every step it makes has a positive probability
(`ae_transition_ne_zero`), and it does not stay forever in a state that it leaves with positive
probability (`ae_not_eventually_eq`). -/

public section

open MeasureTheory Set
open scoped ENNReal

universe u

namespace ProbabilityTheory

variable {S : Type u} [Countable S]

/-- The chain driven by independent choices `ω (t, x)` of the successor of each state `x` at each
time `t`. -/
private def drivenChain (x₀ : S) : ℕ → (ℕ × S → S) → S
  | 0, _ => x₀
  | t + 1, ω => ω (t, drivenChain x₀ t ω)

omit [Countable S] in
private theorem drivenChain_eq_iff {x₀ : S} {p : ℕ → S} (h0 : x₀ = p 0) (t : ℕ) (ω : ℕ × S → S) :
    (∀ s ≤ t, drivenChain x₀ s ω = p s) ↔ ∀ s < t, ω (s, p s) = p (s + 1) := by
  induction t with
  | zero => simp [drivenChain, h0]
  | succ t ih =>
    have h1 : (∀ s ≤ t + 1, drivenChain x₀ s ω = p s) ↔
        (∀ s ≤ t, drivenChain x₀ s ω = p s) ∧ drivenChain x₀ (t + 1) ω = p (t + 1) :=
      ⟨fun h => ⟨fun s hs => h s (by lia), h _ le_rfl⟩, fun h s hs => by
        rcases hs.lt_or_eq with hs | rfl
        · exact h.1 s (by lia)
        · exact h.2⟩
    have h2 : (∀ s < t + 1, ω (s, p s) = p (s + 1)) ↔
        (∀ s < t, ω (s, p s) = p (s + 1)) ∧ ω (t, p t) = p (t + 1) :=
      ⟨fun h => ⟨fun s hs => h s (by lia), h _ (by lia)⟩, fun h s hs => by
        rcases (Nat.lt_succ_iff.1 hs).lt_or_eq with hs | rfl
        · exact h.1 s hs
        · exact h.2⟩
    rw [h1, h2, ← ih]
    refine and_congr_right fun h => ?_
    rw [drivenChain, h t le_rfl]

/-- **A Markov chain with given transition probabilities exists.** -/
theorem exists_markovChain (K : S → PMF S) (x₀ : S) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → S), (∀ t x, MeasurableSet {ω | X t ω = x}) ∧ (∀ ω, X 0 ω = x₀) ∧
        ∀ (t : ℕ) (p : ℕ → S), μ {ω | ∀ s ≤ t + 1, X s ω = p s} =
          μ {ω | ∀ s ≤ t, X s ω = p s} * K (p t) (p (t + 1)) := by
  classical
  let : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ => trivial⟩
  let ν : ℕ × S → Measure S := fun i => (K i.2).toMeasure
  have hpath : ∀ (t : ℕ) (p : ℕ → S), x₀ = p 0 →
      Measure.infinitePi ν {ω | ∀ s ≤ t, drivenChain x₀ s ω = p s} =
        ∏ s ∈ Finset.range t, K (p s) (p (s + 1)) := fun t p h0 => by
    have h : {ω | ∀ s ≤ t, drivenChain x₀ s ω = p s} =
        Set.pi ((Finset.range t).image fun s => (s, p s)) fun i => {p (i.1 + 1)} := by
      ext ω
      simp [drivenChain_eq_iff h0]
    rw [h, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete,
      Finset.prod_image fun a _ b _ hab => (Prod.mk.inj hab).1]
    exact Finset.prod_congr rfl fun s _ => PMF.toMeasure_apply_singleton _ _ .of_discrete
  refine ⟨ℕ × S → S, inferInstance, Measure.infinitePi ν, inferInstance, drivenChain x₀, ?_,
    fun _ => rfl, fun t p => ?_⟩
  · intro t
    induction t with
    | zero => exact fun x => by simp only [drivenChain, MeasurableSet.const]
    | succ t ih =>
      intro x
      have h : {ω | drivenChain x₀ (t + 1) ω = x} =
          ⋃ y, {ω | drivenChain x₀ t ω = y} ∩ {ω | ω (t, y) = x} := by
        ext ω
        simp [drivenChain]
      rw [h]
      exact .iUnion fun y => (ih y).inter
        (measurableSet_eq_fun (measurable_pi_apply (t, y)) measurable_const)
  · by_cases h0 : x₀ = p 0
    · rw [hpath _ p h0, hpath _ p h0, Finset.prod_range_succ]
    · have h : ∀ t, {ω : ℕ × S → S | ∀ s ≤ t, drivenChain x₀ s ω = p s} = ∅ := fun t =>
        eq_empty_of_forall_notMem fun ω hω => h0 (hω 0 (Nat.zero_le t))
      rw [h, h, measure_empty, zero_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → S} {K : S → S → ℝ≥0∞}

/-- Almost surely, every step of a Markov chain has a positive probability. -/
theorem ae_transition_ne_zero (h : ∀ (t : ℕ) (p : ℕ → S), μ {ω | ∀ s ≤ t + 1, X s ω = p s} =
      μ {ω | ∀ s ≤ t, X s ω = p s} * K (p t) (p (t + 1))) :
    ∀ᵐ ω ∂μ, ∀ t, K (X t ω) (X (t + 1) ω) ≠ 0 := by
  rw [ae_all_iff]
  intro t
  -- the union, over the paths of length `t + 1` with a last step of probability `0`
  let path : (Fin (t + 2) → S) → ℕ → S := fun q s => q (Fin.ofNat (t + 2) s)
  have hnull : μ (⋃ q ∈ {q | K (path q t) (path q (t + 1)) = 0},
      {ω | ∀ s ≤ t + 1, X s ω = path q s}) = 0 :=
    (measure_biUnion_null_iff (to_countable _)).2 fun q hq => by
      rw [h, show K _ _ = 0 from hq, mul_zero]
  refine measure_mono_null (fun ω hω => ?_) hnull
  have hω : K (X t ω) (X (t + 1) ω) = 0 := by simpa using hω
  have hpath : ∀ s ≤ t + 1, path (fun i => X i ω) s = X s ω := fun s hs => by
    simp [path, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hs)]
  simp only [mem_iUnion, mem_ofPred_eq]
  exact ⟨fun i => X i ω, by rwa [hpath t (by lia), hpath (t + 1) le_rfl],
    fun s hs => (hpath s hs).symm⟩

/-- Almost surely, a Markov chain does not stay forever in a state `x` that it leaves with positive
probability. -/
theorem ae_not_eventually_eq [IsProbabilityMeasure μ]
    (h : ∀ (t : ℕ) (p : ℕ → S), μ {ω | ∀ s ≤ t + 1, X s ω = p s} =
      μ {ω | ∀ s ≤ t, X s ω = p s} * K (p t) (p (t + 1))) {x : S} (hx : K x x < 1) :
    ∀ᵐ ω ∂μ, ∀ τ, ¬ ∀ t ≥ τ, X t ω = x := by
  rw [ae_all_iff]
  intro τ
  -- the paths that are `q` before the time `τ` and `x` from then on
  let path : (Fin τ → S) → ℕ → S := fun q s => if h : s < τ then q ⟨s, h⟩ else x
  have hstay : ∀ q n, μ {ω | ∀ s ≤ τ + n, X s ω = path q s} ≤ K x x ^ n := fun q n => by
    induction n with
    | zero => simpa using prob_le_one
    | succ n ih =>
      have h1 : ∀ m, path q (τ + m) = x := fun m => by simp [path]
      rw [← add_assoc, h, h1, add_assoc, h1, pow_succ]
      gcongr
  have hnull : μ (⋃ q, {ω | ∀ s, X s ω = path q s}) = 0 := measure_iUnion_null fun q =>
    le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hx) fun n =>
      (measure_mono (ofPred_subset_ofPred.2 fun ω hω s _ => hω s)).trans (hstay q n)) zero_le
  refine measure_mono_null (fun ω hω => ?_) hnull
  have hω : ∀ t ≥ τ, X t ω = x := by simpa using hω
  refine mem_iUnion.2 ⟨fun i => X i ω, fun s => ?_⟩
  by_cases hs : s < τ
  · simp [path, hs]
  · simp [path, hs, hω s (by lia)]

end ProbabilityTheory
