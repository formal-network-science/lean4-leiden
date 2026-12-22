module

public import Leiden.Probability.Isomorphism

/-! # An iteration of the Leiden algorithm stops with probability one

The refined partition may consist of single nodes, and the aggregate graph is then a copy of the
graph itself, so an iteration has runs that never stop. They have probability `0` (`sum_leidenLaw`).

The proof is by induction on the number of nodes. When the refined partition does not consist of
single nodes, the aggregate graph has fewer nodes. Otherwise the iteration starts again on a copy of
the graph (`one_sub_sum_leidenLaw_le`), from the same partition or from one of a higher quality.
From each partition, it starts again from the same one with a probability `returnLaw G γ θ P P < 1`
(`returnLaw_self_lt_one`): in a partition that `MoveNodesFast` cannot improve, every community with
several nodes has two nodes that the refinement can merge
(`NodeOptimal.exists_refinePartition_ne_bot`). -/

@[expose] public section

open Finset ENNReal

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

variable {θ : ℝ}

/-! ### Starting again on a copy of the graph -/

/-- The probability that an iteration from `P` moves the nodes to `P₁`, which does not consist of
single nodes, and refines `P₁` into single nodes: it then starts again from `P₁`, on a copy of the
graph. -/
def returnLaw (G : Graph V) (γ θ : ℝ) (P P₁ : Partition V) : ℝ≥0∞ :=
  if P₁ = ⊥ then 0 else moveNodesFastLaw G γ P P₁ * refinePartitionLaw G γ θ P₁ ⊥

theorem returnLaw_ne_zero {P P₁ : Partition V} (h : returnLaw G γ θ P P₁ ≠ 0) :
    P₁ = P ∨ G.quality γ P < G.quality γ P₁ := by
  rw [returnLaw] at h
  split_ifs at h
  · exact absurd rfl h
  · exact (moveNodesFastLaw_ne_zero_iff.1 (left_ne_zero_of_mul h)).eq_or_lt

theorem returnLaw_self_lt_one (P : Partition V) : returnLaw G γ θ P P < 1 := by
  rw [returnLaw]
  split_ifs with hP
  · exact one_pos
  by_cases h : moveNodesFastLaw G γ P P = 0
  · simp [h]
  obtain ⟨R, hR, hne⟩ :=
    (moveNodesFastLaw_ne_zero_iff.1 h).nodeOptimal.exists_refinePartition_ne_bot hP
  have h1 : moveNodesFastLaw G γ P P ≤ 1 :=
    (single_le_sum_of_canonicallyOrdered (mem_univ P)).trans (sum_moveNodesFastLaw P).le
  calc moveNodesFastLaw G γ P P * refinePartitionLaw G γ θ P ⊥
      ≤ 1 * refinePartitionLaw G γ θ P ⊥ := by gcongr
    _ = refinePartitionLaw G γ θ P ⊥ := one_mul _
    _ < 1 := lt_one_of_sum_eq_one (sum_refinePartitionLaw P) hne
      (refinePartitionLaw_ne_zero_iff.2 hR)

theorem Graph.IsIso.returnLaw {W : Type u} [Fintype W] [DecidableEq W] {φ : V ≃ W} {H : Graph W}
    (h : Graph.IsIso φ G H) (P P₁ : Partition V) :
    returnLaw H γ θ (mapPartition φ P) (mapPartition φ P₁) = returnLaw G γ θ P P₁ := by
  have hR := h.refinePartitionLaw (γ := γ) (θ := θ) P₁ ⊥
  rw [mapPartition_bot] at hR
  have hbot : mapPartition φ P₁ = ⊥ ↔ P₁ = ⊥ := by
    rw [← mapPartition_bot φ, Equiv.apply_eq_iff_eq]
  simp only [Leiden.returnLaw, h.moveNodesFastLaw, hR, hbot]

private theorem card_parts_eq_iff {P : Partition V} : #P.parts = Fintype.card V ↔ P = ⊥ :=
  ⟨eq_bot_of_card_parts, fun h => by rw [h, Finpartition.card_bot, card_univ]⟩

/-! ### The total probability of the outputs -/

private theorem sum_leidenLawWithin_succ (n : ℕ) (G : Graph V) (P : Partition V) :
    ∑ P', leidenLawWithin γ θ (n + 1) G P P' = ∑ P₁, moveNodesFastLaw G γ P P₁ *
      if #P₁.parts = Fintype.card V then 1
      else ∑ R, refinePartitionLaw G γ θ P₁ R *
        ∑ Q, leidenLawWithin γ θ n (G.aggregate R) (maintain R P₁) Q := by
  simp only [leidenLawWithin]
  rw [sum_comm]
  refine sum_congr rfl fun P₁ _ => ?_
  rw [← mul_sum]
  congr 1
  split_ifs
  · simp
  · rw [sum_comm]
    refine sum_congr rfl fun R _ => ?_
    rw [← mul_sum, sum_sum_filter_eq]

private theorem sum_leidenLawWithin_le_one (n : ℕ) : ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : Graph V) (P : Partition V), ∑ P', leidenLawWithin γ θ n G P P' ≤ 1 := by
  induction n with
  | zero => simp [leidenLawWithin]
  | succ n ih =>
    intro V _ _ G P
    rw [sum_leidenLawWithin_succ]
    refine (sum_le_sum fun P₁ _ => mul_le_of_le_one_right' ?_).trans (sum_moveNodesFastLaw P).le
    split_ifs
    · rfl
    · exact (sum_le_sum fun R _ => mul_le_of_le_one_right' (ih _ _)).trans
        (sum_refinePartitionLaw P₁).le

private theorem sum_leidenLaw_eq_iSup (G : Graph V) (γ θ : ℝ) (P : Partition V) :
    ∑ P', leidenLaw G γ θ P P' = ⨆ n, ∑ P', leidenLawWithin γ θ n G P P' :=
  ENNReal.finsetSum_iSup_of_monotone fun P' => leidenLawWithin_mono γ θ G P P'

private theorem sum_leidenLawWithin_mono (G : Graph V) (γ θ : ℝ) (P : Partition V) :
    Monotone fun n => ∑ P', leidenLawWithin γ θ n G P P' := fun _ _ h =>
  sum_le_sum fun P' _ => leidenLawWithin_mono γ θ G P P' h

/-- The total probability of the outputs from `P`, by the first level of the iteration. -/
theorem sum_leidenLaw_eq (G : Graph V) (γ θ : ℝ) (P : Partition V) :
    ∑ P', leidenLaw G γ θ P P' = ∑ P₁, moveNodesFastLaw G γ P P₁ *
      if #P₁.parts = Fintype.card V then 1
      else ∑ R, refinePartitionLaw G γ θ P₁ R *
        ∑ Q, leidenLaw (G.aggregate R) γ θ (maintain R P₁) Q := by
  have hmono : ∀ P₁ R, Monotone fun n => refinePartitionLaw G γ θ P₁ R *
      ∑ Q, leidenLawWithin γ θ n (G.aggregate R) (maintain R P₁) Q := fun P₁ R _ _ h =>
    mul_le_mul_right (sum_leidenLawWithin_mono (G.aggregate R) γ θ (maintain R P₁) h) _
  have hmono' : ∀ P₁, Monotone fun n => moveNodesFastLaw G γ P P₁ *
      if #P₁.parts = Fintype.card V then 1
      else ∑ R, refinePartitionLaw G γ θ P₁ R *
        ∑ Q, leidenLawWithin γ θ n (G.aggregate R) (maintain R P₁) Q := fun P₁ m n h => by
    refine mul_le_mul_right ?_ _
    split_ifs
    · rfl
    · exact sum_le_sum fun R _ => hmono P₁ R h
  rw [sum_leidenLaw_eq_iSup, ← (sum_leidenLawWithin_mono G γ θ P).iSup_nat_add 1]
  simp only [sum_leidenLawWithin_succ]
  rw [← ENNReal.finsetSum_iSup_of_monotone hmono']
  refine sum_congr rfl fun P₁ _ => ?_
  rw [← ENNReal.mul_iSup]
  congr 1
  split_ifs
  · simp
  · rw [← ENNReal.finsetSum_iSup_of_monotone (hmono P₁)]
    simp only [sum_leidenLaw_eq_iSup, ENNReal.mul_iSup]

/-- If the iterations on the aggregate graphs with fewer nodes stop with probability `1`, an
iteration on `G` that does not stop has started again on a copy of `G`. -/
theorem one_sub_sum_leidenLaw_le (G : Graph V) (P : Partition V)
    (hsmall : ∀ R : Partition V, R ≠ ⊥ → ∀ Q, ∑ Q', leidenLaw (G.aggregate R) γ θ Q Q' = 1) :
    1 - ∑ P', leidenLaw G γ θ P P' ≤ ∑ P₁, returnLaw G γ θ P P₁ *
      (1 - ∑ Q, leidenLaw (G.aggregate ⊥) γ θ (maintain ⊥ P₁) Q) := by
  rw [tsub_le_iff_right, sum_leidenLaw_eq, ← sum_add_distrib]
  refine (sum_moveNodesFastLaw (G := G) (γ := γ) P).ge.trans (sum_le_sum fun P₁ _ => ?_)
  rw [returnLaw]
  simp only [card_parts_eq_iff]
  split_ifs
  · simp
  rw [mul_assoc, ← mul_add]
  refine le_mul_of_one_le_right' ((sum_refinePartitionLaw (G := G) (γ := γ) (θ := θ)
    P₁).ge.trans ?_)
  rw [← add_sum_erase univ (refinePartitionLaw G γ θ P₁) (mem_univ ⊥),
    ← add_sum_erase univ (fun R => refinePartitionLaw G γ θ P₁ R * _) (mem_univ ⊥), ← add_assoc,
    ← mul_add]
  refine add_le_add (le_mul_of_one_le_right' le_tsub_add) (sum_le_sum fun R hR => ?_)
  rw [hsmall R (ne_of_mem_erase hR), mul_one]

/-- A bounded function `d` on a finite set is `0` when `d x` is at most the mean of `d` after a step
from `x` of a chain that may be killed, where a step increases `f` or, with a probability less than
`1`, stays at `x`. -/
private theorem eq_zero_of_le_sum {S : Type*} [Fintype S] (f : S → ℝ) {A : S → S → ℝ≥0∞}
    (hA : ∀ x y, A x y ≠ 0 → y = x ∨ f x < f y) (hself : ∀ x, A x x < 1) {d : S → ℝ≥0∞}
    (hd : ∀ x, d x ≤ ∑ y, A x y * d y) (hfin : ∀ x, d x ≠ ∞) (x : S) : d x = 0 := by
  induction x using (wellFounded_lt_of_finite f).induction with
  | _ x ih
  have h : ∑ y, A x y * d y = A x x * d x := by
    refine sum_eq_single x (fun y _ hy => ?_) (by simp)
    by_cases h0 : A x y = 0
    · rw [h0, zero_mul]
    · rw [ih y ((hA x y h0).resolve_left hy), mul_zero]
  by_contra h0
  have h1 : d x * A x x < d x * 1 := (ENNReal.mul_lt_mul_iff_right h0 (hfin x)).2 (hself x)
  rw [mul_one, mul_comm, ← h] at h1
  exact absurd (hd x) h1.not_ge

/-- **An iteration of the Leiden algorithm stops with probability one** (`leiden-stops`): the
probabilities of its outputs add up to `1`. -/
theorem sum_leidenLaw (G : Graph V) (γ θ : ℝ) (P : Partition V) :
    ∑ P', leidenLaw G γ θ P P' = 1 := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | _ n ih
  subst hn
  refine le_antisymm ?_ ?_
  · rw [sum_leidenLaw_eq_iSup]
    exact iSup_le fun n => sum_leidenLawWithin_le_one n G P
  -- the highest probability that an iteration does not stop, over all the copies of the graph
  let d : Partition V → ℝ≥0∞ := fun P => ⨆ (W : Type u) (_ : Fintype W) (_ : DecidableEq W)
    (φ : V ≃ W) (H : Graph W) (_ : Graph.IsIso φ G H),
      1 - ∑ Q, leidenLaw H γ θ (mapPartition φ P) Q
  have hle : ∀ (P : Partition V) {W : Type u} [Fintype W] [DecidableEq W] (φ : V ≃ W) (H : Graph W),
      Graph.IsIso φ G H → 1 - ∑ Q, leidenLaw H γ θ (mapPartition φ P) Q ≤ d P :=
    fun P W _ _ φ H h => le_iSup_of_le W <| le_iSup_of_le _ <| le_iSup_of_le _ <|
      le_iSup_of_le φ <| le_iSup_of_le H <| le_iSup_of_le h le_rfl
  have hd : ∀ P, d P ≤ ∑ P₁, returnLaw G γ θ P P₁ * d P₁ := fun P => by
    refine iSup_le fun W => iSup_le fun _ => iSup_le fun _ => iSup_le fun φ => iSup_le fun H =>
      iSup_le fun h => ?_
    have hsmall : ∀ R : Partition W, R ≠ ⊥ → ∀ Q, ∑ Q', leidenLaw (H.aggregate R) γ θ Q Q' = 1 :=
      fun R hR Q => by
        have hcard : Fintype.card R.parts < Fintype.card V := by
          rw [Fintype.card_coe, Fintype.card_congr φ]
          exact (R.card_parts_le_card.trans_eq card_univ).lt_of_ne fun e =>
            hR (eq_bot_of_card_parts e)
        exact ih _ hcard (H.aggregate R) Q rfl
    refine (one_sub_sum_leidenLaw_le H _ hsmall).trans ?_
    rw [← (mapPartition φ).sum_comp]
    refine sum_le_sum fun P₁ _ => ?_
    rw [h.returnLaw, maintain_bot, ← mapPartition_trans]
    gcongr
    exact hle P₁ (φ.trans (singletonEquiv W)) _ (h.trans H.isIso_aggregate_bot)
  have h0 : d P = 0 := eq_zero_of_le_sum (G.quality γ) (fun _ _ => returnLaw_ne_zero)
    returnLaw_self_lt_one hd (fun P => ne_top_of_le_ne_top one_ne_top (iSup_le fun _ =>
      iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
        tsub_le_self)) P
  have h1 := hle P (.refl V) G (.refl G)
  rw [h0, nonpos_iff_eq_zero, tsub_eq_zero_iff_le] at h1
  rwa [mapPartition_refl] at h1

end Leiden

end
