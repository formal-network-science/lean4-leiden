module

public import Leiden.Guarantees.StableIteration
public import Leiden.Notation.Induce
public import Leiden.Reachability.NonDecreasing

/-! # The asymptotic guarantees (Appendix D.3)

A sequence of iterations of the Leiden algorithm is eventually constant (Lemma 8,
`lemma8`). A minimal non-optimal subset of a community is optimal by itself (Lemma 9) and
can be found by `MergeNodesSubset` (Lemma 10), so that the partitions that no iteration changes,
whatever its random choices, are the subset optimal ones (Theorem 11, `theorem11`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- **Lemma 8** (`lem:convergence`): the partitions of a sequence of iterations of the Leiden
algorithm are the same from some iteration on. -/
theorem lemma8 {X : ℕ → Partition V} (hX : ∀ t, LeidenIteration γ G (X t) (X (t + 1))) :
    ∃ τ, ∀ t ≥ τ, X t = X τ := by
  -- if an iteration changes the partition, the new one differs from all those before it
  have hmono : ∀ s t, s ≤ t → G.quality γ (X s) ≤ G.quality γ (X t) := fun s t hst => by
    induction t, hst using Nat.le_induction with
    | base => exact le_rfl
    | succ t _ ih =>
      rcases (hX t).eq_or_lt with h | h
      · rwa [h]
      · exact ih.trans h.le
  have hnew : ∀ t, X (t + 1) ≠ X t → ∀ t' ≤ t, X (t + 1) ≠ X t' := fun t h t' ht' he =>
    ((hmono t' t ht').trans_lt ((hX t).eq_or_lt.resolve_left h)).ne' (he ▸ rfl)
  -- if there is no such `τ`, then after any `τ` a partition occurs for the first time
  by_contra! h
  have hfirst : ∀ τ, ∃ t ∈ {t | ∀ t' < t, X t ≠ X t'}, τ < t := fun τ => by
    by_contra! hc
    obtain ⟨t, ht, hne⟩ := h τ
    refine hne ?_
    clear hne
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      by_contra hne
      refine absurd (hc (t + 1) fun t' ht' => hnew t (ih ▸ hne) t' (Nat.lt_succ_iff.1 ht')) ?_
      exact not_le.2 (Nat.lt_succ_of_le ht)
  -- so infinitely many partitions occur, but there are finitely many
  have hinj : Set.InjOn X {t | ∀ t' < t, X t ≠ X t'} := fun s hs t ht he => by
    rcases lt_trichotomy s t with h' | h' | h'
    · exact absurd he.symm (ht s h')
    · exact h'
    · exact absurd he (hs t h')
  exact (Set.infinite_of_forall_exists_gt hfirst).image hinj (Set.toFinite _)

/-- A non-optimal subset of a community of `P`: it can be moved to another or to an empty community
with a gain. -/
def NonOptimalSubset (G : Graph V) (γ : ℝ) (P : Partition V) (S : Finset V) : Prop :=
  (∃ C ∈ P.parts, S ⊆ C) ∧ ∃ D ∈ insert ∅ P.parts, 0 < G.delta γ P S D

/-- A minimal non-optimal subset: a non-optimal subset of which no proper subset is non-optimal. -/
def MinimalNonOptimalSubset (G : Graph V) (γ : ℝ) (P : Partition V) (S : Finset V) : Prop :=
  NonOptimalSubset G γ P S ∧ ∀ S' ⊂ S, ¬ NonOptimalSubset G γ P S'

theorem NonOptimalSubset.nonempty {P : Partition V} {S : Finset V} (h : NonOptimalSubset G γ P S) :
    S.Nonempty := by
  obtain ⟨_, D, hD, h⟩ := h
  rw [← ne_empty_iff_nonempty]
  rintro rfl
  exact h.ne' (G.delta_empty_left γ hD)

/-- The parts of a minimal non-optimal subset `S` satisfy `E(S₁, S - S₁) ≥ γ ‖S₁‖ ‖S - S₁‖`. If a
part `S₁` did not, then, neither `S₁` nor `S₂ = S - S₁` being non-optimal, adding their two
inequalities for the community `D` where `S` would move with a gain would contradict this gain. -/
theorem MinimalNonOptimalSubset.excess_nonneg {P : Partition V} {S : Finset V}
    (h : MinimalNonOptimalSubset G γ P S) {S₁ : Finset V} (hS₁ : S₁ ⊆ S) :
    0 ≤ G.excess γ S₁ (S \ S₁) := by
  rcases eq_or_ne S₁ ∅ with rfl | hne
  · simp
  rcases eq_or_ne S₁ S with rfl | hne'
  · simp
  obtain ⟨⟨⟨C, hC, hSC⟩, D, hD, hlt⟩, hmin⟩ := h
  by_contra! hneg
  have hDC : D ≠ C := by
    rintro rfl
    exact hlt.ne' (G.delta_self γ hC hSC)
  have hdisj : Disjoint C D := by
    rcases mem_insert.1 hD with rfl | hD
    · exact disjoint_empty_right _
    · exact disjoint_of_ne P hC hD hDC.symm
  set S₂ := S \ S₁ with hS₂
  have hunion : S₁ ∪ S₂ = S := union_sdiff_of_subset hS₁
  have h12 : Disjoint S₁ S₂ := disjoint_sdiff
  have hsub₂ : S₂ ⊆ S := sdiff_subset
  -- neither part is a non-optimal subset
  have hle : ∀ T ⊂ S, G.excess γ T D ≤ G.excess γ T (C \ T) := by
    intro T hT
    have := hmin T hT
    simp only [NonOptimalSubset, not_and, not_exists, not_lt] at this
    have := this ⟨C, hC, hT.subset.trans hSC⟩ D hD
    rw [G.delta_eq γ hC (hT.subset.trans hSC) hD hDC] at this
    linarith
  have h1 := hle S₁ (hS₁.ssubset_of_ne hne')
  have h2 := hle S₂ (hsub₂.ssubset_of_ne fun e => hne (by
    rw [← hunion] at e
    exact disjoint_self.1 (h12.mono_right (e ▸ subset_union_left))))
  -- `C - S₁` is `(C - S) + S₂`, and `C - S₂` is `(C - S) + S₁`
  have e1 : C \ S₁ = (C \ S) ∪ S₂ := by
    ext x
    simp only [hS₂, mem_sdiff, mem_union]
    have := @hSC x; have := @hS₁ x
    tauto
  have e2 : C \ S₂ = (C \ S) ∪ S₁ := by
    ext x
    simp only [hS₂, mem_sdiff, mem_union]
    have := @hSC x; have := @hS₁ x
    tauto
  have d1 : Disjoint S₁ (C \ S) := disjoint_sdiff.mono_left hS₁
  have d2 : Disjoint S₂ (C \ S) := disjoint_sdiff.mono_left hsub₂
  rw [e1, G.excess_union_right γ d2.symm (disjoint_union_right.2 ⟨d1, h12⟩)] at h1
  rw [e2, G.excess_union_right γ d1.symm (disjoint_union_right.2 ⟨d2, h12.symm⟩),
    G.excess_comm γ S₂ S₁] at h2
  rw [G.delta_eq γ hC hSC hD hDC, ← hunion,
    G.excess_union_left γ h12 (hunion ▸ hdisj.mono_left hSC),
    G.excess_union_left γ h12 (hunion ▸ disjoint_sdiff), hunion] at hlt
  linarith

section Induce

variable (γ : ℝ)

/-- In a graph all of whose splits satisfy `E(A, V - A) ≥ γ ‖A‖ ‖V - A‖`, the partition into one
community is optimal: splitting off the communities of another partition loses quality. -/
theorem isOptimal_of_excess_nonneg {W : Type u} [Fintype W] [DecidableEq W] {H : Graph W}
    (h : ∀ A : Finset W, 0 ≤ H.excess γ A (univ \ A)) {Q : Partition W} (hQ : Q.parts = {univ}) :
    IsOptimal H γ Q := by
  intro Q'
  have key : ∀ I ⊆ Q'.parts, 2 * H.setQuality γ (I.biUnion id) =
      2 * ∑ A ∈ I, H.setQuality γ A + ∑ A ∈ I, H.excess γ A (I.biUnion id \ A) := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp
    | @insert A I hA ih =>
      intro hI
      have hI' := (subset_insert A I).trans hI
      have hdA : ∀ B ∈ I, Disjoint A B := fun B hB =>
        disjoint_of_ne Q' (hI (mem_insert_self A I)) (hI' hB) (by rintro rfl; exact hA hB)
      have hd : Disjoint A (I.biUnion id) := (disjoint_biUnion_right _ _ _).2 hdA
      have hpd : (I : Set (Finset W)).PairwiseDisjoint id := Q'.disjoint.subset (by simpa using hI')
      rw [biUnion_insert, id, H.setQuality_union γ hd, sum_insert hA, sum_insert hA,
        union_sdiff_cancel_left hd]
      have hsum : ∑ B ∈ I, H.excess γ B ((A ∪ I.biUnion id) \ B) =
          ∑ B ∈ I, H.excess γ B (I.biUnion id \ B) + H.excess γ A (I.biUnion id) := by
        rw [H.excess_biUnion_right γ hpd hdA, ← sum_add_distrib]
        refine sum_congr rfl fun B hB => ?_
        have hAB := hdA B hB
        have hB' : (A ∪ I.biUnion id) \ B = (I.biUnion id \ B) ∪ A := by
          rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint hAB, union_comm]
        rw [hB', H.excess_union_right γ (hd.symm.mono_left sdiff_subset)
          (disjoint_union_right.2 ⟨disjoint_sdiff, hAB.symm⟩), H.excess_comm γ B A, id]
      rw [hsum]
      linarith [ih hI']
  have := key Q'.parts Subset.rfl
  rw [show Q'.parts.biUnion id = univ from Q'.biUnion_parts] at this
  have hnn := sum_nonneg fun A (_ : A ∈ Q'.parts) => h A
  rw [H.quality_eq_sum, H.quality_eq_sum, hQ, sum_singleton]
  linarith

end Induce

/-- **Lemma 9** (`lem:minimal_non_optimal_subset`): for a minimal non-optimal subset `S`, the
partition `{S}` of the subgraph induced by `S` is optimal. -/
theorem lemma9 {P : Partition V} {S : Finset V} (h : MinimalNonOptimalSubset G γ P S) :
    ∀ Q : Partition S, Q.parts = {univ} → IsOptimal (G.induce S) γ Q := by
  intro Q hQ
  refine isOptimal_of_excess_nonneg γ (fun A => ?_) hQ
  have hA : A.map (.subtype _) ⊆ S := fun x hx => by
    obtain ⟨y, _, rfl⟩ := mem_map.1 hx
    exact y.2
  rw [G.excess_induce γ]
  convert h.excess_nonneg hA using 2
  ext x
  simp only [mem_map, mem_sdiff, mem_univ, true_and, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun ⟨z, hz, e⟩ => hy (Subtype.ext e ▸ hz)⟩
  · rintro ⟨hx, h'⟩
    exact ⟨⟨x, hx⟩, fun hy => h' ⟨_, hy, rfl⟩, rfl⟩

/-- A move sequence of `n - 1` moves from single nodes to one community only merges: each move takes
a node that is alone to another community. -/
theorem IsMoveSequence.merges {X : ℕ → Partition V} (h0 : X 0 = ⊥)
    (h1 : (X (Fintype.card V - 1)).parts = {univ}) (hX : IsMoveSequence X (Fintype.card V - 1)) :
    ∀ t < Fintype.card V - 1, ∃ v, {v} ∈ (X t).parts ∧ ∃ D ∈ (X t).parts, D ≠ {v} ∧
      X (t + 1) = move (X t) {v} D := by
  have hstep : ∀ t < Fintype.card V - 1, #(X t).parts ≤ #(X (t + 1)).parts + 1 := fun t ht => by
    obtain ⟨v, D, hD, hXt⟩ := hX t ht
    rcases eq_or_ne D ((X t).part v) with rfl | hDv
    · rw [hXt, move_self (part_mem' _ v) (singleton_subset_iff.2 (mem_part_self' _ v))]
      exact Nat.le_succ _
    · have := card_parts_move hD hDv
      rw [hXt]
      split_ifs at this <;> lia
  have hlow : ∀ t ≤ Fintype.card V - 1, Fintype.card V ≤ #(X t).parts + t := fun t => by
    induction t with
    | zero => exact fun _ => by rw [h0, Finpartition.card_bot, card_univ, add_zero]
    | succ t ih => exact fun ht => by have := ih (by lia); have := hstep t (by lia); lia
  have hup : ∀ k ≤ Fintype.card V - 1, #(X (Fintype.card V - 1 - k)).parts ≤ 1 + k := fun k => by
    induction k with
    | zero => exact fun _ => by rw [Nat.sub_zero, h1, card_singleton]
    | succ k ih =>
      intro hk
      have h2 := hstep (Fintype.card V - 1 - (k + 1)) (by lia)
      rw [show Fintype.card V - 1 - (k + 1) + 1 = Fintype.card V - 1 - k by lia] at h2
      have := ih (by lia)
      lia
  intro t ht
  -- the number of communities goes from `n - t` to `n - t - 1`
  have h2 := hup (Fintype.card V - 1 - t) (by lia)
  rw [show Fintype.card V - 1 - (Fintype.card V - 1 - t) = t by lia] at h2
  have h3 := hlow (t + 1) (by lia)
  have h4 := hlow t (by lia)
  have h5 := hup (Fintype.card V - 1 - (t + 1)) (by lia)
  rw [show Fintype.card V - 1 - (Fintype.card V - 1 - (t + 1)) = t + 1 by lia] at h5
  obtain ⟨v, D, hD, hXt⟩ := hX t ht
  have hDv : D ≠ (X t).part v := by
    rintro rfl
    rw [move_self (part_mem' _ v) (singleton_subset_iff.2 (mem_part_self' _ v))] at hXt
    rw [hXt] at h5
    lia
  have h6 := card_parts_move hD hDv
  rw [← hXt] at h6
  by_cases hD0 : D = ∅
  · rw [ite_eq_left hD0] at h6
    split_ifs at h6 <;> lia
  by_cases hv : (X t).part v = {v}
  · exact ⟨v, hv ▸ part_mem' _ v, D, (mem_insert.1 hD).resolve_left hD0, hv ▸ hDv, hXt⟩
  · rw [ite_eq_right hD0, ite_eq_right hv] at h6
    lia

/-- The first part of the run of Lemma 10: a non-decreasing move sequence of the subgraph induced by
`S`, from single nodes to one community, is a run of `MergeNodesSubset` in the whole graph, in which
the nodes outside `S` stay alone. -/
theorem exists_run_of_moveSequence {C S : Finset V} (hSC : S ⊆ C)
    (hwell : ∀ T ⊂ S, 0 ≤ G.excess γ T (C \ T)) {X : ℕ → Partition S} {τ : ℕ} (h0 : X 0 = ⊥)
    (hX : ∀ t < τ, ∃ v, {v} ∈ (X t).parts ∧ ∃ D ∈ (X t).parts, D ≠ {v} ∧
      X (t + 1) = move (X t) {v} D)
    (hq : ∀ t < τ, (G.induce S).quality γ (X t) ≤ (G.induce S).quality γ (X (t + 1))) :
    ∀ k ≤ τ, ∃ (L : List V) (R : Partition V), L.Nodup ∧
      (∀ v ∈ L, v ∈ candidates G γ C ∧ {v} ∉ R.parts) ∧ visit (MergeStep G γ C) L ⊥ R ∧
        R.parts = (X k).parts.image lift ∪ (univ \ S).image fun v => {v} := by
  intro k
  induction k with
  | zero =>
    refine fun _ => ⟨[], ⊥, List.nodup_nil, by simp, rfl, ?_⟩
    ext A
    simp only [h0, mem_union, mem_image, Finpartition.mem_bot_iff, mem_univ, true_and, mem_sdiff]
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v ∈ S
      · exact Or.inl ⟨_, ⟨⟨v, hv⟩, rfl⟩, map_singleton _ _⟩
      · exact Or.inr ⟨v, hv, rfl⟩
    · rintro (⟨_, ⟨v, rfl⟩, rfl⟩ | ⟨v, -, rfl⟩)
      · exact ⟨v.1, by rw [lift, map_singleton]; rfl⟩
      · exact ⟨v, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨L, R, hL, hLR, hrun, hR⟩ := ih (by lia)
    obtain ⟨v, hv, D, hD, hDv, hXk⟩ := hX k (by lia)
    have hvD : v ∉ D := fun h => hDv ((X k).eq_of_mem_parts hD hv h (mem_singleton_self v))
    have hlv : lift ({v} : Finset S) = {v.1} := map_singleton _ _
    have hvR : {v.1} ∈ R.parts := hR ▸ mem_union_left _ (hlv ▸ mem_image_of_mem _ hv)
    have hDR : lift D ∈ R.parts := hR ▸ mem_union_left _ (mem_image_of_mem _ hD)
    have hDv' : lift D ≠ {v.1} := fun e => hDv (map_injective _ (e.trans hlv.symm))
    have hDS : lift D ⊆ S := fun x hx => by
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2
    have hvD' : v.1 ∉ lift D := fun h => by
      obtain ⟨y, hy, e⟩ := mem_map.1 h
      exact hvD (Subtype.ext e ▸ hy)
    -- the sets `{v}` and `D` are proper subsets of `S`, which are well connected within `C`
    have hDss : lift D ⊂ S := ⟨hDS, fun h => hvD' (h v.2)⟩
    have hvss : {v.1} ⊂ S := by
      refine ⟨singleton_subset_iff.2 v.2, fun h => ?_⟩
      obtain ⟨y, hy⟩ := R.nonempty_of_mem_parts hDR
      exact hvD' (mem_singleton.1 (h (hDS hy)) ▸ hy)
    have hvC : v.1 ∈ candidates G γ C := mem_candidates.2 ⟨hSC v.2, hwell _ hvss⟩
    have hgain : 0 ≤ G.delta γ R {v.1} (lift D) := by
      have h := sub_nonneg.2 (hq k (by lia))
      rw [hXk] at h
      change 0 ≤ (G.induce S).delta γ (X k) {v} D at h
      rwa [delta_single hv hD hDv, G.excess_induce, hlv, ← delta_single hvR hDR hDv'] at h
    have hstep : MergeStep G γ C v.1 R (move R {v.1} (lift D)) :=
      Or.inl ⟨hvR, lift D, mem_targets.2 ⟨hDR, hDS.trans hSC, hwell _ hDss⟩, hgain, rfl⟩
    have hparts := parts_move_single hvR hDR hDv'
    refine ⟨L ++ [v.1], move R {v.1} (lift D), ?_, fun w hw => ?_,
      visit_append.2 ⟨R, hrun, visit_singleton.2 hstep⟩, ?_⟩
    · refine List.nodup_append.2 ⟨hL, List.nodup_singleton _, fun a ha b hb e => ?_⟩
      rw [List.mem_singleton] at hb
      exact (hLR a ha).2 (e ▸ hb ▸ hvR)
    · -- a node that has joined another community does not get alone again
      have hins : ∀ w, {w} ≠ insert v.1 (lift D) := fun w e => by
        have h1 : v.1 = w := mem_singleton.1 (e ▸ mem_insert_self _ _)
        obtain ⟨y, hy⟩ := R.nonempty_of_mem_parts hDR
        have h2 : y = w := mem_singleton.1 (e ▸ mem_insert_of_mem hy)
        exact hvD' (h1.trans h2.symm ▸ hy)
      rw [hparts, mem_insert, mem_erase, mem_erase]
      rcases List.mem_append.1 hw with hw | hw
      · exact ⟨(hLR w hw).1, fun h => h.elim (hins w) fun h => (hLR w hw).2 h.2.2⟩
      · rw [List.mem_singleton] at hw
        subst hw
        exact ⟨hvC, fun h => h.elim (hins _) fun h => h.2.1 rfl⟩
    · have h1 : lift (insert v D) = insert v.1 (lift D) := map_insert _ _ _
      have h2 : {v.1} ∉ (univ \ S).image fun w => ({w} : Finset V) := fun h => by
        obtain ⟨w, hw, e⟩ := mem_image.1 h
        exact (mem_sdiff.1 hw).2 (singleton_injective e ▸ v.2)
      have h3 : lift D ∉ (univ \ S).image fun w => ({w} : Finset V) := fun h => by
        obtain ⟨w, hw, e⟩ := mem_image.1 h
        exact (mem_sdiff.1 hw).2 (hDS (e ▸ mem_singleton_self w))
      have h4 : ∀ (I : Finset (Finset S)) (A : Finset S),
          (I.erase A).image lift = (I.image lift).erase (lift A) := image_erase (map_injective _)
      rw [hparts, hXk, parts_move_single hv hD hDv, hR, image_insert, h1, insert_union, h4, h4, hlv,
        erase_union_distrib, erase_union_distrib, erase_eq_of_notMem h2, erase_eq_of_notMem h3]

/-- **Lemma 10** (`lem:find_optimal`): `MergeNodesSubset` can find any minimal non-optimal subset of
a community `C`: some choices lead from the partition into single nodes to a partition with the
community `S`. -/
theorem lemma10 {P : Partition V} {C S : Finset V} (hC : C ∈ P.parts) (hS : S ⊆ C)
    (h : MinimalNonOptimalSubset G γ P S) : ∃ R, MergeNodesSubset G γ C ⊥ R ∧ S ∈ R.parts := by
  -- by minimality, the proper subsets of `S` are well connected within `C`
  have hwell : ∀ T ⊂ S, 0 ≤ G.excess γ T (C \ T) := fun T hT => by
    have := h.2 T hT
    simp only [NonOptimalSubset, not_and, not_exists, not_lt] at this
    have := this ⟨C, hC, hT.subset.trans hS⟩ ∅ (mem_insert_self _ _)
    rw [G.delta_empty γ hC (hT.subset.trans hS)] at this
    linarith
  -- by Lemma 9, `{S}` is optimal in the subgraph induced by `S`, and by Theorem 1, a non-decreasing
  -- move sequence reaches it
  obtain ⟨v₀, hv₀⟩ := h.1.nonempty
  have hne : (univ : Finset S) ≠ ∅ := ne_empty_iff_nonempty.2 ⟨⟨v₀, hv₀⟩, mem_univ _⟩
  have hQ : (Finpartition.indiscrete hne).parts = {univ} := Finpartition.indiscrete_parts hne
  obtain ⟨X, h0, h1, hX, hq⟩ := theorem1 (lemma9 h _ hQ)
  rw [hQ, card_singleton] at h1 hX hq
  have h1' : (X (Fintype.card S - 1)).parts = {univ} := by rw [h1, hQ]
  obtain ⟨L, R, hL, hLR, hrun, hR⟩ :=
    exists_run_of_moveSequence hS hwell h0 (hX.merges h0 h1') hq _ le_rfl
  have hSR : S ∈ R.parts := by
    rw [hR, h1', image_singleton, lift, univ_eq_attach, attach_map_val]
    exact mem_union_left _ (mem_singleton_self S)
  -- the node of `S` that has not moved and the nodes of `C - S` stay in their communities
  refine ⟨R, ⟨L ++ (candidates G γ C \ L.toFinset).toList, mem_orders.2 ⟨?_, fun v => ?_⟩,
    visit_append.2 ⟨R, hrun, visit_refl fun v hv =>
      mergeStep_refl (mem_sdiff.1 (mem_toList.1 hv)).1 R⟩⟩, hSR⟩
  · refine List.nodup_append.2 ⟨hL, nodup_toList _, fun a ha b hb e => ?_⟩
    exact (mem_sdiff.1 (mem_toList.1 hb)).2 (List.mem_toFinset.2 (e ▸ ha))
  · rw [List.mem_append, mem_toList, mem_sdiff, List.mem_toFinset]
    refine ⟨fun h' => h'.elim (fun hv => (hLR v hv).1) And.left, fun hv => ?_⟩
    by_cases hvL : v ∈ L
    · exact Or.inl hvL
    · exact Or.inr ⟨hv, hvL⟩

/-- From any partition, some choices let the Leiden algorithm stop. -/
theorem exists_leidenIteration (G : Graph V) (γ : ℝ) (P : Partition V) :
    ∃ P', LeidenIteration γ G P P' := by
  classical
  suffices key : ∀ n b : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : Graph V)
      (P : Partition V), Fintype.card V = n →
      #{R : Partition V | G.quality γ P < G.quality γ R} = b →
      ∃ P', LeidenIteration γ G P P' from key _ _ V G P rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ihb =>
  intro V _ _ G P hn hb
  obtain ⟨P₁, hP₁⟩ := exists_moveNodesFast G γ P
  by_cases hcard : #P₁.parts = Fintype.card V
  · exact ⟨P₁, .done hP₁ hcard⟩
  rcases hP₁.eq_or_lt with rfl | hlt
  · -- the partition is node optimal, and the refinement can merge two nodes
    obtain ⟨R, hR, hne⟩ := hP₁.nodeOptimal.exists_refinePartition_ne_bot fun h => hcard (by
      rw [h, Finpartition.card_bot, card_univ])
    obtain ⟨Q, hQ⟩ := ihn (Fintype.card R.parts) (by
      rw [Fintype.card_coe, ← hn]
      exact (R.card_parts_le_card.trans_eq card_univ).lt_of_ne fun h =>
        hne (eq_bot_of_card_parts h))
      _ R.parts (G.aggregate R) (maintain R P₁) rfl rfl
    exact ⟨_, .aggregate hP₁ hcard hR hQ⟩
  · -- the quality has increased, and the refinement may keep all nodes alone
    obtain ⟨Q, hQ⟩ := ihb _ (by
      rw [← hb]
      refine lt_of_le_of_lt (card_le_card_of_injOn (flatten ⊥) (t := {R | G.quality γ P₁ <
        G.quality γ R}) (fun Q hQ => ?_) flatten_injective.injOn) (card_lt_card
          ((ssubset_iff_of_subset fun R hR => ?_).2 ⟨P₁, by simpa using hlt, by simp⟩))
      · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hQ ⊢
        rwa [← G.quality_flatten, ← G.quality_flatten, flatten_maintain bot_le] at hQ
      · simp only [mem_filter, mem_univ, true_and] at hR ⊢
        exact hlt.trans hR) (⊥ : Partition V).parts (G.aggregate ⊥) (maintain ⊥ P₁)
      (by rw [Fintype.card_coe, Finpartition.card_bot, card_univ, hn]) rfl
    exact ⟨_, .aggregate hP₁ hcard (refinePartition_bot G γ P₁) hQ⟩

/-- An iteration of the Leiden algorithm keeps a subset optimal partition, whatever its choices. -/
theorem SubsetOptimal.eq_of_leidenIteration {P P' : Partition V} (h : SubsetOptimal G γ P)
    (h' : LeidenIteration γ G P P') : P' = P := by
  induction h' with
  | done h' _ => exact h.nodeOptimal.eq_of_moveNodesFast h'
  | @aggregate V _ _ G P P₁ R Q h' _ hR _ ih =>
    obtain rfl := h.nodeOptimal.eq_of_moveNodesFast h'
    have hfl := flatten_maintain hR.le
    rw [ih fun 𝒞 h𝒞 𝒮 h𝒮 𝒟 h𝒟 => ?_, hfl]
    rw [G.delta_aggregate, hfl]
    exact h (flat 𝒞) (hfl ▸ mem_parts_flatten.2 ⟨𝒞, h𝒞, rfl⟩) _ (flat_subset_iff.2 h𝒮) _
      (hfl ▸ flat_mem_insert_empty.2 h𝒟)

/-- A partition that is not node optimal is changed by some iteration. -/
theorem exists_leidenIteration_ne_of_not_nodeOptimal {P : Partition V} (h : ¬ NodeOptimal G γ P) :
    ∃ P', LeidenIteration γ G P P' ∧ P' ≠ P := by
  obtain ⟨P₁, hP₁⟩ := exists_moveNodesFast G γ P
  have hne : P₁ ≠ P := by
    rintro rfl
    exact h hP₁.nodeOptimal
  by_cases hcard : #P₁.parts = Fintype.card V
  · exact ⟨P₁, .done hP₁ hcard, hne⟩
  obtain ⟨Q, hQ⟩ := exists_leidenIteration (G.aggregate ⊥) γ (maintain ⊥ P₁)
  refine ⟨_, .aggregate hP₁ hcard (refinePartition_bot G γ P₁) hQ, fun he => ?_⟩
  exact hne (stable_aggregate hP₁ bot_le hQ he).1

/-- A partition that is not subset optimal has a minimal non-optimal subset. -/
theorem exists_minimalNonOptimalSubset {P : Partition V} (h : ¬ SubsetOptimal G γ P) :
    ∃ S, MinimalNonOptimalSubset G γ P S := by
  simp only [SubsetOptimal, not_forall, not_le] at h
  obtain ⟨C, hC, S, hS, D, hD, h⟩ := h
  obtain ⟨S', hS'⟩ := (Set.toFinite {S | NonOptimalSubset G γ P S}).exists_minimal
    ⟨S, ⟨C, hC, hS⟩, D, hD, h⟩
  exact ⟨S', hS'.prop, fun T hT hT' => hT.not_subset (hS'.le_of_le hT' hT.subset)⟩

/-- From a partition that is not subset optimal, some choices let an iteration of the Leiden
algorithm improve the partition. -/
theorem exists_leidenIteration_ne {P : Partition V} (h : ¬ SubsetOptimal G γ P) :
    ∃ P', LeidenIteration γ G P P' ∧ P' ≠ P := by
  by_cases hnode : NodeOptimal G γ P
  swap
  · exact exists_leidenIteration_ne_of_not_nodeOptimal hnode
  have hrun : MoveNodesFast G γ P P := by
    obtain ⟨P', hP'⟩ := exists_moveNodesFast G γ P
    rwa [hnode.eq_of_moveNodesFast hP'] at hP'
  -- the refinement can find a minimal non-optimal subset `S`
  obtain ⟨S, hS⟩ := exists_minimalNonOptimalSubset h
  obtain ⟨⟨C, hC, hSC⟩, D, hD, hlt⟩ := hS.1
  obtain ⟨R, hR, hSR⟩ := lemma10 hC hSC hS
  have hR := hR.refinePartition hC
  have hfl := flatten_maintain hR.le
  have hcard : #P.parts ≠ Fintype.card V := by
    intro hcard
    -- the communities of the partition into single nodes have no other subsets than nodes
    obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.1 (eq_bot_of_card_parts hcard ▸ hC)
    rcases subset_singleton_iff.1 hSC with rfl | rfl
    · simpa using hS.1.nonempty
    · exact hlt.not_ge (hnode v D hD)
  -- `S` is a node of the aggregate graph, which `MoveNodesFast` moves
  have hnode' : ¬ NodeOptimal (G.aggregate R) γ (maintain R P) := by
    intro hopt
    obtain ⟨𝒟, h𝒟, rfl⟩ : ∃ 𝒟 ∈ insert ∅ (maintain R P).parts, flat 𝒟 = D := by
      rcases mem_insert.1 hD with rfl | hD
      · exact ⟨∅, mem_insert_self _ _, flat_empty⟩
      · rw [← hfl] at hD
        obtain ⟨𝒟, h𝒟, rfl⟩ := mem_parts_flatten.1 hD
        exact ⟨𝒟, mem_insert_of_mem h𝒟, rfl⟩
    have := hopt ⟨S, hSR⟩ 𝒟 h𝒟
    rw [G.delta_aggregate, hfl, show flat {(⟨S, hSR⟩ : R.parts)} = S by simp [flat]] at this
    exact hlt.not_ge this
  obtain ⟨Q, hQ, hne⟩ := exists_leidenIteration_ne_of_not_nodeOptimal hnode'
  exact ⟨_, .aggregate hrun hcard hR hQ, fun he => hne (stable_aggregate hrun hR.le hQ he).2⟩

/-- **Theorem 11** (`thm:subset_optimality`): a partition is asymptotically stable if and only if it
is subset optimal. -/
theorem theorem11 {P : Partition V} :
    AsymptoticallyStable G γ P ↔ SubsetOptimal G γ P := by
  classical
  constructor
  · intro h
    by_contra hS
    obtain ⟨P', hP', hne⟩ := exists_leidenIteration_ne hS
    choose f hf using exists_leidenIteration G γ
    have := h (fun t => Nat.rec P (fun _ Q => if Q = P then P' else f Q) t) rfl (fun t => ?_) 1
    · exact hne (by simpa using this)
    · dsimp only
      split_ifs with hQ
      · rwa [hQ]
      · exact hf _
  · intro h X h0 hX t
    induction t with
    | zero => exact h0
    | succ t ih => exact h.eq_of_leidenIteration (ih ▸ hX t)

/-- **Corollary 12** (`cor:uniform`): an asymptotically stable partition is uniformly `γ`-dense. -/
theorem corollary12 {P : Partition V} (h : AsymptoticallyStable G γ P) :
    UniformlyDense G γ P :=
  (theorem11.1 h).uniformlyDense

end Leiden

end
