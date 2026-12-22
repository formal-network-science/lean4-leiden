module

public import Leiden.Guarantees.StableIteration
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

/-- **Lemma 8** (`lem:convergence`): the partitions of a sequence of iterations of the Leiden algorithm
are the same from some iteration on. -/
theorem lemma8 {X : ℕ → Partition V} (hX : ∀ t, LeidenIteration γ G (X t) (X (t + 1))) :
    ∃ τ, ∀ t ≥ τ, X t = X τ := by
  -- a partition that has been left is never met again
  have hmono : ∀ s t, s ≤ t → X t = X s ∨ G.quality γ (X s) < G.quality γ (X t) := by
    intro s t hst
    induction t, hst using Nat.le_induction with
    | base => exact Or.inl rfl
    | succ t _ ih =>
      rcases (hX t).eq_or_lt with h | h
      · rwa [h]
      · rcases ih with ih | ih
        · exact Or.inr (ih ▸ h)
        · exact Or.inr (ih.trans h)
  -- there are finitely many partitions, so one is met infinitely often
  obtain ⟨P, hP⟩ := Finite.exists_infinite_fiber X
  have hP := Set.infinite_coe_iff.1 hP
  obtain ⟨τ, hτ⟩ := hP.nonempty
  refine ⟨τ, fun t ht => ?_⟩
  obtain ⟨t', ht', htt'⟩ := hP.exists_gt t
  have hτ : X τ = P := hτ
  have ht' : X t' = P := ht'
  rcases hmono τ t ht with h | h
  · exact h
  · rcases hmono t t' htt'.le with h' | h'
    · rw [← h', ht', hτ] at h
      exact absurd h (lt_irrefl _)
    · rw [hτ] at h
      rw [ht'] at h'
      exact absurd h h'.not_gt

/-- A non-optimal subset of a community of `P`: it can be moved to another or to an empty community
with a gain. -/
def NonOptimalSubset (G : Graph V) (γ : ℝ) (P : Partition V) (S : Finset V) : Prop :=
  (∃ C ∈ P.parts, S ⊆ C) ∧ ∃ D ∈ insert ∅ P.parts, 0 < G.delta γ P S D

/-- A minimal non-optimal subset: a non-optimal subset of which no proper subset is non-optimal. -/
def MinimalNonOptimalSubset (G : Graph V) (γ : ℝ) (P : Partition V) (S : Finset V) : Prop :=
  NonOptimalSubset G γ P S ∧ ∀ S' ⊂ S, ¬ NonOptimalSubset G γ P S'

/-- The subgraph induced by a set of nodes. -/
def Graph.induce (G : Graph V) (S : Finset V) : Graph S where
  weight e := G.weight (e.map Subtype.val)
  size v := G.size v
  weight_nonneg _ := G.weight_nonneg _
  size_nonneg _ := G.size_nonneg _
  size_pos_of_edge u v huv h := G.size_pos_of_edge u v (fun e => huv (Subtype.ext e)) h

theorem NonOptimalSubset.nonempty {P : Partition V} {S : Finset V} (h : NonOptimalSubset G γ P S) :
    S.Nonempty := by
  obtain ⟨_, D, hD, h⟩ := h
  rw [← ne_empty_iff_nonempty]
  rintro rfl
  exact h.ne' (G.delta_empty_left γ hD)

/-- The parts of a minimal non-optimal subset `S` satisfy `E(S₁, S - S₁) ≥ γ ‖S₁‖ ‖S - S₁‖`. If a part
`S₁` did not, then, neither `S₁` nor `S₂ = S - S₁` being non-optimal, adding their two inequalities
for the community `D` where `S` would move with a gain would contradict this gain. -/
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

variable (G : Graph V) (γ : ℝ) {S : Finset V}

theorem Graph.excess_induce {A B : Finset S} (h : Disjoint A B) :
    (G.induce S).excess γ A B = G.excess γ (A.map (.subtype _)) (B.map (.subtype _)) := by
  rw [Graph.excess_eq_sum _ _ h, G.excess_eq_sum γ (by simpa using h)]
  simp [Graph.induce]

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

/-- **Lemma 9** (`lem:minimal_non_optimal_subset`): for a minimal non-optimal subset `S`, the partition
`{S}` of the subgraph induced by `S` is optimal. -/
theorem lemma9 {P : Partition V} {S : Finset V} (h : MinimalNonOptimalSubset G γ P S) :
    ∀ Q : Partition S, Q.parts = {univ} → IsOptimal (G.induce S) γ Q := by
  intro Q hQ
  refine isOptimal_of_excess_nonneg γ (fun A => ?_) hQ
  have hA : A.map (.subtype _) ⊆ S := fun x hx => by
    obtain ⟨y, _, rfl⟩ := mem_map.1 hx
    exact y.2
  rw [G.excess_induce γ disjoint_sdiff]
  convert h.excess_nonneg hA using 2
  ext x
  simp only [mem_map, mem_sdiff, mem_univ, true_and, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun ⟨z, hz, e⟩ => hy (Subtype.ext e ▸ hz)⟩
  · rintro ⟨hx, h'⟩
    exact ⟨⟨x, hx⟩, fun hy => h' ⟨_, hy, rfl⟩, rfl⟩

/-- When the partition of the subgraph induced by `S` into one community is optimal, the splits of `S`
satisfy `E(R, S - R) ≥ γ ‖R‖ ‖S - R‖`, as in the proof of Theorem 1. -/
theorem excess_nonneg_of_isOptimal_induce {S : Finset V}
    (h : ∀ Q : Partition S, Q.parts = {univ} → IsOptimal (G.induce S) γ Q) {R : Finset V}
    (hR : R ⊆ S) : 0 ≤ G.excess γ R (S \ R) := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hne : (univ : Finset S) ≠ ∅ := ne_empty_iff_nonempty.2 ⟨⟨x, hR hx⟩, mem_univ _⟩
  let Q : Partition S := Finpartition.indiscrete hne
  have hQ : Q.parts = {univ} := Finpartition.indiscrete_parts hne
  have hd := (h Q hQ).subsetOptimal.uniformlyDense univ (by simp [hQ]) (R.subtype (· ∈ S))
    (subset_univ _)
  rw [Graph.delta_empty _ γ (P := Q) (C := univ) (by simp [hQ]) (subset_univ _),
    G.excess_induce γ disjoint_sdiff] at hd
  have e1 : (R.subtype (· ∈ S)).map (.subtype _) = R := by
    ext y; simpa using @hR y
  have e2 : (univ \ R.subtype (· ∈ S)).map (.subtype _) = S \ R := by
    ext y; simp [and_comm]
  rw [e1, e2] at hd
  linarith

/-- The first part of the run of Lemma 10: the nodes of `S` join, one after the other, a growing
part `T` of `S`, by moves that do not decrease the quality. -/
theorem exists_growth {C S : Finset V} (hSC : S ⊆ C) (hsplit : ∀ R ⊆ S, 0 ≤ G.excess γ R (S \ R))
    (hwell : ∀ T ⊂ S, 0 ≤ G.excess γ T (C \ T)) {v₀ : V} (hv₀ : v₀ ∈ S) (hS : 1 < #S) :
    ∀ k < #S, ∃ (L : List V) (T : Finset V) (R : Partition V), L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ T) ∧
      T ⊆ S ∧ #T = k + 1 ∧ visit (MergeStep G γ C) L ⊥ R ∧ T ∈ R.parts ∧
        ∀ v ∉ T, {v} ∈ R.parts := by
  have hcand : ∀ v ∈ S, v ∈ candidates G γ C := fun v hv => mem_candidates.2 ⟨hSC hv, hwell {v}
    ((singleton_subset_iff.2 hv).ssubset_of_ne fun e => by simp [← e] at hS)⟩
  have hbot : ∀ x : V, {x} ∈ (⊥ : Partition V).parts :=
    fun x => Finpartition.mem_bot_iff.2 ⟨x, mem_univ x, rfl⟩
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨[v₀], {v₀}, ⊥, by simp, by simp, singleton_subset_iff.2 hv₀, by simp,
      visit_singleton.2 (mergeStep_refl (hcand v₀ hv₀) ⊥), hbot v₀, fun v _ => hbot v⟩
  | succ k ih =>
    intro hk
    obtain ⟨L, T, R, hL, hLT, hTS, hT, hrun, hTR, hrest⟩ := ih (by omega)
    have hTne : T ≠ S := by rintro rfl; omega
    obtain ⟨v, hv, hvT⟩ := exists_excess_nonneg hsplit hTS hTne
    obtain ⟨hvS, hvT'⟩ := mem_sdiff.1 hv
    have hvR := hrest v hvT'
    have hTv : T ≠ {v} := by rintro rfl; simp at hvT'
    have hTpos : T.Nonempty := card_pos.1 (by omega)
    have hparts := parts_move_single hvR hTR hTv
    refine ⟨L ++ [v], insert v T, move R {v} T, ?_, fun w => ?_, insert_subset hvS hTS, ?_,
      visit_append.2 ⟨R, hrun, visit_singleton.2 (Or.inl ⟨hvR, T, mem_targets.2
        ⟨hTR, hTS.trans hSC, hwell T (hTS.ssubset_of_ne hTne)⟩, ?_, rfl⟩)⟩, ?_, fun w hw => ?_⟩
    · exact List.nodup_append.2 ⟨hL, by simp, by
        intro a ha b hb e
        rw [List.mem_singleton] at hb
        exact hvT' (hb ▸ e ▸ (hLT a).1 ha)⟩
    · simp [hLT, or_comm]
    · rw [card_insert_of_notMem hvT', hT]
    · rwa [delta_single hvR hTR hTv]
    · rw [hparts]; exact mem_insert_self _ _
    · rw [mem_insert, not_or] at hw
      rw [hparts]
      refine mem_insert_of_mem (mem_erase.2 ⟨?_, mem_erase.2 ⟨by simpa using hw.1, hrest w hw.2⟩⟩)
      rintro rfl
      exact hw.2 (mem_singleton_self w)

/-- **Lemma 10** (`lem:find_optimal`): `MergeNodesSubset` can find any minimal non-optimal subset of a
community `C`: some choices lead from the partition into single nodes to a partition with the
community `S`. -/
theorem lemma10 {P : Partition V} {C S : Finset V} (hC : C ∈ P.parts) (hS : S ⊆ C)
    (h : MinimalNonOptimalSubset G γ P S) : ∃ R, MergeNodesSubset G γ C ⊥ R ∧ S ∈ R.parts := by
  -- by Lemma 9, `{S}` is optimal in the subgraph induced by `S`
  have hsplit : ∀ R ⊆ S, 0 ≤ G.excess γ R (S \ R) := fun R hR =>
    excess_nonneg_of_isOptimal_induce (lemma9 h) hR
  -- by minimality, the proper subsets of `S` are well connected within `C`
  have hwell : ∀ T ⊂ S, 0 ≤ G.excess γ T (C \ T) := fun T hT => by
    have := h.2 T hT
    simp only [NonOptimalSubset, not_and, not_exists, not_lt] at this
    have := this ⟨C, hC, hT.subset.trans hS⟩ ∅ (mem_insert_self _ _)
    rw [G.delta_empty γ hC (hT.subset.trans hS)] at this
    linarith
  obtain ⟨v₀, hv₀⟩ := h.1.nonempty
  rcases (one_le_card.2 ⟨v₀, hv₀⟩).eq_or_lt with h1 | h1
  · obtain ⟨v, rfl⟩ := card_eq_one.1 h1.symm
    exact ⟨⊥, mergeNodesSubset_refl C ⊥, Finpartition.mem_bot_iff.2 ⟨v, mem_univ v, rfl⟩⟩
  obtain ⟨L, T, R, hL, hLT, hTS, hT, hrun, hTR, -⟩ :=
    exists_growth hS hsplit hwell hv₀ h1 (#S - 1) (by omega)
  obtain rfl : T = S := eq_of_subset_of_card_le hTS (by omega)
  -- the nodes of `C - S` stay alone
  refine ⟨R, ⟨L ++ (candidates G γ C \ T).toList, mem_orders.2 ⟨?_, fun v => ?_⟩, visit_append.2
    ⟨R, hrun, visit_refl fun v hv => mergeStep_refl (mem_sdiff.1 (mem_toList.1 hv)).1 R⟩⟩, hTR⟩
  · refine List.nodup_append.2 ⟨hL, nodup_toList _, fun a ha b hb e => ?_⟩
    exact (mem_sdiff.1 (mem_toList.1 hb)).2 (e ▸ (hLT a).1 ha)
  · rw [List.mem_append, hLT, mem_toList, mem_sdiff]
    refine ⟨fun h' => h'.elim (fun hv => mem_candidates.2 ⟨hS hv, hwell {v}
      ((singleton_subset_iff.2 hv).ssubset_of_ne fun e => by simp [← e] at h1)⟩) And.left,
      fun hv => ?_⟩
    by_cases hvT : v ∈ T
    · exact Or.inl hvT
    · exact Or.inr ⟨hv, hvT⟩

/-- From any partition, some choices let the Leiden algorithm stop. -/
theorem exists_leidenIteration (G : Graph V) (γ : ℝ) (P : Partition V) :
    ∃ P', LeidenIteration γ G P P' := by
  classical
  suffices key : ∀ n b : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : Graph V)
      (P : Partition V), Fintype.card V = n → #{R : Partition V | G.quality γ P < G.quality γ R} = b →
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
      exact (R.card_parts_le_card.trans_eq card_univ).lt_of_ne fun h => hne (eq_bot_of_card_parts h))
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

/-- From a partition that is not subset optimal, some choices let an iteration of the Leiden algorithm
improve the partition. -/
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

/-- **Theorem 11** (`thm:subset_optimality`): a partition is asymptotically stable if and only if it is
subset optimal. -/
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
