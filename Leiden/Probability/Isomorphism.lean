module

public import Leiden.Probability.Laws

/-! # The laws on isomorphic graphs

An isomorphism of graphs is a bijection of the nodes that keeps the weights and the sizes
(`Graph.IsIso`). It carries partitions to partitions (`mapPartition`), and the probabilities of the
outputs of `MoveNodesFast` and of `RefinePartition` are the same on both sides
(`Graph.IsIso.moveNodesFastLaw`, `Graph.IsIso.refinePartitionLaw`). A graph is isomorphic to its
aggregate graph for the partition into single nodes (`Graph.isIso_aggregate_bot`). -/

@[expose] public section

open Finset ENNReal

universe u

noncomputable section

namespace Leiden

/-! ### Finite sets, lists and means along a bijection -/

section Equiv

variable {α β : Type*} (e : α ≃ β)

private theorem eq_map_of_mem_iff {s : Finset α} {t : Finset β} (h : ∀ a, e a ∈ t ↔ a ∈ s) :
    t = s.map e.toEmbedding := by
  ext b
  rw [mem_map_equiv, ← h, e.apply_symm_apply]

private theorem mean_map {γ : Type*} (f : α ↪ γ) (s : Finset α) (g : γ → ℝ≥0∞) :
    mean (s.map f) g = mean s fun a => g (f a) := by
  rw [mean, mean, sum_map, card_map]

private theorem orders_map [DecidableEq α] [DecidableEq β] (s : Finset α) :
    orders (s.map e.toEmbedding) = (orders s).map (Equiv.listEquivOfEquiv e).toEmbedding := by
  refine eq_map_of_mem_iff _ fun l => ?_
  rw [mem_orders, mem_orders]
  refine and_congr (List.nodup_map_iff e.injective) ?_
  rw [← e.forall_congr_right]
  simp [Equiv.listEquivOfEquiv]

private theorem visitLaw_map {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (g : σ ≃ τ) {step : α → σ → σ → ℝ≥0∞} {step' : β → τ → τ → ℝ≥0∞}
    (h : ∀ a s t, step' (e a) (g s) (g t) = step a s t) (l : List α) (s t : σ) :
    visitLaw step' (l.map e) (g s) (g t) = visitLaw step l s t := by
  induction l generalizing s with
  | nil => simp [visitLaw]
  | cons a l ih =>
    rw [List.map_cons, visitLaw, visitLaw, ← g.sum_comp]
    exact sum_congr rfl fun s' _ => by rw [h, ih]

end Equiv

variable {V W : Type u} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ### Partitions along a bijection of the nodes -/

/-- The partition of `W` that corresponds to a partition of `V` by a bijection. -/
def mapPartition (φ : V ≃ W) : Partition V ≃ Partition W where
  toFun P := partitionBy fun w => P.part (φ.symm w)
  invFun P := partitionBy fun v => P.part (φ v)
  left_inv P := partition_ext fun u v => by simp [part_partitionBy_eq_iff]
  right_inv P := partition_ext fun u v => by simp [part_partitionBy_eq_iff]

section MapPartition

variable (φ : V ≃ W)

theorem part_mapPartition (P : Partition V) (v : V) :
    (mapPartition φ P).part (φ v) = φ.finsetCongr (P.part v) := by
  ext w
  rw [mapPartition, Equiv.coe_fn_mk, mem_part_partitionBy, Equiv.finsetCongr_apply, mem_map_equiv,
    mem_part_iff, φ.symm_apply_apply]

theorem part_mapPartition_eq_iff {P : Partition V} {w x : W} :
    (mapPartition φ P).part w = (mapPartition φ P).part x ↔
      P.part (φ.symm w) = P.part (φ.symm x) :=
  part_partitionBy_eq_iff _

theorem mapPartition_refl (P : Partition V) : mapPartition (.refl V) P = P := partitionBy_part P

theorem mapPartition_trans {X : Type u} [Fintype X] [DecidableEq X] (ψ : W ≃ X) (P : Partition V) :
    mapPartition (φ.trans ψ) P = mapPartition ψ (mapPartition φ P) :=
  partition_ext fun _ _ => by simp only [part_mapPartition_eq_iff, Equiv.symm_trans_apply]

theorem mem_parts_mapPartition {P : Partition V} {A : Finset V} :
    φ.finsetCongr A ∈ (mapPartition φ P).parts ↔ A ∈ P.parts := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (mapPartition φ P).nonempty_of_mem_parts h
    obtain ⟨v, rfl⟩ := φ.surjective w
    have := part_eq h hw
    rw [part_mapPartition, φ.finsetCongr.injective.eq_iff] at this
    exact this ▸ part_mem' P v
  · intro h
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts h
    rw [← part_eq h hv, ← part_mapPartition]
    exact part_mem' _ _

theorem parts_mapPartition (P : Partition V) :
    (mapPartition φ P).parts = P.parts.map φ.finsetCongr.toEmbedding :=
  eq_map_of_mem_iff _ fun _ => mem_parts_mapPartition φ

theorem mem_insert_parts_mapPartition {P : Partition V} {A : Finset V} :
    φ.finsetCongr A ∈ insert ∅ (mapPartition φ P).parts ↔ A ∈ insert ∅ P.parts := by
  rw [mem_insert, mem_insert, mem_parts_mapPartition, Equiv.finsetCongr_apply, map_eq_empty]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem finsetCongr_singleton (v : V) : φ.finsetCongr {v} = {φ v} := by simp

theorem mapPartition_bot : mapPartition φ ⊥ = ⊥ := by
  refine (eq_of_parts_subset fun A hA => ?_).symm
  obtain ⟨w, -, rfl⟩ := Finpartition.mem_bot_iff.1 hA
  obtain ⟨v, rfl⟩ := φ.surjective w
  rw [← finsetCongr_singleton, mem_parts_mapPartition]
  exact Finpartition.mem_bot_iff.2 ⟨v, mem_univ v, rfl⟩

theorem mapPartition_move (P : Partition V) (S D : Finset V) :
    mapPartition φ (move P S D) = move (mapPartition φ P) (φ.finsetCongr S) (φ.finsetCongr D) := by
  have hU : ∀ A B : Finset V, φ.finsetCongr A ∪ φ.finsetCongr B = φ.finsetCongr (A ∪ B) :=
    fun A B => (map_union _ _).symm
  rcases (S ∪ D).eq_empty_or_nonempty with h | h
  · obtain ⟨rfl, rfl⟩ := union_eq_empty.1 h
    simp [move_empty_empty]
  refine Partition.ext_parts fun A => ?_
  obtain ⟨A, rfl⟩ := φ.finsetCongr.surjective A
  rw [mem_parts_mapPartition, mem_parts_move h,
    mem_parts_move (by rw [hU]; exact h.map), hU, φ.finsetCongr.injective.eq_iff]
  refine or_congr Iff.rfl ?_
  rw [← φ.finsetCongr.exists_congr_right]
  refine exists_congr fun B => ?_
  rw [mem_parts_mapPartition]
  simp only [Equiv.finsetCongr_apply, map_subset_map, ← map_sdiff, (map_injective _).eq_iff]

end MapPartition

/-! ### Isomorphic graphs -/

/-- `φ` is an isomorphism from `G` to `H`: it keeps the weights and the sizes. -/
structure Graph.IsIso (φ : V ≃ W) (G : Graph V) (H : Graph W) : Prop where
  weight : ∀ e, H.weight (e.map φ) = G.weight e
  size : ∀ v, H.size (φ v) = G.size v

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem Graph.IsIso.refl (G : Graph V) : Graph.IsIso (.refl V) G G :=
  ⟨fun e => by simp, fun _ => rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem Graph.IsIso.trans {X : Type u} {φ : V ≃ W} {ψ : W ≃ X} {G : Graph V} {H : Graph W}
    {K : Graph X} (h : Graph.IsIso φ G H) (h' : Graph.IsIso ψ H K) :
    Graph.IsIso (φ.trans ψ) G K :=
  ⟨fun e => by rw [← h.weight, ← h'.weight, Sym2.map_map]; rfl,
    fun v => by rw [← h.size, ← h'.size]; rfl⟩

theorem part_bot (v : V) : (⊥ : Partition V).part v = {v} :=
  part_eq (Finpartition.mem_bot_iff.2 ⟨v, mem_univ v, rfl⟩) (mem_singleton_self v)

/-- Each node as a community of the partition into single nodes. -/
def singletonEquiv (V : Type u) [Fintype V] [DecidableEq V] : V ≃ (⊥ : Partition V).parts :=
  .ofBijective (community ⊥) ⟨fun u v h => by
    have h' : (⊥ : Partition V).part u = (⊥ : Partition V).part v := congrArg Subtype.val h
    rwa [part_bot, part_bot, singleton_inj] at h', community_surjective _⟩

theorem coe_singletonEquiv : ⇑(singletonEquiv V) = community ⊥ := rfl

/-- A graph is isomorphic to its aggregate graph for the partition into single nodes. -/
theorem Graph.isIso_aggregate_bot (G : Graph V) :
    Graph.IsIso (singletonEquiv V) G (G.aggregate ⊥) where
  weight e := by
    have h : ({e' : Sym2 V | e'.map (community ⊥) = e.map (community ⊥)} : Finset _) = {e} := by
      ext e'
      rw [mem_filter_univ, mem_singleton]
      exact (Sym2.map.injective (singletonEquiv V).injective).eq_iff
    exact (sum_congr h fun _ _ => rfl).trans (sum_singleton _ _)
  size v := (congrArg G.setSize (part_bot v)).trans (G.setSize_singleton v)

theorem maintain_bot (P : Partition V) : maintain ⊥ P = mapPartition (singletonEquiv V) P := by
  refine partition_ext fun A B => ?_
  obtain ⟨u, rfl⟩ := (singletonEquiv V).surjective A
  obtain ⟨v, rfl⟩ := (singletonEquiv V).surjective B
  rw [part_mapPartition, part_mapPartition, Equiv.apply_eq_iff_eq, coe_singletonEquiv,
    ← flat_injective.eq_iff, ← part_flatten, ← part_flatten, flatten_maintain bot_le]

namespace Graph.IsIso

variable {φ : V ≃ W} {G : Graph V} {H : Graph W} (h : Graph.IsIso φ G H) {γ θ : ℝ}
include h

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem setSize (C : Finset V) : H.setSize (φ.finsetCongr C) = G.setSize C := by
  rw [Graph.setSize, Graph.setSize, Equiv.finsetCongr_apply, sum_map]
  exact sum_congr rfl fun v _ => h.size v

theorem edges (C D : Finset V) :
    H.edges (φ.finsetCongr C) (φ.finsetCongr D) = G.edges C D := by
  symm
  refine sum_nbij (Sym2.map φ) (fun e he => ?_) (Sym2.map.injective φ.injective).injOn
    (fun e he => ?_) fun e _ => (h.weight e).symm
  · obtain ⟨u, hu, v, hv, rfl⟩ := (mem_filter.1 he).2
    exact mem_filter.2 ⟨mem_univ _, φ u, by simpa using hu, φ v, by simpa using hv, rfl⟩
  · obtain ⟨u, hu, v, hv, rfl⟩ := (mem_filter.1 he).2
    exact ⟨s(φ.symm u, φ.symm v), mem_filter.2 ⟨mem_univ _, _, mem_map_equiv.1 hu, _,
      mem_map_equiv.1 hv, rfl⟩, by simp⟩

theorem quality (P : Partition V) : H.quality γ (mapPartition φ P) = G.quality γ P := by
  rw [Graph.quality, Graph.quality, parts_mapPartition, sum_map]
  exact sum_congr rfl fun C _ => by rw [Equiv.coe_toEmbedding, h.edges, h.setSize]

theorem delta (P : Partition V) (S D : Finset V) :
    H.delta γ (mapPartition φ P) (φ.finsetCongr S) (φ.finsetCongr D) = G.delta γ P S D := by
  rw [Graph.delta, Graph.delta, ← mapPartition_move, h.quality, h.quality]

theorem wellConnected (S C : Finset V) :
    H.WellConnected γ (φ.finsetCongr S) (φ.finsetCongr C) ↔ G.WellConnected γ S C := by
  rw [Graph.WellConnected, Graph.WellConnected, h.setSize, h.setSize,
    show φ.finsetCongr S \ φ.finsetCongr C = φ.finsetCongr (S \ C) from (map_sdiff _ _).symm,
    h.edges]

/-! ### The laws of the local moving phase -/

theorem bestCommunities (P : Partition V) (v : V) :
    bestCommunities H γ (mapPartition φ P) (φ v) =
      (bestCommunities G γ P v).map φ.finsetCongr.toEmbedding := by
  refine eq_map_of_mem_iff _ fun C => ?_
  rw [mem_bestCommunities, mem_bestCommunities, mem_insert_parts_mapPartition,
    ← φ.finsetCongr.forall_congr_right]
  simp only [mem_insert_parts_mapPartition, ← finsetCongr_singleton, h.delta]

theorem toVisit (v : V) (C : Finset V) (Q : List V) :
    toVisit H (φ v) (φ.finsetCongr C) (Q.map φ) = (toVisit G v C Q).map φ.toEmbedding := by
  refine eq_map_of_mem_iff _ fun u => ?_
  have hw : H.weight s(φ u, φ v) = G.weight s(u, v) := h.weight s(u, v)
  simp only [Leiden.toVisit, mem_filter_univ, mem_insert, hw, φ.injective.eq_iff,
    List.mem_map_of_injective φ.injective, Equiv.finsetCongr_apply, mem_map_equiv,
    φ.symm_apply_apply]

theorem fastLaw (n : ℕ) (P : Partition V) (l : List V) (P' : Partition V) :
    fastLaw H γ n (mapPartition φ P) (l.map φ) (mapPartition φ P') = fastLaw G γ n P l P' := by
  induction n generalizing P l with
  | zero => cases l <;> simp [Leiden.fastLaw]
  | succ n ih =>
    cases l with
    | nil => simp [Leiden.fastLaw]
    | cons v Q =>
      rw [List.map_cons, Leiden.fastLaw, Leiden.fastLaw, h.bestCommunities, mean_map]
      congr 1
      funext C
      rw [Equiv.coe_toEmbedding, ← finsetCongr_singleton, h.delta, h.toVisit, orders_map, mean_map,
        ← mapPartition_move, ih]
      congr 2
      funext N
      rw [← ih, List.map_append]
      rfl

theorem moveNodesFastLaw (P P' : Partition V) :
    moveNodesFastLaw H γ (mapPartition φ P) (mapPartition φ P') = moveNodesFastLaw G γ P P' := by
  rw [Leiden.moveNodesFastLaw, Leiden.moveNodesFastLaw, ← map_univ_equiv φ, orders_map, mean_map]
  congr 1
  funext l
  exact iSup_congr fun n => h.fastLaw n P l P'

/-! ### The laws of the refinement phase -/

theorem candidates (S : Finset V) :
    candidates H γ (φ.finsetCongr S) = (candidates G γ S).map φ.toEmbedding := by
  refine eq_map_of_mem_iff _ fun v => ?_
  simp only [Leiden.candidates, mem_filter]
  rw [← finsetCongr_singleton, h.wellConnected]
  simp

theorem targets (S : Finset V) (P : Partition V) :
    targets H γ (φ.finsetCongr S) (mapPartition φ P) =
      (targets G γ S P).map φ.finsetCongr.toEmbedding := by
  refine eq_map_of_mem_iff _ fun C => ?_
  simp only [Leiden.targets, mem_filter]
  rw [h.wellConnected, mem_parts_mapPartition]
  simp

theorem mergeStepLaw (S : Finset V) (v : V) (P P' : Partition V) :
    mergeStepLaw H γ θ (φ.finsetCongr S) (φ v) (mapPartition φ P) (mapPartition φ P') =
      mergeStepLaw G γ θ S v P P' := by
  have hw : ∀ C, mergeWeight H γ θ (mapPartition φ P) (φ v) (φ.finsetCongr C) =
      mergeWeight G γ θ P v C := fun C => by
    rw [mergeWeight, mergeWeight, ← finsetCongr_singleton, h.delta]
  rw [Leiden.mergeStepLaw, Leiden.mergeStepLaw, h.targets, sum_filter, sum_filter, sum_map, sum_map]
  simp only [Equiv.coe_toEmbedding, hw, ← finsetCongr_singleton, mem_parts_mapPartition,
    ← mapPartition_move, Equiv.apply_eq_iff_eq]

theorem mergeNodesSubsetLaw (S : Finset V) (P P' : Partition V) :
    mergeNodesSubsetLaw H γ θ (φ.finsetCongr S) (mapPartition φ P) (mapPartition φ P') =
      mergeNodesSubsetLaw G γ θ S P P' := by
  rw [Leiden.mergeNodesSubsetLaw, Leiden.mergeNodesSubsetLaw, h.candidates, orders_map, mean_map]
  congr 1
  funext l
  exact visitLaw_map φ (mapPartition φ) (h.mergeStepLaw S) l P P'

theorem refinePartitionLaw (P P' : Partition V) :
    refinePartitionLaw H γ θ (mapPartition φ P) (mapPartition φ P') =
      refinePartitionLaw G γ θ P P' := by
  rw [Leiden.refinePartitionLaw, Leiden.refinePartitionLaw, parts_mapPartition, orders_map,
    mean_map, ← mapPartition_bot φ]
  congr 1
  funext l
  exact visitLaw_map φ.finsetCongr (mapPartition φ) h.mergeNodesSubsetLaw l ⊥ P'

end Graph.IsIso

end Leiden

end
