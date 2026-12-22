module

public import Leiden.Guarantees.MoveNodesFast

/-! # The refinement phase

`RefinePartition(G, P)` refines `P` (`RefinePartition.le`), and each of its communities is made by
adding nodes one at a time (`RefinePartition.grown`): a node `u` joins a set `C` only if
`E(u, C) ≥ γ ‖u‖ ‖C‖` and `C` is well connected within its community of `P`. -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- A set of nodes built by `MergeNodesSubset` within `S`: single nodes, to which nodes `u` are
added one at a time with `E(u, C) ≥ γ ‖u‖ ‖C‖`, each time to a set `C` that is well connected within
`S`. It is the sequence `S₁, …, S_k` of the proofs of Theorems 5 and 6. -/
inductive Grown (G : Graph V) (γ : ℝ) (S : Finset V) : Finset V → Prop
  | single {v : V} (hv : v ∈ S) : Grown G γ S {v}
  | add {C : Finset V} {u : V} (hC : Grown G γ S C) (hu : u ∈ S) (huC : u ∉ C)
      (hwell : 0 ≤ G.excess γ C (S \ C)) (h : 0 ≤ G.excess γ {u} C) : Grown G γ S (insert u C)

/-! ### Runs over a list -/

theorem visit_append {α σ : Type*} {step : α → σ → σ → Prop} {l l' : List α} {s t : σ} :
    visit step (l ++ l') s t ↔ ∃ m, visit step l s m ∧ visit step l' m t := by
  induction l generalizing s with
  | nil => simp [visit]
  | cons a l ih =>
    simp only [List.cons_append, visit, ih]
    exact ⟨fun ⟨s', h, m, h₁, h₂⟩ => ⟨m, ⟨s', h, h₁⟩, h₂⟩,
      fun ⟨m, ⟨s', h, h₁⟩, h₂⟩ => ⟨s', h, m, h₁, h₂⟩⟩

theorem visit_singleton {α σ : Type*} {step : α → σ → σ → Prop} {a : α} {s t : σ} :
    visit step [a] s t ↔ step a s t := by simp [visit]

/-- A property that every step keeps holds at the end of a run. -/
theorem visit_induction {α σ : Type*} {step : α → σ → σ → Prop} (I : σ → Prop) {l : List α}
    (hstep : ∀ a ∈ l, ∀ s s', I s → step a s s' → I s') {s t : σ} (hs : I s)
    (h : visit step l s t) : I t := by
  induction l generalizing s with
  | nil => exact h ▸ hs
  | cons a l ih =>
    obtain ⟨s', h₁, h₂⟩ := h
    exact ih (fun b hb => hstep b (List.mem_cons_of_mem a hb))
      (hstep a List.mem_cons_self s s' hs h₁) h₂

theorem visit_refl {α σ : Type*} {step : α → σ → σ → Prop} {l : List α} {s : σ}
    (h : ∀ a ∈ l, step a s s) : visit step l s s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact ⟨s, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem a hb)⟩

/-! ### The merger of a node with a community -/

theorem mem_candidates {S : Finset V} {v : V} :
    v ∈ candidates G γ S ↔ v ∈ S ∧ 0 ≤ G.excess γ {v} (S \ {v}) := by
  simp only [candidates, mem_filter]
  exact and_congr_right fun hv => G.wellConnected_iff γ (singleton_subset_iff.2 hv)

theorem mem_targets {S C : Finset V} {P : Partition V} :
    C ∈ targets G γ S P ↔ C ∈ P.parts ∧ C ⊆ S ∧ 0 ≤ G.excess γ C (S \ C) := by
  simp only [targets, mem_filter]
  exact and_congr_right fun _ => and_congr_right fun h => G.wellConnected_iff γ h

theorem delta_single {P : Partition V} {v : V} {C : Finset V} (hv : {v} ∈ P.parts)
    (hC : C ∈ P.parts) (hvC : C ≠ {v}) : G.delta γ P {v} C = G.excess γ {v} C :=
  G.delta_part γ hv hC hvC

/-- The communities after the merger of a node alone in its community with the community `C`. -/
theorem parts_move_single {P : Partition V} {v : V} {C : Finset V} (hv : {v} ∈ P.parts)
    (hC : C ∈ P.parts) (hvC : C ≠ {v}) :
    (move P {v} C).parts = insert (insert v C) ((P.parts.erase {v}).erase C) := by
  rw [parts_move hv Subset.rfl (singleton_nonempty v) (mem_insert_of_mem hC) hvC, sdiff_self,
    bot_eq_empty, erase_singleton, union_empty, insert_eq v C]

/-- A visited node may always stay in its community. -/
theorem mergeStep_refl {S : Finset V} {v : V} (hv : v ∈ candidates G γ S) (P : Partition V) :
    MergeStep G γ S v P P := by
  by_cases h : {v} ∈ P.parts
  · have hv := mem_candidates.1 hv
    exact Or.inl ⟨h, {v}, mem_targets.2 ⟨h, singleton_subset_iff.2 hv.1, hv.2⟩,
      (G.delta_self γ h Subset.rfl).ge, (move_self h Subset.rfl).symm⟩
  · exact Or.inr ⟨h, rfl⟩

theorem mergeNodesSubset_refl (S : Finset V) (P : Partition V) : MergeNodesSubset G γ S P P := by
  obtain ⟨l, hl⟩ := orders_nonempty (candidates G γ S)
  exact ⟨l, hl, visit_refl fun v hv => mergeStep_refl (((mem_orders.1 hl).2 v).1 hv) P⟩

/-! ### The refined partition -/

/-- Every community of the refined partition is inside a community of the partition, and is built by
adding nodes one at a time. -/
theorem RefinePartition.exists_grown {P R : Partition V} (h : RefinePartition G γ P R) :
    ∀ A ∈ R.parts, ∃ C ∈ P.parts, A ⊆ C ∧ Grown G γ C A := by
  obtain ⟨l, hl, h⟩ := h
  refine visit_induction
    (fun Q : Partition V => ∀ A ∈ Q.parts, ∃ C ∈ P.parts, A ⊆ C ∧ Grown G γ C A)
    (fun S hS Q Q' hQ hQ' => ?_) (fun A hA => ?_) h
  · obtain ⟨l', hl', h'⟩ := hQ'
    have hS := ((mem_orders.1 hl).2 S).1 hS
    refine visit_induction (fun Q : Partition V => ∀ A ∈ Q.parts, ∃ C ∈ P.parts,
      A ⊆ C ∧ Grown G γ C A) (fun v hv Q Q' hQ hQ' => ?_) hQ h'
    have hv := (mem_candidates.1 (((mem_orders.1 hl').2 v).1 hv)).1
    rcases hQ' with ⟨hvQ, C, hC, hd, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨hC, hCS, hwell⟩ := mem_targets.1 hC
      rcases eq_or_ne C {v} with rfl | hvC
      · rwa [move_self hC Subset.rfl]
      intro A hA
      rw [parts_move_single hvQ hC hvC, mem_insert, mem_erase, mem_erase] at hA
      rcases hA with rfl | ⟨_, _, hA⟩
      · refine ⟨S, hS, insert_subset hv hCS, .add ?_ hv ?_ hwell ?_⟩
        · obtain ⟨S', hS', hCS', hg⟩ := hQ C hC
          obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hC
          rwa [← part_eq hS (hCS hx), part_eq hS' (hCS' hx)]
        · exact fun h => hvC (by rw [← part_eq hC h, part_eq hvQ (mem_singleton_self v)])
        · rwa [delta_single hvQ hC hvC] at hd
      · exact hQ A hA
    · exact hQ
  · obtain ⟨v, -, rfl⟩ := by simpa using Finpartition.mem_bot_iff.1 hA
    exact ⟨P.part v, part_mem' P v, singleton_subset_iff.2 (mem_part_self' P v),
      .single (mem_part_self' P v)⟩

/-- The refined partition refines the partition. -/
theorem RefinePartition.le {P R : Partition V} (h : RefinePartition G γ P R) : R ≤ P :=
  fun A hA => let ⟨C, hC, hAC, _⟩ := h.exists_grown A hA; ⟨C, hC, hAC⟩

/-- Every community of the refined partition is built by adding nodes one at a time. -/
theorem RefinePartition.grown {P R : Partition V} (h : RefinePartition G γ P R) {A C : Finset V}
    (hA : A ∈ R.parts) (hC : C ∈ P.parts) (hAC : A ⊆ C) : Grown G γ C A := by
  obtain ⟨C', hC', hAC', hg⟩ := h.exists_grown A hA
  obtain ⟨x, hx⟩ := R.nonempty_of_mem_parts hA
  rwa [← part_eq hC (hAC hx), part_eq hC' (hAC' hx)]

/-- The refined partition may consist of single nodes. -/
theorem refinePartition_bot (G : Graph V) (γ : ℝ) (P : Partition V) : RefinePartition G γ P ⊥ := by
  obtain ⟨l, hl⟩ := orders_nonempty P.parts
  exact ⟨l, hl, visit_refl fun S _ => mergeNodesSubset_refl S ⊥⟩

/-- If `MergeNodesSubset` can lead from the partition into single nodes to `R` within a community of
`P`, so can `RefinePartition`: the nodes of the other communities may all stay alone. -/
theorem MergeNodesSubset.refinePartition {P R : Partition V} {C : Finset V} (hC : C ∈ P.parts)
    (h : MergeNodesSubset G γ C ⊥ R) : RefinePartition G γ P R := by
  refine ⟨C :: (P.parts.erase C).toList, mem_orders.2 ⟨?_, fun A => ?_⟩, R, h,
    visit_refl fun S _ => mergeNodesSubset_refl S R⟩
  · simp [nodup_toList]
  · by_cases h : A = C <;> simp [h, hC]

/-- When every node of a community with several nodes is well connected to the rest of it, the
refinement can merge two of its nodes. -/
theorem NodeOptimal.exists_refinePartition_ne_bot {P : Partition V} (h : NodeOptimal G γ P)
    (hP : P ≠ ⊥) : ∃ R, RefinePartition G γ P R ∧ R ≠ ⊥ := by
  have hwell : ∀ v, 0 ≤ G.excess γ {v} (P.part v \ {v}) := fun v => by
    have := h v ∅ (mem_insert_self _ _)
    rw [delta_node_empty] at this
    linarith
  obtain ⟨v, hv⟩ : ∃ v, P.part v ≠ {v} := by
    by_contra! hc
    refine hP (eq_of_parts_subset fun A hA => ?_)
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hA
    rw [← part_eq hA hv, hc v]
    exact Finpartition.mem_bot_iff.2 ⟨v, mem_univ v, rfl⟩
  have hne : (P.part v \ {v}).Nonempty := by
    rw [← ne_empty_iff_nonempty, ne_eq, sdiff_eq_empty_iff_subset]
    exact fun h' => hv (subset_antisymm h' (singleton_subset_iff.2 (mem_part_self' P v)))
  obtain ⟨u, hu, huv⟩ : ∃ u ∈ P.part v \ {v}, 0 ≤ G.excess γ {v} {u} := by
    by_contra! hc
    refine (sum_neg hc hne).not_ge ((hwell v).trans_eq ?_)
    rw [G.excess_eq_sum γ disjoint_sdiff, sum_singleton]
    refine sum_congr rfl fun u hu => ?_
    rw [G.excess_eq_sum γ (by simpa [eq_comm] using (mem_sdiff.1 hu).2)]
    simp
  obtain ⟨huP, huv'⟩ : P.part u = P.part v ∧ u ≠ v := by
    simpa [mem_part_iff] using hu
  have hvc : v ∈ candidates G γ (P.part v) := mem_candidates.2 ⟨mem_part_self' P v, hwell v⟩
  have hbot : ∀ x : V, {x} ∈ (⊥ : Partition V).parts :=
    fun x => Finpartition.mem_bot_iff.2 ⟨x, mem_univ x, rfl⟩
  have hvu : ({u} : Finset V) ≠ {v} := by simpa using huv'
  refine ⟨move ⊥ {v} {u}, MergeNodesSubset.refinePartition (part_mem' P v)
    ⟨v :: ((candidates G γ (P.part v)).erase v).toList, mem_orders.2 ⟨by simp [nodup_toList],
      fun x => ?_⟩, _, Or.inl ⟨hbot v, {u}, mem_targets.2 ⟨hbot u, ?_, huP ▸ hwell u⟩, ?_, rfl⟩,
      visit_refl fun x hx => mergeStep_refl (mem_of_mem_erase (mem_toList.1 hx)) _⟩, fun he => ?_⟩
  · by_cases hx : x = v <;> simp [hx, hvc]
  · exact singleton_subset_iff.2 (mem_sdiff.1 hu).1
  · rwa [delta_single (hbot v) (hbot u) hvu]
  · have : insert v {u} ∈ (⊥ : Partition V).parts := by
      rw [← he, parts_move_single (hbot v) (hbot u) hvu]
      exact mem_insert_self _ _
    obtain ⟨x, -, hx⟩ := Finpartition.mem_bot_iff.1 this
    have hvx : v ∈ ({x} : Finset V) := hx ▸ mem_insert_self v _
    have hux : u ∈ ({x} : Finset V) := hx ▸ mem_insert_of_mem (mem_singleton_self u)
    exact huv' ((mem_singleton.1 hux).trans (mem_singleton.1 hvx).symm)

end Leiden

end
