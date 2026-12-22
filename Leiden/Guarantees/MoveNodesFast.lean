module

public import Leiden.Guarantees.Properties

/-! # The function `MoveNodesFast`

Every evaluation of a node keeps the partition or strictly increases the quality; the queue always
empties (`exists_moveNodesFast`); at any point a node that is disconnected from the rest of its
community is in the queue (Lemma 2, `lemma2`); and no two single nodes of the final
partition can be merged with a gain (Lemma 3, `lemma3`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-! ### Orders, best communities and moves of one node -/

theorem mem_orders {α : Type*} [DecidableEq α] {S : Finset α} {l : List α} :
    l ∈ orders S ↔ l.Nodup ∧ ∀ a, a ∈ l ↔ a ∈ S := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 S.nodup_toList, fun a => by rw [h.mem_iff, mem_toList]⟩
  · rintro ⟨h, h'⟩
    exact (List.perm_ext_iff_of_nodup h S.nodup_toList).2 fun a => by rw [h', mem_toList]

theorem orders_nonempty {α : Type*} [DecidableEq α] (S : Finset α) : (orders S).Nonempty := by
  exact ⟨S.toList, by simp [orders]⟩

theorem mem_bestCommunities {P : Partition V} {v : V} {C : Finset V} :
    C ∈ bestCommunities G γ P v ↔ C ∈ insert ∅ P.parts ∧
      ∀ D ∈ insert ∅ P.parts, G.delta γ P {v} D ≤ G.delta γ P {v} C := by
  simp [bestCommunities]

theorem bestCommunities_nonempty (P : Partition V) (v : V) :
    (bestCommunities G γ P v).Nonempty := by
  obtain ⟨C, hC, h⟩ := exists_max_image (insert ∅ P.parts) (fun C => G.delta γ P {v} C)
    (insert_nonempty _ _)
  exact ⟨C, mem_bestCommunities.2 ⟨hC, h⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem Graph.weight_eq_zero_of_size {u v : V} (huv : u ≠ v) (h : G.size u = 0) :
    G.weight s(u, v) = 0 := by
  by_contra h'
  exact (G.size_pos_of_edge u v huv ((G.weight_nonneg _).lt_of_ne' h')).ne' h

/-- A node of size `0` has no edge to other nodes, so its excess with them is `0`. -/
theorem Graph.edges_eq_zero_of_size {v : V} {D : Finset V} (hv : v ∉ D) (h : G.size v = 0) :
    G.edges {v} D = 0 := by
  rw [G.edges_singleton_left hv]
  exact sum_eq_zero fun u hu => G.weight_eq_zero_of_size (fun e => hv (e ▸ hu)) h

theorem Graph.excess_eq_zero_of_size {v : V} {D : Finset V} (hv : v ∉ D) (h : G.size v = 0) :
    G.excess γ {v} D = 0 := by
  rw [Graph.excess, G.edges_eq_zero_of_size hv h, G.setSize_singleton, h]; ring

/-- A set of nodes of size `0` has no edge to a node outside it. -/
theorem Graph.edges_eq_zero_of_setSize {v : V} {D : Finset V} (hv : v ∉ D) (h : G.setSize D = 0) :
    G.edges {v} D = 0 := by
  rw [G.edges_singleton_left hv]
  refine sum_eq_zero fun u hu => ?_
  rw [Sym2.eq_swap]
  exact G.weight_eq_zero_of_size (fun e => hv (e ▸ hu))
    ((sum_eq_zero_iff_of_nonneg fun x _ => G.size_nonneg x).1 h u hu)

/-- `ΔH(v ↦ D)` for a community `D` other than that of `v`, or the empty one. -/
theorem delta_node {P : Partition V} {v : V} {D : Finset V} (hD : D ∈ insert ∅ P.parts)
    (hDv : D ≠ P.part v) :
    G.delta γ P {v} D = G.excess γ {v} D - G.excess γ {v} (P.part v \ {v}) :=
  G.delta_eq γ (part_mem' P v) (singleton_subset_iff.2 (mem_part_self' P v)) hD hDv

theorem delta_node_self (P : Partition V) (v : V) : G.delta γ P {v} (P.part v) = 0 :=
  G.delta_self γ (part_mem' P v) (singleton_subset_iff.2 (mem_part_self' P v))

theorem delta_node_empty (P : Partition V) (v : V) :
    G.delta γ P {v} ∅ = - G.excess γ {v} (P.part v \ {v}) :=
  G.delta_empty γ (part_mem' P v) (singleton_subset_iff.2 (mem_part_self' P v))

theorem notMem_of_ne_part {P : Partition V} {v : V} {D : Finset V}
    (hD : D ∈ insert ∅ P.parts) (hDv : D ≠ P.part v) : v ∉ D := by
  rcases mem_insert.1 hD with rfl | hD
  · exact notMem_empty v
  · exact fun h => hDv (part_eq hD h).symm

/-- The community of a node that moves with a gain is not its own one. -/
theorem ne_part_of_delta_pos {P : Partition V} {v : V} {D : Finset V}
    (h : 0 < G.delta γ P {v} D) : D ≠ P.part v := by
  rintro rfl
  exact h.ne' (delta_node_self P v)

theorem part_move_of_mem {P : Partition V} {S D : Finset V} {w : V} (hw : w ∈ S ∪ D) :
    (move P S D).part w = S ∪ D :=
  part_eq ((mem_parts_move ⟨w, hw⟩).2 (Or.inl rfl)) hw

theorem part_move_of_notMem {P : Partition V} {S D : Finset V} (h : (S ∪ D).Nonempty) {w : V}
    (hw : w ∉ S ∪ D) : (move P S D).part w = P.part w \ (S ∪ D) :=
  part_eq ((mem_parts_move h).2 (Or.inr ⟨P.part w, part_mem' P w,
    fun h' => hw (h' (mem_part_self' P w)), rfl⟩)) (mem_sdiff.2 ⟨mem_part_self' P w, hw⟩)

/-- When the node `u` moves to `D`, a node outside `D` keeps its community, without `u`. -/
theorem part_move_singleton {P : Partition V} {u w : V} {D : Finset V} (hD : D ∈ insert ∅ P.parts)
    (hwu : w ≠ u) (hw : w ∉ D) : (move P {u} D).part w = P.part w \ {u} := by
  rw [part_move_of_notMem ⟨u, by simp⟩ (by simp [hwu, hw])]
  ext x
  simp only [mem_sdiff, mem_union, mem_singleton, not_or]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun hx => ?_⟩⟩
  rcases mem_insert.1 hD with rfl | hD
  · exact notMem_empty x hx
  · refine hw ?_
    rw [← part_eq hD hx, mem_part_iff, eq_comm]
    exact mem_part_iff.1 h.1

/-! ### The evaluations -/

/-- An evaluation of a node keeps the partition or strictly increases the quality. -/
theorem FastStep.eq_or_lt {s t : Partition V × List V} (h : FastStep G γ s t) :
    t.1 = s.1 ∨ G.quality γ s.1 < G.quality γ t.1 := by
  cases h with
  | stay => exact Or.inl rfl
  | move hC h hN => exact Or.inr (sub_pos.1 h)

theorem quality_le_of_reflTransGen {s t : Partition V × List V}
    (h : Relation.ReflTransGen (FastStep G γ) s t) :
    t.1 = s.1 ∨ G.quality γ s.1 < G.quality γ t.1 := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ h ih =>
    rcases h.eq_or_lt with h | h
    · rwa [h]
    · rcases ih with ih | ih
      · exact Or.inr (ih ▸ h)
      · exact Or.inr (ih.trans h)

/-- `MoveNodesFast` keeps the partition or strictly increases the quality. -/
theorem MoveNodesFast.eq_or_lt {P P' : Partition V} (h : MoveNodesFast G γ P P') :
    P' = P ∨ G.quality γ P < G.quality γ P' := by
  obtain ⟨l, _, h⟩ := h
  exact quality_le_of_reflTransGen h

open Classical in
/-- From any partition and any queue, the evaluations can empty the queue. -/
theorem exists_reflTransGen_nil (G : Graph V) (γ : ℝ) (P : Partition V) (Q : List V) :
    ∃ P', Relation.ReflTransGen (FastStep G γ) (P, Q) (P', []) := by
  induction hn : #{R : Partition V | G.quality γ P < G.quality γ R} using Nat.strong_induction_on
    generalizing P Q with
  | _ n ih =>
  induction Q with
  | nil => exact ⟨P, .refl⟩
  | cons v Q ihQ =>
    obtain ⟨C, hC⟩ := bestCommunities_nonempty (G := G) (γ := γ) P v
    by_cases h : 0 < G.delta γ P {v} C
    · obtain ⟨N, hN⟩ := orders_nonempty (toVisit G v C Q)
      have hlt : G.quality γ P < G.quality γ (move P {v} C) := sub_pos.1 h
      obtain ⟨P', h'⟩ := ih _ (by
        rw [← hn]
        refine card_lt_card (ssubset_iff_of_subset ?_ |>.2 ⟨move P {v} C, by simpa using hlt,
          by simp⟩)
        intro R hR
        simp only [mem_filter, mem_univ, true_and] at hR ⊢
        exact hlt.trans hR) (move P {v} C) (Q ++ N) rfl
      exact ⟨P', .head (.move hC h hN) h'⟩
    · obtain ⟨P', h'⟩ := ihQ
      exact ⟨P', .head (.stay hC h) h'⟩

/-- The queue of `MoveNodesFast` empties, whatever the choices. -/
theorem exists_moveNodesFast (G : Graph V) (γ : ℝ) (P : Partition V) :
    ∃ P', MoveNodesFast G γ P P' := by
  obtain ⟨l, hl⟩ := orders_nonempty (univ : Finset V)
  obtain ⟨P', h⟩ := exists_reflTransGen_nil G γ P l
  exact ⟨P', l, hl, h⟩

/-- When `MoveNodesFast` keeps the partition, all nodes have been evaluated without a gain. -/
theorem MoveNodesFast.nodeOptimal {P : Partition V} (h : MoveNodesFast G γ P P) :
    NodeOptimal G γ P := by
  obtain ⟨l, hl, h⟩ := h
  suffices key : ∀ t : Partition V × List V, Relation.ReflTransGen (FastStep G γ) (P, l) t →
      t.1 = P → ∀ v, v ∈ t.2 ∨ ∀ D ∈ insert ∅ P.parts, G.delta γ P {v} D ≤ 0 from
    fun v => (key _ h rfl v).resolve_left (List.not_mem_nil)
  intro t ht
  induction ht with
  | refl => exact fun _ v => Or.inl (((mem_orders.1 hl).2 v).2 (mem_univ v))
  | tail hs hst ih =>
    intro htP v
    cases hst with
    | @stay P₀ u Q C hC hle =>
      obtain rfl : P₀ = P := htP
      rcases ih rfl v with hv | hv
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact Or.inr fun D hD => ((mem_bestCommunities.1 hC).2 D hD).trans (not_lt.1 hle)
        · exact Or.inl hv
      · exact Or.inr hv
    | move hC hlt hN =>
      have h1 := sub_pos.1 hlt
      rw [show Leiden.move _ _ _ = P from htP] at h1
      rcases quality_le_of_reflTransGen hs with h2 | h2
      · exact absurd (congrArg (G.quality γ) h2) h1.ne
      · exact absurd h1 h2.not_gt

/-- `MoveNodesFast` keeps a node optimal partition. -/
theorem NodeOptimal.eq_of_moveNodesFast {P P' : Partition V} (h : NodeOptimal G γ P)
    (h' : MoveNodesFast G γ P P') : P' = P := by
  obtain ⟨l, _, h'⟩ := h'
  suffices key : ∀ t : Partition V × List V, Relation.ReflTransGen (FastStep G γ) (P, l) t →
      t.1 = P from key _ h'
  intro t ht
  induction ht with
  | refl => rfl
  | tail _ hst ih =>
    cases hst with
    | stay => exact ih
    | @move P₀ v Q N C hC hlt hN =>
      obtain rfl : P₀ = P := ih
      exact absurd hlt (h v C (mem_bestCommunities.1 hC).1).not_gt

/-- **The first visit to all nodes is the same as in the Louvain algorithm** (`fast-first-visit`):
the first evaluations of `MoveNodesFast`, one for each node, are a round of `MoveNodes`. -/
theorem visit_moveStep_iff {P P' : Partition V} {l : List V} :
    visit (MoveStep G γ) l P P' ↔
      ∃ Q, visit (fun _ : V => FastStep G γ) l (P, l) (P', Q) := by
  suffices key : ∀ r, visit (MoveStep G γ) l P P' ↔
      ∃ Q, visit (fun _ : V => FastStep G γ) l (P, l ++ r) (P', Q) by simpa using key []
  induction l generalizing P with
  | nil => simp [visit, eq_comm]
  | cons v l ih =>
    intro r
    simp only [visit, List.cons_append]
    constructor
    · rintro ⟨P₁, ⟨C, hC, h | h⟩, h'⟩
      · obtain ⟨N, hN⟩ := orders_nonempty (toVisit G v C (l ++ r))
        obtain ⟨Q, hQ⟩ := (ih (r ++ N)).1 h'
        refine ⟨Q, (P₁, l ++ r ++ N), ?_, by rwa [List.append_assoc]⟩
        rw [h.2]
        exact .move hC h.1 hN
      · obtain ⟨Q, hQ⟩ := (ih r).1 h'
        refine ⟨Q, (P₁, l ++ r), ?_, hQ⟩
        rw [h.2]
        exact .stay hC h.1
    · rintro ⟨Q, s, hs, hQ⟩
      cases hs with
      | stay hC h => exact ⟨P, ⟨_, hC, Or.inr ⟨h, rfl⟩⟩, (ih r).2 ⟨Q, hQ⟩⟩
      | @move _ _ _ N C hC h hN =>
        rw [List.append_assoc] at hQ
        exact ⟨_, ⟨C, hC, Or.inl ⟨h, rfl⟩⟩, (ih (r ++ N)).2 ⟨Q, hQ⟩⟩

/-- The invariant behind Lemma 2, for nodes of any size: at any point of `MoveNodesFast`, a node `v`
is in the queue, or the rest of its community has size `0`, or `v` has an edge to it, or `v` has
size `0`. -/
theorem queue_invariant (hγ : 0 < γ) {P P' : Partition V} {l Q : List V} (hl : l ∈ orders univ)
    (h : Relation.ReflTransGen (FastStep G γ) (P, l) (P', Q)) (v : V) :
    v ∈ Q ∨ G.setSize (P'.part v \ {v}) = 0 ∨ 0 < G.edges {v} (P'.part v \ {v}) ∨ G.size v = 0 := by
  -- a nonnegative excess with a set is an edge, unless a size is `0`
  have hE : ∀ (v : V) (D : Finset V), 0 ≤ G.excess γ {v} D →
      G.setSize D = 0 ∨ 0 < G.edges {v} D ∨ G.size v = 0 := by
    intro v D h
    by_contra! hc
    have h1 := (G.setSize_nonneg D).lt_of_ne' hc.1
    have h2 := (G.size_nonneg v).lt_of_ne' hc.2.2
    have h3 := mul_pos hγ (mul_pos h2 h1)
    rw [Graph.excess, G.setSize_singleton] at h
    linarith [hc.2.1]
  suffices key : ∀ t : Partition V × List V, Relation.ReflTransGen (FastStep G γ) (P, l) t →
      ∀ v, v ∈ t.2 ∨ G.setSize (t.1.part v \ {v}) = 0 ∨ 0 < G.edges {v} (t.1.part v \ {v}) ∨
        G.size v = 0 from key _ h v
  intro t ht
  induction ht with
  | refl => exact fun v => Or.inl (((mem_orders.1 hl).2 v).2 (mem_univ v))
  | tail _ hst ih =>
    intro v
    cases hst with
    | @stay P₀ u Q C hC hle =>
      rcases ih v with hv | hv
      · rcases List.mem_cons.1 hv with rfl | hv
        · refine Or.inr (hE v _ ?_)
          have := ((mem_bestCommunities.1 hC).2 ∅ (mem_insert_self _ _)).trans (not_lt.1 hle)
          rw [delta_node_empty] at this
          linarith
        · exact Or.inl hv
      · exact Or.inr hv
    | @move P₀ u Q N C hC hlt hN =>
      obtain ⟨hC, hbest⟩ := mem_bestCommunities.1 hC
      have hCu := ne_part_of_delta_pos hlt
      have huC := notMem_of_ne_part hC hCu
      -- the new community of `u` is at least as good for `u` as the empty one
      have hexc : 0 ≤ G.excess γ {u} C := by
        have := hbest ∅ (mem_insert_self _ _)
        rw [delta_node_empty, delta_node hC hCu] at this
        linarith
      rcases eq_or_ne v u with rfl | hvu
      · refine Or.inr ?_
        rw [part_move_of_mem (by simp), union_sdiff_cancel_left (disjoint_singleton_left.2 huC)]
        exact hE v C hexc
      by_cases hvQ : v ∈ Q
      · exact Or.inl (List.mem_append_left _ hvQ)
      have ih := (ih v).resolve_left (by simp [hvu, hvQ])
      by_cases hvC : v ∈ C
      · -- `u` has joined the community of `v`
        have hC' : C ∈ P₀.parts := (mem_insert.1 hC).resolve_left (by rintro rfl; simp at hvC)
        rw [part_eq hC' hvC] at ih
        rw [part_move_of_mem (by simp [hvC])]
        have hset : ({u} ∪ C) \ {v} = {u} ∪ (C \ {v}) := by
          rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint (by simpa using hvu.symm)]
        have hdisj : Disjoint {u} (C \ {v}) := by simp [huC]
        rw [hset]
        refine Or.inr ?_
        rcases ih with ih | ih | ih
        · by_cases hv0 : G.size v = 0
          · exact Or.inr (Or.inr hv0)
          rcases hE u C hexc with h | h | h
          · refine absurd ?_ hv0
            exact (sum_eq_zero_iff_of_nonneg fun x _ => G.size_nonneg x).1 h v hvC
          · refine Or.inr (Or.inl (lt_of_lt_of_le ?_ (G.edges_mono_right subset_union_left)))
            have hins : C = {v} ∪ (C \ {v}) := by
              rw [union_sdiff_of_subset (singleton_subset_iff.2 hvC)]
            rw [hins, G.edges_union_right disjoint_sdiff (by rw [← hins]; simpa using huC),
              G.edges_eq_zero_of_setSize (by simp [huC]) ih, add_zero, G.edges_comm] at h
            exact h
          · refine Or.inl ?_
            rw [G.setSize_union hdisj, G.setSize_singleton, h, ih, add_zero]
        · exact Or.inr (Or.inl (ih.trans_le (G.edges_mono_right subset_union_right)))
        · exact Or.inr (Or.inr ih)
      · -- `u` has not joined the community of `v`
        rw [part_move_singleton hC hvu hvC]
        by_cases hw : 0 < G.weight s(v, u)
        · refine Or.inl (List.mem_append_right _ (((mem_orders.1 hN).2 v).2 ?_))
          simp [toVisit, hw, hvu, hvC, hvQ]
        have hw : G.weight s(v, u) = 0 := le_antisymm (not_lt.1 hw) (G.weight_nonneg _)
        have hset : (P₀.part v \ {u}) \ {v} = (P₀.part v \ {v}) \ {u} := by
          rw [sdiff_sdiff_comm]
        rw [hset]
        refine Or.inr ?_
        rcases ih with ih | ih | ih
        · refine Or.inl (le_antisymm ?_ (G.setSize_nonneg _))
          rw [← ih]
          exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun x _ _ => G.size_nonneg x
        · refine Or.inr (Or.inl ?_)
          rw [G.edges_singleton_left (by simp)] at ih ⊢
          refine ih.trans_eq (sum_subset sdiff_subset fun x hx hx' => ?_).symm
          obtain rfl : x = u := by simpa [mem_sdiff.1 hx] using hx'
          exact hw
        · exact Or.inr (Or.inr ih)

/-- **Lemma 2** (`lem:move_nodes_fast1`): at any point of `MoveNodesFast`, a node `v` is in the
queue, or is alone in its community, or has an edge to the rest of its community. The paper does not
state that the nodes have positive sizes: a node of size `0`, such as an isolated node for
modularity, has no gain in leaving a community. Nor does its proof say why a node `u` without an
edge to `v` does not join `v` when `v` is alone, which would disconnect `v` from its community: the
empty community is better for `u`, since `-γ ‖u‖ ‖v‖ < 0`. -/
theorem lemma2 (hpos : ∀ v, 0 < G.size v) (hγ : 0 < γ) {P P' : Partition V}
    {l Q : List V} (hl : l ∈ orders univ)
    (h : Relation.ReflTransGen (FastStep G γ) (P, l) (P', Q)) (v : V) :
    v ∈ Q ∨ #(P'.part v) = 1 ∨ 0 < G.edges {v} (P'.part v \ {v}) := by
  rcases queue_invariant hγ hl h v with h | h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    have h0 : P'.part v \ {v} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => (hpos x).ne' ?_
      exact (sum_eq_zero_iff_of_nonneg fun x _ => G.size_nonneg x).1 h x hx
    rw [subset_antisymm (sdiff_eq_empty_iff_subset.1 h0)
      (singleton_subset_iff.2 (mem_part_self' P' v)), card_singleton]
  · exact Or.inr (Or.inr h)
  · exact absurd h (hpos v).ne'

/-- The invariant behind Lemma 3: at any point of `MoveNodesFast`, of two nodes alone in their
communities, one is in the queue or they cannot be merged with a gain. In the paper's words, take
the last evaluation after which both are alone. If it moved one of them, then to the empty
community, rather than to the other one. If it moved another node `u` out of the community `{u, v}`,
then `v` is in the queue: as a neighbour of `u`, or by Lemma 2. The first case includes a move of
`v` out of `{v, w}`, which leaves both alone at once. -/
theorem singleton_invariant (hγ : 0 < γ) {P P' : Partition V} {l Q : List V} (hl : l ∈ orders univ)
    (h : Relation.ReflTransGen (FastStep G γ) (P, l) (P', Q)) {v w : V} (hvw : v ≠ w)
    (hv : {v} ∈ P'.parts) (hw : {w} ∈ P'.parts) : v ∈ Q ∨ w ∈ Q ∨ G.excess γ {v} {w} ≤ 0 := by
  suffices key : ∀ t : Partition V × List V, Relation.ReflTransGen (FastStep G γ) (P, l) t →
      ∀ v w, v ≠ w → t.1.part v = {v} → t.1.part w = {w} →
        v ∈ t.2 ∨ w ∈ t.2 ∨ G.excess γ {v} {w} ≤ 0 from
    key _ h v w hvw (part_eq hv (mem_singleton_self v)) (part_eq hw (mem_singleton_self w))
  intro t ht
  induction ht with
  | refl => exact fun v _ _ _ _ => Or.inl (((mem_orders.1 hl).2 v).2 (mem_univ v))
  | @tail s t hs hst ih =>
    -- a node that is evaluated and is alone afterwards, and another node alone before or after
    cases hst with
    | @stay P₀ u Q C hC hle =>
      have stay : ∀ w, u ≠ w → P₀.part u = {u} → P₀.part w = {w} → G.excess γ {u} {w} ≤ 0 := by
        intro w huw hu hw
        have hwm : {w} ∈ P₀.parts := hw ▸ part_mem' P₀ w
        have := ((mem_bestCommunities.1 hC).2 {w} (mem_insert_of_mem hwm)).trans (not_lt.1 hle)
        rwa [delta_node (mem_insert_of_mem hwm) (by rw [hu]; simpa using huw.symm), hu,
          sdiff_self, bot_eq_empty, G.excess_empty_right, sub_zero] at this
      intro v w hvw hv hw
      rcases eq_or_ne v u with rfl | hvu
      · exact Or.inr (Or.inr (stay w hvw hv hw))
      rcases eq_or_ne w u with rfl | hwu
      · exact Or.inr (Or.inr (G.excess_comm γ _ _ ▸ stay v hvw.symm hw hv))
      · simpa [hvu, hwu] using ih v w hvw hv hw
    | @move P₀ u Q N C hC hlt hN =>
      obtain ⟨hC, hbest⟩ := mem_bestCommunities.1 hC
      have hCu := ne_part_of_delta_pos hlt
      have huC := notMem_of_ne_part hC hCu
      -- the node `u` has moved, and is alone: it preferred the empty community to `{w}`
      have moved : ∀ w, u ≠ w → (Leiden.move P₀ {u} C).part u = {u} →
          (Leiden.move P₀ {u} C).part w = {w} → G.excess γ {u} {w} ≤ 0 := by
        intro w huw hu hw
        rw [part_move_of_mem (by simp)] at hu
        obtain rfl : C = ∅ := by
          refine eq_empty_of_forall_notMem fun x hx => huC ?_
          have : x ∈ ({u} : Finset V) := hu ▸ mem_union_right _ hx
          rwa [mem_singleton.1 this] at hx
        rw [part_move_singleton hC huw.symm (notMem_empty w)] at hw
        by_cases huw' : u ∈ P₀.part w
        · -- `u` has left the community `{u, w}`
          have hpart : P₀.part u = P₀.part w := mem_part_iff.1 huw'
          rw [delta_node_empty, hpart, hw] at hlt
          linarith
        · rw [sdiff_singleton_eq_erase, erase_eq_of_notMem huw'] at hw
          have hwm : {w} ∈ P₀.parts := hw ▸ part_mem' P₀ w
          have := hbest {w} (mem_insert_of_mem hwm)
          rw [delta_node (mem_insert_of_mem hwm) (by
            intro e; exact huw (mem_singleton.1 (e ▸ mem_part_self' P₀ u : u ∈ ({w} : Finset V)))),
            delta_node_empty] at this
          linarith
      -- another node `v` that `u` has left alone is in the queue
      have left : ∀ v w, v ≠ w → v ≠ u → (Leiden.move P₀ {u} C).part v = {v} →
          P₀.part v = {v} ∨ v ∈ Q ++ N ∨ G.excess γ {v} {w} ≤ 0 := by
        intro v w hvw hvu hv
        have hvC : v ∉ C := by
          intro hvC
          rw [part_move_of_mem (by simp [hvC])] at hv
          have : u ∈ ({v} : Finset V) := hv ▸ mem_union_left _ (mem_singleton_self u)
          exact hvu (mem_singleton.1 this).symm
        rw [part_move_singleton hC hvu hvC] at hv
        by_cases huv : u ∈ P₀.part v
        · refine Or.inr ?_
          by_cases hvQ : v ∈ Q
          · exact Or.inl (List.mem_append_left _ hvQ)
          by_cases he : 0 < G.weight s(v, u)
          · refine Or.inl (List.mem_append_right _ (((mem_orders.1 hN).2 v).2 ?_))
            simp [toVisit, he, hvu, hvC, hvQ]
          have he : G.weight s(v, u) = 0 := le_antisymm (not_lt.1 he) (G.weight_nonneg _)
          have hrest : P₀.part v \ {v} = {u} := by
            ext x
            simp only [mem_sdiff, mem_singleton]
            constructor
            · rintro ⟨hx, hxv⟩
              by_contra hxu
              exact hxv (mem_singleton.1 (hv ▸ mem_sdiff.2 ⟨hx, by simpa using hxu⟩))
            · rintro rfl
              exact ⟨huv, hvu.symm⟩
          rcases queue_invariant hγ hl hs v with h | h | h | h
          · exact absurd h (by simp [hvu, hvQ])
          · -- a node `u` of size `0` has nothing to gain
            rw [hrest, G.setSize_singleton] at h
            rw [delta_node hC hCu, G.excess_eq_zero_of_size huC h,
              G.excess_eq_zero_of_size (by simp) h, sub_zero] at hlt
            exact absurd hlt (lt_irrefl 0)
          · rw [hrest, G.edges_singleton_singleton hvu, he] at h
            exact absurd h (lt_irrefl 0)
          · exact Or.inr (G.excess_eq_zero_of_size (by simpa using hvw) h).le
        · rw [sdiff_singleton_eq_erase, erase_eq_of_notMem huv] at hv
          exact Or.inl hv
      intro v w hvw hv hw
      rcases eq_or_ne v u with rfl | hvu
      · exact Or.inr (Or.inr (moved w hvw hv hw))
      rcases eq_or_ne w u with rfl | hwu
      · exact Or.inr (Or.inr (G.excess_comm γ _ _ ▸ moved v hvw.symm hw hv))
      rcases left v w hvw hvu hv with hv | hv | hv
      · rcases left w v hvw.symm hwu hw with hw | hw | hw
        · rcases ih v w hvw hv hw with h | h | h
          · exact Or.inl (List.mem_append_left _ (List.mem_of_ne_of_mem hvu h))
          · exact Or.inr (Or.inl (List.mem_append_left _ (List.mem_of_ne_of_mem hwu h)))
          · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl hw)
        · exact Or.inr (Or.inr (G.excess_comm γ _ _ ▸ hw))
      · exact Or.inl hv
      · exact Or.inr (Or.inr hv)

/-- **Lemma 3** (`lem:move_nodes_fast2`): in the partition returned by `MoveNodesFast`, two
communities of one node each cannot be merged with a gain.

Departure from the paper: the paper uses Lemma 2, which needs nodes of positive size. The proof
(`singleton_invariant`) uses instead the invariant behind Lemma 2 for nodes of any size
(`queue_invariant`), so that Lemma 3 and Theorem 4 also hold with isolated nodes for modularity. -/
theorem lemma3 (hγ : 0 < γ) {P P' : Partition V} (h : MoveNodesFast G γ P P')
    {C D : Finset V} (hC : C ∈ P'.parts) (hD : D ∈ P'.parts) (hC1 : #C = 1) (hD1 : #D = 1) :
    G.delta γ P' C D = G.delta γ P' D C ∧ G.delta γ P' C D ≤ 0 := by
  refine ⟨G.delta_part_comm γ hC hD, ?_⟩
  obtain ⟨v, rfl⟩ := card_eq_one.1 hC1
  obtain ⟨w, rfl⟩ := card_eq_one.1 hD1
  rcases eq_or_ne v w with rfl | hvw
  · exact (G.delta_self γ hC Subset.rfl).le
  obtain ⟨l, hl, h⟩ := h
  rw [G.delta_part γ hC hD (by simpa using hvw.symm)]
  simpa using singleton_invariant hγ hl h hvw hC hD

end Leiden

end
