module

public import Leiden.Basic.Order.EventuallyConst
public import Leiden.Guarantees.StableIteration

/-! # The guarantees of the Louvain algorithm

`MoveNodes` returns a node optimal partition (`MoveNodes.nodeOptimal`), so each iteration of the
Louvain algorithm returns a `γ`-separated partition (`louvain_separated`). A stable partition is
node optimal (`louvain_nodeOptimal`) and stays stable (`louvain_stable`), and the iterations reach
one (`louvain_converges`). Aggregation never splits a community (`LouvainIteration.exists_le`),
which is why a disconnected community is not repaired. From every partition the algorithm can stop
(`exists_moveNodes`, `exists_louvainIteration`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- The visit of a node keeps the partition when no move of the node is a gain, and strictly
increases the quality otherwise. -/
theorem MoveStep.eq_or_lt {v : V} {P P' : Partition V} (h : MoveStep G γ v P P') :
    (P' = P ∧ ∀ D ∈ insert ∅ P.parts, G.delta γ P {v} D ≤ 0) ∨
      G.quality γ P < G.quality γ P' := by
  obtain ⟨C, hC, ⟨h0, rfl⟩ | ⟨h0, rfl⟩⟩ := h
  · exact Or.inr (sub_pos.1 h0)
  · exact Or.inl ⟨rfl, fun D hD => ((mem_bestCommunities.1 hC).2 D hD).trans (not_lt.1 h0)⟩

/-- A round of visits keeps the partition when no move of a visited node is a gain, and strictly
increases the quality otherwise. -/
theorem visit_moveStep_eq_or_lt {l : List V} {P P' : Partition V}
    (h : visit (MoveStep G γ) l P P') :
    (P' = P ∧ ∀ v ∈ l, ∀ D ∈ insert ∅ P.parts, G.delta γ P {v} D ≤ 0) ∨
      G.quality γ P < G.quality γ P' := by
  induction l generalizing P with
  | nil => exact Or.inl ⟨h, by simp⟩
  | cons v l ih =>
    obtain ⟨P₁, h1, h2⟩ := h
    rcases h1.eq_or_lt with ⟨rfl, hv⟩ | hlt
    · rcases ih h2 with ⟨rfl, hl⟩ | hlt
      · exact Or.inl ⟨rfl, List.forall_mem_cons.2 ⟨hv, hl⟩⟩
      · exact Or.inr hlt
    · rcases ih h2 with ⟨rfl, -⟩ | hlt'
      · exact Or.inr hlt
      · exact Or.inr (hlt.trans hlt')

/-- From every partition, a round of visits has a possible output. -/
theorem exists_visit_moveStep (G : Graph V) (γ : ℝ) (l : List V) (P : Partition V) :
    ∃ P', visit (MoveStep G γ) l P P' := by
  induction l generalizing P with
  | nil => exact ⟨P, rfl⟩
  | cons v l ih =>
    obtain ⟨C, hC⟩ := bestCommunities_nonempty (G := G) (γ := γ) P v
    by_cases h : 0 < G.delta γ P {v} C
    · obtain ⟨P', hP'⟩ := ih (move P {v} C)
      exact ⟨P', _, ⟨C, hC, Or.inl ⟨h, rfl⟩⟩, hP'⟩
    · obtain ⟨P', hP'⟩ := ih P
      exact ⟨P', _, ⟨C, hC, Or.inr ⟨h, rfl⟩⟩, hP'⟩

/-- **`MoveNodes` returns a node optimal partition** (`move-nodes-optimal`). -/
theorem MoveNodes.nodeOptimal {P P' : Partition V} (h : MoveNodes G γ P P') :
    NodeOptimal G γ P' := by
  induction h with
  | stop hl h hq =>
    obtain ⟨rfl, hv⟩ := (visit_moveStep_eq_or_lt h).resolve_right hq
    exact fun v => hv v (((mem_orders.1 hl).2 v).2 (mem_univ v))
  | again _ _ _ _ ih => exact ih

theorem MoveNodes.eq_or_lt {P P' : Partition V} (h : MoveNodes G γ P P') :
    P' = P ∨ G.quality γ P < G.quality γ P' := by
  induction h with
  | stop _ h hq => exact Or.inl ((visit_moveStep_eq_or_lt h).resolve_right hq).1
  | again _ _ hq _ ih =>
    rcases ih with rfl | h
    · exact Or.inr hq
    · exact Or.inr (hq.trans h)

/-- A round of visits followed by a local moving phase is a local moving phase. -/
theorem MoveNodes.of_visit {P P' P'' : Partition V} {l : List V} (hl : l ∈ orders univ)
    (h : visit (MoveStep G γ) l P P') (h' : MoveNodes G γ P' P'') : MoveNodes G γ P P'' := by
  rcases visit_moveStep_eq_or_lt h with ⟨rfl, -⟩ | hlt
  · exact h'
  · exact .again hl h hlt h'

theorem NodeOptimal.moveNodes_iff {P P' : Partition V} (h : NodeOptimal G γ P) :
    MoveNodes G γ P P' ↔ P' = P := by
  have key : ∀ (l : List V) (P' : Partition V), visit (MoveStep G γ) l P P' → P' = P := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons v l ih =>
      rintro P' ⟨P₁, ⟨C, hC, ⟨h0, -⟩ | ⟨-, rfl⟩⟩, h2⟩
      · exact absurd h0 (h v C (mem_bestCommunities.1 hC).1).not_gt
      · exact ih P' h2
  constructor
  · intro h'
    cases h' with
    | stop _ h1 _ => exact key _ _ h1
    | again _ h1 hq _ => exact absurd (key _ _ h1 ▸ hq) (lt_irrefl _)
  · rintro rfl
    obtain ⟨l, hl⟩ := orders_nonempty (univ : Finset V)
    obtain ⟨Q, hQ⟩ := exists_visit_moveStep G γ l P'
    obtain rfl := key _ _ hQ
    exact .stop hl hQ (lt_irrefl _)

/-- **The local moving phase can stop**, from every partition: each round but the last strictly
increases the quality, and there are finitely many partitions. -/
theorem exists_moveNodes (G : Graph V) (γ : ℝ) (P : Partition V) : ∃ P', MoveNodes G γ P P' := by
  obtain ⟨l, hl⟩ := orders_nonempty (univ : Finset V)
  have : IsTrans (Partition V) fun P Q => G.quality γ Q < G.quality γ P :=
    ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
  have : Std.Irrefl fun P Q : Partition V => G.quality γ Q < G.quality γ P :=
    ⟨fun _ => lt_irrefl _⟩
  induction P using (Finite.wellFounded_of_trans_of_irrefl
    fun P Q : Partition V => G.quality γ Q < G.quality γ P).induction with | _ P ih
  obtain ⟨P₁, h1⟩ := exists_visit_moveStep G γ l P
  by_cases hq : G.quality γ P < G.quality γ P₁
  · obtain ⟨P', h'⟩ := ih P₁ hq
    exact ⟨P', .again hl h1 hq h'⟩
  · exact ⟨P₁, .stop hl h1 hq⟩

theorem card_parts_bot : #(⊥ : Partition V).parts = Fintype.card V := by
  rw [Finpartition.card_bot, card_univ]

/-- A node optimal partition into single nodes is `γ`-separated. -/
theorem NodeOptimal.separated_bot (h : NodeOptimal G γ ⊥) : Separated G γ ⊥ := by
  intro C hC D hD
  obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.1 hC
  exact h v D (mem_insert_of_mem hD)

/-- The partition into single nodes of the aggregate graph of a `γ`-separated partition is
`γ`-separated and node optimal. -/
theorem Separated.aggregate_bot {P : Partition V} (h : Separated G γ P) :
    Separated (G.aggregate P) γ ⊥ ∧ NodeOptimal (G.aggregate P) γ ⊥ := by
  have key : Separated (G.aggregate P) γ ⊥ := by
    intro C hC D hD
    obtain ⟨A, -, rfl⟩ := Finpartition.mem_bot_iff.1 hC
    obtain ⟨B, -, rfl⟩ := Finpartition.mem_bot_iff.1 hD
    rw [Graph.delta_aggregate, flatten_bot, flat_singleton, flat_singleton]
    exact h A A.2 B B.2
  refine ⟨key, fun A D hD => ?_⟩
  have hA : {A} ∈ (⊥ : Partition P.parts).parts := Finpartition.mem_bot_iff.2 ⟨A, mem_univ A, rfl⟩
  rcases mem_insert.1 hD with rfl | hD
  · rw [Graph.delta_empty _ _ hA Subset.rfl, sdiff_eq_empty_iff_subset.2 Subset.rfl,
      Graph.excess_empty_right, neg_zero]
  · exact key _ hA D hD

/-- **Each iteration of the Louvain algorithm returns a `γ`-separated partition**
(`louvain-separated`). -/
theorem louvain_separated {P P' : Partition V} (h : LouvainIteration γ G P P') :
    Separated G γ P' := by
  induction h with
  | done h hdone =>
    obtain rfl := eq_bot_of_card_parts hdone
    exact h.nodeOptimal.separated_bot
  | aggregate _ _ _ ih =>
    intro C hC D hD
    obtain ⟨𝒞, h𝒞, rfl⟩ := mem_parts_flatten.1 hC
    obtain ⟨𝒟, h𝒟, rfl⟩ := mem_parts_flatten.1 hD
    rw [← Graph.delta_aggregate]
    exact ih 𝒞 h𝒞 𝒟 h𝒟

/-- An iteration of the Louvain algorithm keeps the partition or strictly increases the quality
(`louvain-strict`). -/
theorem LouvainIteration.eq_or_lt {P P' : Partition V} (h : LouvainIteration γ G P P') :
    P' = P ∨ G.quality γ P < G.quality γ P' := by
  induction h with
  | done h _ => exact h.eq_or_lt
  | aggregate h _ _ ih =>
    have h2 := h.eq_or_lt
    rcases ih with rfl | hlt
    · rwa [flatten_bot]
    · rw [Graph.quality_aggregate_bot, ← Graph.quality_flatten] at hlt
      rcases h2 with rfl | hlt'
      · exact Or.inr hlt
      · exact Or.inr (hlt'.trans hlt)

/-- An iteration of the Louvain algorithm starts with a local moving phase, and its later levels do
not decrease the quality. -/
theorem LouvainIteration.exists_moveNodes_le {P P' : Partition V} (h : LouvainIteration γ G P P') :
    ∃ P₁, MoveNodes G γ P P₁ ∧ P₁ ≤ P' ∧ G.quality γ P₁ ≤ G.quality γ P' := by
  cases h with
  | done h _ => exact ⟨P', h, le_rfl, le_rfl⟩
  | @aggregate _ _ _ _ _ P₁ Q h _ hQ =>
    refine ⟨P₁, h, ?_, ?_⟩
    · intro A hA
      refine ⟨flat (Q.part ⟨A, hA⟩), mem_parts_flatten.2 ⟨_, part_mem' _ _, rfl⟩, ?_⟩
      exact subset_biUnion_of_mem Subtype.val (mem_part_self' Q ⟨A, hA⟩)
    · rw [Graph.quality_flatten, ← Graph.quality_aggregate_bot]
      rcases hQ.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact hlt.le

/-- **A stable partition of the Louvain algorithm is node optimal** (`louvain-node-optimal`). -/
theorem louvain_nodeOptimal {P : Partition V} (h : LouvainIteration γ G P P) :
    NodeOptimal G γ P := by
  obtain ⟨P₁, h1, -, hq⟩ := h.exists_moveNodes_le
  rcases h1.eq_or_lt with rfl | hlt
  · exact h1.nodeOptimal
  · exact absurd hlt hq.not_gt

/-- If `MoveNodes` returns a `γ`-separated partition, so does the iteration of the Louvain
algorithm. -/
theorem LouvainIteration.of_moveNodes {P P' : Partition V} (h : MoveNodes G γ P P')
    (h' : Separated G γ P') : LouvainIteration γ G P P' := by
  by_cases hc : #P'.parts = Fintype.card V
  · exact .done h hc
  · have := LouvainIteration.aggregate h hc
      (.done (h'.aggregate_bot.2.moveNodes_iff.2 rfl) card_parts_bot)
    rwa [flatten_bot] at this

/-- An iteration of the Louvain algorithm from a node optimal and `γ`-separated partition returns
this partition, and no other. -/
theorem louvainIteration_iff_eq {P P' : Partition V} (h : NodeOptimal G γ P)
    (h' : Separated G γ P) : LouvainIteration γ G P P' ↔ P' = P := by
  constructor
  · intro hP
    induction hP with
    | done h1 _ => exact h.moveNodes_iff.1 h1
    | aggregate h1 _ _ ih =>
      obtain rfl := h.moveNodes_iff.1 h1
      rw [ih h'.aggregate_bot.2 h'.aggregate_bot.1, flatten_bot]
  · rintro rfl
    exact .of_moveNodes (h.moveNodes_iff.2 rfl) h'

/-- **After a stable iteration of the Louvain algorithm, all later iterations are stable**
(`louvain-stable`), whatever their choices. -/
theorem louvain_stable {P : Partition V} (h : LouvainIteration γ G P P) {X : ℕ → Partition V}
    (h0 : X 0 = P) (hX : ∀ t, LouvainIteration γ G (X t) (X (t + 1))) : ∀ t, X t = P := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    exact (louvainIteration_iff_eq (louvain_nodeOptimal h) (louvain_separated h)).1 (ih ▸ hX t)

/-- **Iterating the Louvain algorithm ends in a stable partition** (`louvain-converges`), in which
no two communities should be merged and no node should be moved, whatever the choices of the
iterations. The argument is that of Lemma 8. -/
theorem louvain_converges {X : ℕ → Partition V}
    (hX : ∀ t, LouvainIteration γ G (X t) (X (t + 1))) :
    ∃ τ, (∀ t ≥ τ, X t = X τ) ∧ Separated G γ (X τ) ∧ NodeOptimal G γ (X τ) := by
  obtain ⟨τ, h⟩ := exists_forall_ge_eq_of_eq_or_lt fun t => (hX t).eq_or_lt
  have h1 : LouvainIteration γ G (X τ) (X τ) := by
    simpa only [h (τ + 1) (Nat.le_succ τ)] using hX τ
  exact ⟨τ, h, louvain_separated h1, louvain_nodeOptimal h1⟩

/-- **The Louvain algorithm cannot split a community after the first aggregation**
(`louvain-no-repair`): its result is coarser than the partition of its first local moving phase. -/
theorem LouvainIteration.exists_le {P P' : Partition V} (h : LouvainIteration γ G P P') :
    ∃ P₁, MoveNodes G γ P P₁ ∧ P₁ ≤ P' := by
  obtain ⟨P₁, h1, h2, -⟩ := h.exists_moveNodes_le
  exact ⟨P₁, h1, h2⟩

/-- **An iteration of the Louvain algorithm can stop**, from every partition: each aggregate graph
has fewer nodes than the graph before it. -/
theorem exists_louvainIteration (G : Graph V) (γ : ℝ) (P : Partition V) :
    ∃ P', LouvainIteration γ G P P' := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing V with | _ n ih
  obtain ⟨P₁, h1⟩ := exists_moveNodes G γ P
  by_cases hc : #P₁.parts = Fintype.card V
  · exact ⟨P₁, .done h1 hc⟩
  · have hlt : Fintype.card P₁.parts < n := by
      rw [Fintype.card_coe, ← hn]
      exact lt_of_le_of_ne (P₁.card_parts_le_card.trans_eq card_univ) hc
    obtain ⟨Q, hQ⟩ := ih _ hlt (G.aggregate P₁) ⊥ rfl
    exact ⟨_, .aggregate h1 hc hQ⟩

end Leiden

end
