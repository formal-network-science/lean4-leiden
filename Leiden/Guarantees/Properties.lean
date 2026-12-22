module

public import Leiden.Notation.Quality
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! # The properties of partitions of Appendix D, and the implications between them

Subset optimality implies uniform `γ`-density, node optimality and `γ`-separation; uniform
`γ`-density implies subpartition `γ`-density, which implies `γ`-connectivity, which implies
connectivity. An optimal partition is subset optimal. -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ} {P : Partition V}

theorem separated_iff : Separated G γ P ↔
    ∀ C ∈ P.parts, ∀ D ∈ P.parts, C ≠ D → G.excess γ C D ≤ 0 := by
  constructor
  · intro h C hC D hD hCD
    exact G.delta_part γ hC hD hCD.symm ▸ h C hC D hD
  · intro h C hC D hD
    rcases eq_or_ne C D with rfl | hCD
    · exact (G.delta_self γ hC Subset.rfl).le
    · exact (G.delta_part γ hC hD hCD.symm).trans_le (h C hC D hD hCD)

theorem nodeOptimal_iff_excess : NodeOptimal G γ P ↔ ∀ v, ∀ D ∈ insert ∅ P.parts, D ≠ P.part v →
    G.excess γ {v} D ≤ G.excess γ {v} (P.part v \ {v}) := by
  have hS : ∀ v, {v} ⊆ P.part v := fun v => singleton_subset_iff.2 (mem_part_self' P v)
  constructor
  · intro h v D hD hDv
    have := h v D hD
    rwa [G.delta_eq γ (part_mem' P v) (hS v) hD hDv, sub_nonpos] at this
  · intro h v D hD
    rcases eq_or_ne D (P.part v) with rfl | hDv
    · exact (G.delta_self γ (part_mem' P v) (hS v)).le
    · rw [G.delta_eq γ (part_mem' P v) (hS v) hD hDv, sub_nonpos]
      exact h v D hD hDv

/-- **Uniform `γ`-density, in terms of edges** (`uniform-density-edges`):
`E(S, C - S) ≥ γ ‖S‖ ‖C - S‖` for every subset `S` of every community `C`. -/
theorem uniformlyDense_iff : UniformlyDense G γ P ↔
    ∀ C ∈ P.parts, ∀ S ⊆ C, γ * (G.setSize S * G.setSize (C \ S)) ≤ G.edges S (C \ S) := by
  refine forall₂_congr fun C hC => forall₂_congr fun S hS => ?_
  rw [G.delta_empty γ hC hS, neg_nonpos, Graph.excess, sub_nonneg]

/-- **Subset optimality implies uniform `γ`-density** (`subset-optimal-uniform`). -/
theorem SubsetOptimal.uniformlyDense (h : SubsetOptimal G γ P) : UniformlyDense G γ P := by
  exact fun C hC S hS => h C hC S hS ∅ (mem_insert_self _ _)

/-- **Subset optimality implies node optimality** (`subset-optimal-node`). -/
theorem SubsetOptimal.nodeOptimal (h : SubsetOptimal G γ P) : NodeOptimal G γ P := by
  exact fun v D hD => h _ (part_mem' P v) {v} (singleton_subset_iff.2 (mem_part_self' P v)) D hD

/-- **Subset optimality implies `γ`-separation** (`subset-optimal-separated`). -/
theorem SubsetOptimal.separated (h : SubsetOptimal G γ P) : Separated G γ P := by
  exact fun C hC D hD => h C hC C Subset.rfl D (mem_insert_of_mem hD)

/-- In a set all of whose splits satisfy `E ≥ γ ‖·‖ ‖·‖`, every nonempty proper subset `C` can be
extended by a node `v` with `E(v, C) ≥ γ ‖v‖ ‖C‖`: the step of the proof of Theorem 1. -/
theorem exists_excess_nonneg {C S : Finset V} (hS : ∀ R ⊆ S, 0 ≤ G.excess γ R (S \ R)) (hCS : C ⊆ S)
    (hne : C ≠ S) : ∃ v ∈ S \ C, 0 ≤ G.excess γ {v} C := by
  by_contra! hneg
  have hne' : (S \ C).Nonempty := sdiff_nonempty.2 fun h => hne (Subset.antisymm hCS h)
  have h1 : G.excess γ (S \ C) C < 0 := by
    have h2 := G.excess_biUnion_left γ (S := C) (I := S \ C) (T := fun v => {v})
      (fun u _ v _ huv => by simpa using huv)
      (fun v hv => by simpa using (mem_sdiff.1 hv).2)
    rw [biUnion_singleton_eq_self] at h2
    exact h2 ▸ sum_neg hneg hne'
  have h3 := hS (S \ C) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hCS] at h3
  exact h1.not_ge h3

/-- **Uniform `γ`-density implies subpartition `γ`-density** (`uniform-subpartition`). -/
theorem UniformlyDense.subpartitionDense (h : UniformlyDense G γ P) :
    ∀ C ∈ P.parts, SubpartitionDenseSet G γ P C := by
  intro C hC
  have key : ∀ k, k + 1 ≤ #C → ∃ T ⊆ C, #T = k + 1 ∧ SubpartitionDenseSet G γ P T := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hC
      have hv' := singleton_subset_iff.2 hv
      exact ⟨{v}, hv', card_singleton v, .single v (h C hC _ hv')⟩
    | succ k ih =>
      intro hk
      obtain ⟨T, hTC, hTk, hT⟩ := ih (by lia)
      obtain ⟨v, hv, hvT⟩ := exists_excess_nonneg (G := G) (γ := γ) (S := C)
        (fun R hR => by simpa [G.delta_empty γ hC hR] using h C hC R hR) hTC
        (fun e => by rw [e] at hTk; lia)
      obtain ⟨hvC, hvT'⟩ := mem_sdiff.1 hv
      have hv' := singleton_subset_iff.2 hvC
      have hsub : {v} ∪ T ⊆ C := union_subset hv' hTC
      refine ⟨{v} ∪ T, hsub, ?_, .union (.single v (h C hC _ hv')) hT
        (disjoint_singleton_left.2 hvT') (sub_nonneg.1 hvT) (h C hC _ hsub)⟩
      rw [card_union_of_disjoint (disjoint_singleton_left.2 hvT'), card_singleton, hTk, add_comm]
  have hpos := card_pos.2 (P.nonempty_of_mem_parts hC)
  obtain ⟨T, hTC, hTk, hT⟩ := key (#C - 1) (by lia)
  exact eq_of_subset_of_card_le hTC (by lia) ▸ hT

/-- **Subpartition `γ`-density implies `γ`-connectivity** (`subpartition-connected`). -/
theorem SubpartitionDenseSet.connectedSet {S : Finset V} (h : SubpartitionDenseSet G γ P S) :
    ConnectedSet G γ S := by
  induction h with
  | single v _ => exact .single v
  | union _ _ hRT h _ hR hT => exact .union hR hT hRT h

/-- **In a subpartition `γ`-dense set, no node can be split from its community**
(`subpartition-node`). -/
theorem SubpartitionDenseSet.delta_singleton {S : Finset V} (h : SubpartitionDenseSet G γ P S)
    {v : V} (hv : v ∈ S) : G.delta γ P {v} ∅ ≤ 0 := by
  induction h with
  | single u h => exact mem_singleton.1 hv ▸ h
  | union _ _ _ _ _ hR hT => exact (mem_union.1 hv).elim hR hT

/-- A `γ`-connected set is nonempty. -/
theorem ConnectedSet.nonempty {S : Finset V} (h : ConnectedSet G γ S) : S.Nonempty := by
  induction h with
  | single v => exact singleton_nonempty v
  | union _ _ _ _ hR _ => exact hR.mono subset_union_left

/-- **`γ`-connectivity implies connectivity** (`connected-ordinary`), for `γ > 0` and nodes of positive
size. -/
theorem ConnectedSet.isConnected (hpos : ∀ v, 0 < G.size v) (hγ : 0 < γ) {S : Finset V}
    (h : ConnectedSet G γ S) : IsConnected G S := by
  induction h with
  | single v =>
    rw [IsConnected, coe_singleton]
    exact .of_subsingleton
  | @union R T hR hT hRT h hR' hT' =>
    have hE : 0 < G.edges R T := lt_of_lt_of_le
      (mul_pos hγ (mul_pos (G.setSize_pos hpos hR.nonempty) (G.setSize_pos hpos hT.nonempty))) h
    obtain ⟨u, hu, v, hv, huv⟩ := G.exists_adj_of_edges_pos hRT hE
    rw [IsConnected, coe_union]
    exact SimpleGraph.connected_induce_union hR'.preconnected hT'.preconnected (mem_coe.2 hu)
      (mem_coe.2 hv) huv

/-- **An optimal partition is subset optimal** (`optimal-subset-optimal`). -/
theorem IsOptimal.subsetOptimal (h : IsOptimal G γ P) : SubsetOptimal G γ P := by
  exact fun C _ S _ D _ => sub_nonpos.2 (h _)

/-- **The resolution is a threshold for densities** (`resolution-threshold`): in a subset optimal
partition for the Constant Potts Model, a community has a density of at least `γ`, and the density
between two communities is at most `γ`. -/
theorem density_threshold {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e}
    (h : SubsetOptimal (cpm w hw) γ P) :
    (∀ C ∈ P.parts, γ * ((#C).choose 2 : ℕ) ≤ (cpm w hw).edges C C) ∧
      ∀ C ∈ P.parts, ∀ D ∈ P.parts, C ≠ D → (cpm w hw).edges C D ≤ γ * (#C * #D) := by
  refine ⟨fun C hC => ?_, fun C hC D hD hCD => ?_⟩
  · have key : ∀ S, ConnectedSet (cpm w hw) γ S → 0 ≤ (cpm w hw).setQuality γ S := by
      intro S hS
      induction hS with
      | single v =>
        rw [Graph.setQuality, setSize_cpm, card_singleton]
        simpa using (cpm w hw).edges_nonneg {v} {v}
      | union _ _ hRT h hR hT =>
        rw [Graph.setQuality_union _ _ hRT]
        exact add_nonneg (add_nonneg hR hT) (sub_nonneg.2 h)
    have := key C (h.uniformlyDense.subpartitionDense C hC).connectedSet
    rw [Graph.setQuality, setSize_cpm, sub_nonneg] at this
    rwa [Nat.cast_choose_two]
  · have := separated_iff.1 h.separated C hC D hD hCD
    rwa [Graph.excess, setSize_cpm, setSize_cpm, sub_nonpos] at this

end Leiden

end
