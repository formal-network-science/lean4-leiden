module

public import Leiden.Notation.Aggregate
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FieldSimp

/-! # The quality functions of Appendix A

The Constant Potts Model and modularity as instances of `Graph.quality`, and the two properties that
Appendix A asks of a quality function: the same value on a graph and on its aggregate graph
(`Graph.quality_aggregate_bot`), and a gain when a disconnected community is split
(`Graph.delta_pos_of_disconnected`, `Graph.quality_lt_splitComponents`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **The Constant Potts Model** (`eq:CPM`): `H(G, P) = ∑_C [E(C, C) - γ (|C| choose 2)]`. -/
theorem quality_cpm (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (γ : ℝ) (P : Partition V) :
    (cpm w hw).quality γ P = ∑ C ∈ P.parts, ((cpm w hw).edges C C - γ * ((#C).choose 2 : ℕ)) := by
  have h : ∀ C, (cpm w hw).setSize C = #C := fun C => by simp [Graph.setSize, cpm]
  rw [Graph.quality]
  exact sum_congr rfl fun C _ => by rw [h, Nat.cast_choose_two]

set_option linter.unusedSectionVars false in
/-- For the Constant Potts Model, the recursive size of a set of nodes is its number of nodes. -/
theorem setSize_cpm (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (C : Finset V) :
    (cpm w hw).setSize C = #C := by
  simp [Graph.setSize, cpm]

/-- **The recursive size is the size of the flattening** (`recursive-size`), `‖S‖ = |flat(S)|`, for
a set `S` of communities. -/
theorem setSize_aggregate_cpm (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (P : Partition V)
    (S : Finset P.parts) : ((cpm w hw).aggregate P).setSize S = #(flat S) := by
  rw [Graph.setSize_aggregate, setSize_cpm]

/-- The recursive size of a partition is the sum of the sizes of its communities. -/
theorem setSize_aggregate_univ (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (P : Partition V) :
    ((cpm w hw).aggregate P).setSize univ = ∑ C ∈ P.parts, (#C : ℝ) := by
  rw [← sum_coe_sort P.parts fun C => (#C : ℝ)]
  exact sum_congr rfl fun C _ => setSize_cpm w hw C

/-- **The example of a recursive size** (`recursive-size-example`): for the partition
`S = {{a, b}, {c}, {d, e, f}}`, `‖S‖ = 6`, `|S| = 3` and `flat(S) = {a, b, c, d, e, f}`. -/
theorem recursiveSize_example (w : Sym2 (Fin 6) → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ P : Partition (Fin 6), P.parts = {{0, 1}, {2}, {3, 4, 5}} ∧
      ((cpm w hw).aggregate P).setSize univ = 6 ∧ #P.parts = 3 ∧
      flat (univ : Finset P.parts) = {0, 1, 2, 3, 4, 5} := by
  let f : Fin 6 → Fin 3 := ![0, 0, 1, 2, 2, 2]
  have hf : ∀ v, ({u | f u = f v} : Finset (Fin 6)) = ![{0, 1}, {2}, {3, 4, 5}] (f v) := by decide
  have hP : (partitionBy f).parts = {{0, 1}, {2}, {3, 4, 5}} := by
    ext A
    rw [mem_parts_partitionBy]
    simp only [hf, mem_insert, mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      exact (show ∀ i : Fin 3, (![{0, 1}, {2}, {3, 4, 5}] i : Finset (Fin 6)) = {0, 1} ∨
        ![{0, 1}, {2}, {3, 4, 5}] i = ({2} : Finset (Fin 6)) ∨
        ![{0, 1}, {2}, {3, 4, 5}] i = ({3, 4, 5} : Finset (Fin 6)) by decide) (f v)
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hflat : flat (univ : Finset (partitionBy f).parts) = univ := by
    ext v; simp [mem_flat]
  refine ⟨partitionBy f, hP, ?_, ?_, ?_⟩
  · -- `2 + 1 + 3`, the sum of the sizes of the communities
    rw [setSize_aggregate_univ, hP, ← Nat.cast_sum]
    exact congrArg Nat.cast (show ∑ C ∈ ({{0, 1}, {2}, {3, 4, 5}} : Finset (Finset (Fin 6))), #C =
      2 + (1 + 3) by decide)
  · rw [hP]
    decide
  · rw [hflat]
    decide

/-- Every edge of a set of nodes counts twice in the sum of the degrees inside it. -/
theorem two_mul_edges_self (G : Graph V) (C : Finset V) :
    2 * G.edges C C = ∑ v ∈ C, ((∑ u ∈ C, G.weight s(v, u)) + G.weight s(v, v)) := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert v C hv ih =>
    have hd : Disjoint {v} C := disjoint_singleton_left.2 hv
    have h1 : ∀ x ∈ C, (∑ u ∈ insert v C, G.weight s(x, u)) + G.weight s(x, x) =
        G.weight s(v, x) + ((∑ u ∈ C, G.weight s(x, u)) + G.weight s(x, x)) := fun x _ => by
      rw [sum_insert hv, Sym2.eq_swap, add_assoc]
    rw [sum_insert hv, sum_congr rfl h1, sum_add_distrib, ← ih, sum_insert hv, insert_eq,
      G.edges_union_self hd, G.edges_singleton_self, G.edges_singleton_left hv]
    ring

/-- The degree of a community: twice the edges inside it, and once those that leave it. -/
theorem setSize_modularity (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (C : Finset V) :
    (modularity w hw).setSize C =
      2 * (modularity w hw).edges C C + (modularity w hw).edges C (univ \ C) := by
  rw [two_mul_edges_self, Graph.edges_eq_sum _ disjoint_sdiff, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  change (∑ u, w s(v, u)) + w s(v, v) =
    (∑ u ∈ C, w s(v, u)) + w s(v, v) + ∑ u ∈ univ \ C, w s(v, u)
  rw [← sum_sdiff (subset_univ C)]
  ring

/-- The degrees add up to twice the total weight. -/
theorem setSize_univ_modularity (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (modularity w hw).setSize univ = 2 * totalWeight w := by
  have h : (modularity w hw).edges univ univ = totalWeight w := by
    rw [Graph.edges, totalWeight, filter_true_of_mem]
    · rfl
    · rintro ⟨u, v⟩ -
      exact ⟨u, mem_univ u, v, mem_univ v, rfl⟩
  rw [setSize_modularity, h, sdiff_eq_empty_iff_subset.2 Subset.rfl, Graph.edges_empty_right,
    add_zero]

/-- The sizes of the communities add up to the size of the set of all nodes. -/
theorem sum_setSize_parts (G : Graph V) (P : Partition V) :
    ∑ C ∈ P.parts, G.setSize C = G.setSize univ := by
  have h := sum_biUnion (f := G.size) P.disjoint
  rw [P.biUnion_parts] at h
  exact h.symm

/-- **Modularity** (`eq:modularity`): with degrees as sizes and the resolution `γ / 2m`, the quality
is `m` times the modularity plus the constant `γ / 2`. (The paper gives the factor as `2m`.) -/
theorem quality_modularity (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (hm : 0 < totalWeight w) (γ : ℝ)
    (P : Partition V) :
    (modularity w hw).quality (γ / (2 * totalWeight w)) P =
      totalWeight w * newmanModularity w hw γ P + γ / 2 := by
  have h := sum_setSize_parts (modularity w hw) P
  rw [setSize_univ_modularity] at h
  have h1 : ∀ C ∈ P.parts, (modularity w hw).edges C C - γ / (2 * totalWeight w) *
      ((modularity w hw).setSize C * ((modularity w hw).setSize C - 1) / 2) =
      1 / 2 * (2 * (modularity w hw).edges C C -
        γ * (modularity w hw).setSize C ^ 2 / (2 * totalWeight w)) +
      γ / (4 * totalWeight w) * (modularity w hw).setSize C := fun C _ => by
    field_simp
    ring
  rw [Graph.quality, sum_congr rfl h1, sum_add_distrib, ← mul_sum, ← mul_sum, h, newmanModularity]
  generalize ∑ C ∈ P.parts, (2 * (modularity w hw).edges C C -
    γ * (modularity w hw).setSize C ^ 2 / (2 * totalWeight w)) = S
  field_simp
  ring

/-- The aggregate graph of a graph seen by modularity has the degrees of its own edges as sizes
(`modularity-aggregate`): modularity stays modularity at every level. -/
theorem size_aggregate_modularity (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (P : Partition V)
    (C : P.parts) :
    ((modularity w hw).aggregate P).size C =
      (modularity ((modularity w hw).aggregate P).weight
        ((modularity w hw).aggregate P).weight_nonneg).size C := by
  have h := setSize_modularity ((modularity w hw).aggregate P).weight
    ((modularity w hw).aggregate P).weight_nonneg {C}
  have h' : ∀ 𝒞 𝒟, (modularity ((modularity w hw).aggregate P).weight
      ((modularity w hw).aggregate P).weight_nonneg).edges 𝒞 𝒟 =
      ((modularity w hw).aggregate P).edges 𝒞 𝒟 := fun _ _ => rfl
  have hu : flat (univ : Finset P.parts) = univ := by ext v; simp [mem_flat]
  rw [Graph.setSize_singleton, h', h', Graph.edges_aggregate, Graph.edges_aggregate, flat_sdiff,
    flat_singleton, hu, ← setSize_modularity] at h
  exact h.symm

/-- A community of a partition is the union of the communities of a refinement inside it. -/
theorem biUnion_filter_subset {R P : Partition V} (h : R ≤ P) {C : Finset V}
    (hC : C ∈ P.parts) : (R.parts.filter (· ⊆ C)).biUnion id = C := by
  ext v
  simp only [mem_biUnion, mem_filter, id]
  constructor
  · rintro ⟨A, ⟨_, hAC⟩, hv⟩
    exact hAC hv
  · intro hv
    exact ⟨R.part v, ⟨part_mem' R v, part_eq hC hv ▸
      subset_part_of_le h (part_mem' R v) (mem_part_self' R v)⟩, mem_part_self' R v⟩

/-- A sum over the communities of a refinement, by the communities of the partition. -/
theorem sum_parts_of_le {R P : Partition V} (h : R ≤ P) (f : Finset V → ℝ) :
    ∑ C ∈ P.parts, ∑ A ∈ R.parts with A ⊆ C, f A = ∑ A ∈ R.parts, f A := by
  rw [sum_comm' (t' := R.parts) (s' := fun A => P.parts.filter (A ⊆ ·))
    (by simp only [mem_filter]; tauto)]
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨v, hv⟩ := R.nonempty_of_mem_parts hA
  have h1 : P.parts.filter (A ⊆ ·) = {P.part v} := by
    ext C
    rw [mem_filter, mem_singleton]
    constructor
    · exact fun ⟨hC, h'⟩ => ((subset_iff_eq_part h hA hC hv).1 h').symm
    · rintro rfl
      exact ⟨part_mem' P v, subset_part_of_le h hA hv⟩
  rw [h1, sum_singleton]

namespace Graph

variable (G : Graph V) {γ : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem setSize_pos (hpos : ∀ v, 0 < G.size v) {C : Finset V} (hC : C.Nonempty) : 0 < G.setSize C :=
  sum_pos (fun v _ => hpos v) hC

/-- Between two disjoint sets with a positive `E(C, D)` there is an edge. -/
theorem exists_adj_of_edges_pos {C D : Finset V} (h : Disjoint C D) (hE : 0 < G.edges C D) :
    ∃ u ∈ C, ∃ v ∈ D, G.toSimpleGraph.Adj u v := by
  rw [edges_eq_sum G h] at hE
  obtain ⟨u, hu, hu'⟩ := exists_lt_of_sum_lt (s := C) (f := fun _ => (0 : ℝ)) (by simpa using hE)
  obtain ⟨v, hv, hv'⟩ := exists_lt_of_sum_lt (s := D) (f := fun _ => (0 : ℝ)) (by simpa using hu')
  exact ⟨u, hu, v, hv, fun e => disjoint_left.1 h hu (e ▸ hv), hv'⟩

/-- Two disjoint sets with no edge between them have `E(C, D) = 0`. -/
theorem edges_eq_zero_of_not_adj {C D : Finset V} (h : Disjoint C D)
    (hE : ∀ u ∈ C, ∀ v ∈ D, ¬ G.toSimpleGraph.Adj u v) : G.edges C D = 0 := by
  by_contra hne
  obtain ⟨u, hu, v, hv, huv⟩ :=
    G.exists_adj_of_edges_pos h ((G.edges_nonneg C D).lt_of_ne' hne)
  exact hE u hu v hv huv

/-- **A disconnected community can be split with a gain** (`disconnected-gain`): when a community is
the union of two parts with no edge between them, separating either part increases the quality. -/
theorem delta_pos_of_disconnected (hpos : ∀ v, 0 < G.size v) (hγ : 0 < γ) {P : Partition V}
    {C S₁ S₂ : Finset V} (hC : C ∈ P.parts) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = C) (hE : G.edges S₁ S₂ = 0) :
    0 < G.delta γ P S₁ ∅ ∧ 0 < G.delta γ P S₂ ∅ := by
  subst hunion
  have h1 : (S₁ ∪ S₂) \ S₁ = S₂ := union_sdiff_cancel_left hdisj
  have h2 : (S₁ ∪ S₂) \ S₂ = S₁ := union_sdiff_cancel_right hdisj
  have h3 : 0 < γ * (G.setSize S₁ * G.setSize S₂) :=
    mul_pos hγ (mul_pos (G.setSize_pos hpos h₁) (G.setSize_pos hpos h₂))
  have h4 : G.excess γ S₁ S₂ < 0 := by rw [excess, hE]; linarith
  constructor
  · rw [G.delta_empty γ hC subset_union_left, h1]
    exact neg_pos.2 h4
  · rw [G.delta_empty γ hC subset_union_right, h2, excess_comm]
    exact neg_pos.2 h4

/-- The quality of a disjoint union of sets: those of the sets, and the excess of each pair of them,
counted once. For `γ = 0` this is the decomposition of `E(C, C)`. -/
theorem setQuality_biUnion (γ : ℝ) {I : Finset (Finset V)}
    (hI : (I : Set (Finset V)).PairwiseDisjoint id) :
    G.setQuality γ (I.biUnion id) =
      ∑ A ∈ I, G.setQuality γ A + 1 / 2 * ∑ x ∈ I.offDiag, G.excess γ x.1 x.2 := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert A I hA ih =>
    have hI' : (I : Set (Finset V)).PairwiseDisjoint id := hI.subset (by simp)
    have hAB : ∀ B ∈ I, Disjoint A B := fun B hB =>
      hI (by simp) (by simp [hB]) fun e => hA (e ▸ hB)
    have hd : Disjoint A (I.biUnion id) := (disjoint_biUnion_right _ _ _).2 hAB
    have h1 : Disjoint I.offDiag ({A} ×ˢ I) := by
      rw [disjoint_left]
      rintro ⟨x, y⟩ h h'
      exact hA ((mem_singleton.1 (mem_product.1 h').1) ▸ (mem_offDiag.1 h).1)
    have h2 : Disjoint (I.offDiag ∪ {A} ×ˢ I) (I ×ˢ {A}) := by
      rw [disjoint_left]
      rintro ⟨x, y⟩ h h'
      have hy : y ∉ I := by rwa [show y = A from mem_singleton.1 (mem_product.1 h').2]
      rcases mem_union.1 h with h | h
      · exact hy (mem_offDiag.1 h).2.1
      · exact hy (mem_product.1 h).2
    have h3 : ∑ x ∈ I ×ˢ {A}, G.excess γ x.1 x.2 = ∑ B ∈ I, G.excess γ A B := by
      rw [sum_product]
      exact sum_congr rfl fun B _ => by rw [sum_singleton, excess_comm]
    rw [biUnion_insert, id, setQuality_union G γ hd, ih hI', sum_insert hA, offDiag_insert hA,
      sum_union h2, sum_union h1, h3, sum_product, sum_singleton,
      excess_biUnion_right G γ hI' hAB]
    simp only [id]
    ring

/-- The quality of a partition by the communities of a refinement: the quality of the refinement,
and the excess of each pair of its communities inside the same community. -/
theorem quality_eq_of_le (γ : ℝ) {R P : Partition V} (h : R ≤ P) :
    G.quality γ P = G.quality γ R + 1 / 2 * ∑ C ∈ P.parts, ∑ x ∈ (R.parts.filter (· ⊆ C)).offDiag,
      G.excess γ x.1 x.2 := by
  rw [quality_eq_sum, quality_eq_sum, ← sum_parts_of_le h, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun C hC => ?_
  conv_lhs => rw [← biUnion_filter_subset h hC]
  exact G.setQuality_biUnion γ (R.disjoint.subset (coe_subset.2 (filter_subset _ _)))

/-- The edges of `G` inside the communities of `P`. -/
def communityGraph (P : Partition V) : SimpleGraph V where
  Adj u v := G.toSimpleGraph.Adj u v ∧ P.part u = P.part v
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩

open Classical in
/-- The partition of the nodes into the connected components of the communities of `P`. -/
def splitComponents (P : Partition V) : Partition V :=
  partitionBy (G.communityGraph P).connectedComponentMk

theorem mem_part_splitComponents {P : Partition V} {u v : V} :
    u ∈ (G.splitComponents P).part v ↔ (G.communityGraph P).Reachable u v := by
  classical
  rw [splitComponents, mem_part_partitionBy]
  exact SimpleGraph.ConnectedComponent.eq

theorem splitComponents_le (P : Partition V) : G.splitComponents P ≤ P := by
  intro A hA
  obtain ⟨v, hv⟩ := (G.splitComponents P).nonempty_of_mem_parts hA
  refine ⟨P.part v, part_mem' P v, fun u hu => ?_⟩
  rw [← part_eq hA hv, mem_part_splitComponents] at hu
  rw [mem_part_iff]
  clear hv
  obtain ⟨p⟩ := hu
  induction p with
  | nil => rfl
  | cons h _ ih => exact h.2.trans ih

theorem isConnected_of_mem_splitComponents {P : Partition V} {A : Finset V}
    (hA : A ∈ (G.splitComponents P).parts) : IsConnected G A := by
  obtain ⟨v, hv⟩ := (G.splitComponents P).nonempty_of_mem_parts hA
  have h1 : (A : Set V) = ((G.communityGraph P).connectedComponentMk v).supp := by
    ext u
    rw [← part_eq hA hv, mem_coe, mem_part_splitComponents,
      SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  rw [IsConnected, h1]
  exact (((G.communityGraph P).connectedComponentMk v).connected_toSimpleGraph).mono
    (SimpleGraph.comap_monotone _ fun _ _ (h : (G.communityGraph P).Adj _ _) => h.1)

/-- A partition into connected communities is its own partition into connected components. -/
theorem splitComponents_eq_self {P : Partition V} (h : ∀ C ∈ P.parts, IsConnected G C) :
    G.splitComponents P = P := by
  refine eq_of_parts_subset fun A hA => ?_
  obtain ⟨v, hv⟩ := (G.splitComponents P).nonempty_of_mem_parts hA
  obtain ⟨C, hC, hAC⟩ := G.splitComponents_le P hA
  convert hC
  refine subset_antisymm hAC fun u hu => ?_
  rw [← part_eq hA hv, mem_part_splitComponents]
  exact ((h C hC).preconnected ⟨u, hu⟩ ⟨v, hAC hv⟩).map
    (⟨Subtype.val, fun {a b} hab => ⟨hab, by rw [part_eq hC a.2, part_eq hC b.2]⟩⟩ :
      G.toSimpleGraph.induce (C : Set V) →g G.communityGraph P)

/-- Splitting a connected component `A` off its community `C` leaves the components as they are. -/
theorem splitComponents_move {P : Partition V} {A C : Finset V}
    (hA : A ∈ (G.splitComponents P).parts) (hC : C ∈ P.parts) (hAC : A ⊆ C) :
    G.splitComponents (Leiden.move P A ∅) = G.splitComponents P := by
  have hne := (G.splitComponents P).nonempty_of_mem_parts hA
  -- the ends of an edge inside a community of `P` are in the same component
  have hadj : ∀ {u v}, (G.communityGraph P).Adj u v → u ∈ A → v ∈ A := fun {u v} h hu => by
    rw [← part_eq hA hu, mem_part_splitComponents]
    exact h.symm.reachable
  have hin : ∀ {v}, v ∈ A → (Leiden.move P A ∅).part v = A := fun hv =>
    part_eq ((mem_parts_move (by simpa using hne)).2 (Or.inl (union_empty A).symm)) hv
  have hout : ∀ {v}, v ∉ A → (Leiden.move P A ∅).part v = P.part v \ A := fun {v} hv =>
    part_eq ((mem_parts_move (by simpa using hne)).2 (Or.inr ⟨P.part v, part_mem' P v,
      fun h => hv (by simpa using h (mem_part_self' P v)), by rw [union_empty]⟩))
      (mem_sdiff.2 ⟨mem_part_self' P v, hv⟩)
  have key : G.communityGraph (Leiden.move P A ∅) = G.communityGraph P := by
    ext u v
    refine and_congr_right fun huv => ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
      · rw [part_eq hC (hAC hu), part_eq hC (hAC hv)]
      · rw [hin hu, hout hv] at h
        exact absurd (h ▸ mem_sdiff.2 ⟨mem_part_self' P v, hv⟩) hv
      · rw [hout hu, hin hv] at h
        exact absurd (h ▸ mem_sdiff.2 ⟨mem_part_self' P u, hu⟩) hu
      · rw [hout hu, hout hv] at h
        exact mem_part_iff.1 (mem_sdiff.1 (h ▸ mem_sdiff.2 ⟨mem_part_self' P u, hu⟩)).1
    · by_cases hu : u ∈ A
      · rw [hin hu, hin (hadj ⟨huv, h⟩ hu)]
      · rw [hout hu, hout fun hv => hu (hadj ⟨huv.symm, h.symm⟩ hv), h]
  rw [splitComponents, splitComponents, key]

/-- **Splitting the communities into their connected components** (`split-components`) gives
connected communities, and increases the quality if one of them was disconnected: each component
that is split off a disconnected community is a gain. -/
theorem quality_lt_splitComponents (hpos : ∀ v, 0 < G.size v) (hγ : 0 < γ) (P : Partition V) :
    (∀ C ∈ (G.splitComponents P).parts, IsConnected G C) ∧
      ((∃ C ∈ P.parts, ¬ IsConnected G C) →
        G.quality γ P < G.quality γ (G.splitComponents P)) := by
  refine ⟨fun C hC => G.isConnected_of_mem_splitComponents hC, ?_⟩
  induction P using (Finite.wellFounded_of_trans_of_irrefl
    fun P Q : Partition V => G.quality γ Q < G.quality γ P).induction with | _ P ih
  rintro ⟨C, hC, hCn⟩
  obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hC
  set A := (G.splitComponents P).part v with hAdef
  have hA : A ∈ (G.splitComponents P).parts := part_mem' _ v
  have hAv : v ∈ A := mem_part_self' _ v
  have hAC : A ⊆ C := part_eq hC hv ▸ subset_part_of_le (G.splitComponents_le P) hA hAv
  have hAne : (C \ A).Nonempty := sdiff_nonempty.2 fun h =>
    hCn (subset_antisymm hAC h ▸ G.isConnected_of_mem_splitComponents hA)
  have hE : G.edges A (C \ A) = 0 := by
    refine G.edges_eq_zero_of_not_adj disjoint_sdiff fun u hu w hw huw => (mem_sdiff.1 hw).2 ?_
    have h1 : (G.communityGraph P).Adj w u :=
      ⟨huw.symm, by rw [part_eq hC (mem_sdiff.1 hw).1, part_eq hC (hAC hu)]⟩
    rw [← part_eq hA hu, mem_part_splitComponents]
    exact h1.reachable
  have h1 : G.quality γ P < G.quality γ (Leiden.move P A ∅) :=
    sub_pos.1 (G.delta_pos_of_disconnected hpos hγ hC ⟨v, hAv⟩ hAne disjoint_sdiff
      (union_sdiff_of_subset hAC) hE).1
  rw [← G.splitComponents_move hA hC hAC]
  by_cases h : ∃ D ∈ (Leiden.move P A ∅).parts, ¬ IsConnected G D
  · exact h1.trans (ih _ h1 h)
  · push Not at h
    rwa [G.splitComponents_eq_self h]

end Graph

end Leiden

end
