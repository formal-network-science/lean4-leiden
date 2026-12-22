module

public import Leiden.Louvain.Checker

/-! # Disconnected and badly connected communities of the Louvain algorithm (Appendix B)

The graph of Appendix B, with an extra edge of weight `δ` between nodes 2 and 5 (`δ = 0` in the
paper), and the partition that the Louvain algorithm finds from single nodes: nodes 1 to 6 are a
community, disconnected for `δ = 0` (`louvain_disconnected`) and held together by an edge as weak as
one wants otherwise (`louvain_badlyConnected`). The partition is stable, so the Louvain algorithm
never repairs it (`louvain_guarantees_fail`). The same happens in an unweighted graph
(`louvain_unweighted`), for modularity (`louvain_modularity`), and in the second iteration after a
first one that returned connected communities (`louvain_iterated`).

Each run is given by the order in which the nodes are visited and the community that each one takes,
and is checked by integer arithmetic (`Leiden.Louvain.Checker`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

open Checker

/-! ### The example of Appendix B -/

/-- The edges of the example, with their weights multiplied by `14`, and the weight `b` between
nodes 2 and 5. -/
def exampleEdges (b : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 28), (0, 4, 28), (1, 2, 14), (1, 3, 14), (4, 5, 14), (4, 6, 14), (2, 5, b),
    (0, 7, 14), (0, 8, 14), (0, 9, 14), (0, 10, 14), (0, 11, 14), (7, 8, 14), (7, 9, 14),
    (7, 10, 14), (7, 11, 14), (8, 9, 14), (8, 10, 14), (8, 11, 14), (9, 10, 14), (9, 11, 14),
    (10, 11, 14)]

/-- `14 (E(u, v) - 1 / 7)` for two different nodes of the example. -/
def exampleExcess (b u v : ℕ) : ℤ :=
  bif u.beq v then 0 else (edgeWeight (exampleEdges b) u v : ℤ) - 2

theorem exampleWeight_eq (δ : ℝ) {u v : Fin 12} (h : u ≠ v) : 14 * exampleWeight δ s(u, v) =
    (1 - 2 * δ) * edgeWeight (exampleEdges 0) u v + 2 * δ * edgeWeight (exampleEdges 7) u v := by
  have key : ∀ u v : Fin 12, u ≠ v →
      if s(u, v) ∈ ({s(0, 1), s(0, 4)} : Finset (Sym2 (Fin 12))) then
        edgeWeight (exampleEdges 0) u v = 28 ∧ edgeWeight (exampleEdges 7) u v = 28
      else if s(u, v) ∈ ({s(1, 2), s(1, 3), s(4, 5), s(4, 6)} : Finset (Sym2 (Fin 12))) then
        edgeWeight (exampleEdges 0) u v = 14 ∧ edgeWeight (exampleEdges 7) u v = 14
      else if s(u, v) = s(2, 5) then
        edgeWeight (exampleEdges 0) u v = 0 ∧ edgeWeight (exampleEdges 7) u v = 7
      else if ¬ s(u, v).IsDiag ∧ ∀ x ∈ s(u, v), x = 0 ∨ 7 ≤ x then
        edgeWeight (exampleEdges 0) u v = 14 ∧ edgeWeight (exampleEdges 7) u v = 14
      else edgeWeight (exampleEdges 0) u v = 0 ∧ edgeWeight (exampleEdges 7) u v = 0 := by
    decide +kernel
  have h1 := key u v h
  unfold exampleWeight
  split_ifs at h1 ⊢ <;> rw [h1.1, h1.2] <;> push_cast <;> ring

/-- The excesses of the example are affine in `δ`, between `δ = 0` and `δ = 1 / 2`. -/
theorem exampleModel {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    Model (exampleGraph δ hδ) (1 / 7) (.refl _) (exampleExcess 0) (exampleExcess 7) 14 (2 * δ) where
  q_pos := by norm_num
  t_nonneg := by linarith
  t_le_one := by linarith
  diag i := by simp [exampleExcess]
  excess_node i j h := by
    have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    have h1 : ∀ b, exampleExcess b i j = (edgeWeight (exampleEdges b) i j : ℤ) - 2 := fun b => by
      simp [exampleExcess, h']
    rw [Equiv.refl_apply, Equiv.refl_apply, Graph.excess, Graph.edges_singleton_singleton _ h,
      Graph.setSize_singleton, Graph.setSize_singleton, h1, h1]
    have h2 := exampleWeight_eq δ h
    simp only [exampleGraph, cpm]
    push_cast
    linarith

/-- The labels of the partition of the example. -/
def exampleLabels (u : ℕ) : ℕ := [11, 0, 0, 0, 0, 0, 0, 11, 11, 11, 11, 11].getD u 0

theorem examplePartition_eq : examplePartition = labelled (.refl (Fin 12)) exampleLabels :=
  partitionBy_eq_labelled (by decide +kernel)

/-- The round of visits of the example: the nodes in their order, and the community that each one
joins, named by one of its nodes. -/
def exampleRound : List (Fin 12 × ℕ) :=
  [(1, 0), (4, 0), (2, 0), (3, 0), (5, 0), (6, 0), (7, 11), (8, 11), (9, 11), (10, 11), (11, 11),
    (0, 11)]

theorem mem_examplePartition : {1, 2, 3, 4, 5, 6} ∈ examplePartition.parts :=
  (mem_parts_partitionBy _).2 ⟨1, by decide +kernel⟩

/-- For `δ = 0`, the excess of two sets of nodes of the example is a computation with integers. -/
theorem example_excess {S T : Finset (Fin 12)} (h : Disjoint S T) (z : ℤ)
    (hz : ∑ u ∈ S, ∑ v ∈ T, exampleExcess 0 u v = z) :
    (exampleGraph 0 le_rfl).excess (1 / 7) S T = z / 14 := by
  have h1 := (exampleModel le_rfl (by norm_num)).excess_eq_of_sum h hz rfl
  rw [mul_zero, sub_zero, one_mul, zero_mul, add_zero] at h1
  rw [← h1]
  ring

/-- **The benefits computed in Appendix B** (`example-benefits`). In order: node 4 joining nodes 0
and 1, and joining node 5; node 6 joining nodes 0 to 5; node 0 joining nodes 7 to 11, and staying
with nodes 1 to 6; node 1 joining nodes 0, 7, …, 11, and staying with nodes 2 to 6; node 2 staying
with nodes 1, 3, …, 6. -/
theorem example_benefits :
    (exampleGraph 0 le_rfl).excess (1 / 7) {4} {0, 1} = 12 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {4} {5} = 6 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {6} {0, 1, 2, 3, 4, 5} = 1 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {0} {7, 8, 9, 10, 11} = 30 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {0} {1, 2, 3, 4, 5, 6} = 22 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {1} {0, 7, 8, 9, 10, 11} = 8 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {1} {2, 3, 4, 5, 6} = 9 / 7 ∧
    (exampleGraph 0 le_rfl).excess (1 / 7) {2} {1, 3, 4, 5, 6} = 2 / 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [example_excess (by decide) 24 (by decide +kernel)]; norm_num
  · rw [example_excess (by decide) 12 (by decide +kernel)]; norm_num
  · rw [example_excess (by decide) 2 (by decide +kernel)]; norm_num
  · rw [example_excess (by decide) 60 (by decide +kernel)]; norm_num
  · rw [example_excess (by decide) 44 (by decide +kernel)]; norm_num
  · rw [example_excess (by decide) 16 (by decide +kernel)]; norm_num
  · rw [example_excess (by decide) 18 (by decide +kernel)]; norm_num
  · rw [example_excess (by decide) 4 (by decide +kernel)]; norm_num

/-- The run of the example, on every graph whose excesses are those of the example, up to a positive
factor: the nodes are visited in the order 1, 4, 2, 3, 5, 6, …, 11, 0. -/
theorem example_run {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ q t : ℝ}
    {node : Fin 12 ≃ V} (M : Model G γ node (exampleExcess 0) (exampleExcess 7) q t) :
    LouvainIteration γ G ⊥ (labelled node exampleLabels) := by
  have hL : ∀ i : Fin 12, exampleLabels i < 12 := by decide +kernel
  rw [← labelled_id node]
  exact .of_moveNodes
    (M.moveNodes_of_check (r := exampleRound) (by decide +kernel) (fun i => i.2) (by decide +kernel)
      (by decide +kernel) (M.moveNodes_self_of_check hL (by decide +kernel) (by decide +kernel)))
    (M.separated_of_check hL (by decide +kernel) (by decide +kernel))

/-- **The Louvain algorithm finds the partition of the example** (`example-louvain`) from single
nodes, for every weight `δ ≤ 1/2` of the edge between nodes 2 and 5. The nodes are visited in the
order 1, 4, 2, 3, 5, 6, …, 11, 0. -/
theorem example_louvain {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    LouvainIteration (1 / 7) (exampleGraph δ hδ) ⊥ examplePartition := by
  rw [examplePartition_eq]
  exact example_run (exampleModel hδ hδ')

/-- The partition of the example is node optimal. -/
theorem example_nodeOptimal {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    NodeOptimal (exampleGraph δ hδ) (1 / 7) examplePartition := by
  rw [examplePartition_eq]
  exact (exampleModel hδ hδ').nodeOptimal_of_check (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- For `δ = 0`, nodes 1 to 6 are disconnected. -/
theorem example_not_isConnected : ¬ IsConnected (exampleGraph 0 le_rfl) {1, 2, 3, 4, 5, 6} := by
  refine not_isConnected_of_split (S := {1, 2, 3}) (a := 1) (b := 4) (by decide) (by decide)
    (by decide) (by decide) ?_
  have key : ∀ u ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 12)), u ∈ ({1, 2, 3} : Finset (Fin 12)) →
      ∀ v ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 12)), v ∉ ({1, 2, 3} : Finset (Fin 12)) →
        u ≠ v ∧ edgeWeight (exampleEdges 0) u v = 0 := by decide +kernel
  intro u hu hu' v hv hv'
  obtain ⟨h1, h2⟩ := key u hu hu' v hv hv'
  have h3 := exampleWeight_eq 0 h1
  rw [h2] at h3
  simp only [mul_zero, sub_zero, Nat.cast_zero, zero_mul, add_zero, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or] at h3
  exact h3

/-- **The Louvain algorithm may return disconnected communities** (`louvain-disconnected`). -/
theorem louvain_disconnected :
    LouvainIteration (1 / 7) (exampleGraph 0 le_rfl) ⊥ examplePartition ∧
      {1, 2, 3, 4, 5, 6} ∈ examplePartition.parts ∧
      ¬ IsConnected (exampleGraph 0 le_rfl) {1, 2, 3, 4, 5, 6} :=
  ⟨example_louvain le_rfl (by norm_num), mem_examplePartition, example_not_isConnected⟩

/-- **It would be better to split the community** (`example-split`) into nodes 1 to 3 and nodes
4 to 6. -/
theorem example_split :
    0 < (exampleGraph 0 le_rfl).delta (1 / 7) examplePartition {1, 2, 3} ∅ ∧
      ({4, 5, 6} : Finset (Fin 12)) ∈ (move examplePartition {1, 2, 3} ∅).parts := by
  constructor
  · rw [Graph.delta_empty _ _ mem_examplePartition (by decide),
      example_excess disjoint_sdiff (-18) (by decide +kernel)]
    norm_num
  · exact (mem_parts_move (by simp)).2
      (Or.inr ⟨_, mem_examplePartition, by decide, by decide⟩)

/-- **What the Louvain algorithm does not guarantee** (`louvain-guarantees-fail`), the empty cells
of Table 1: the partition of the example is stable, and remains so in all later iterations, but its
communities are not all `γ`-connected, subpartition `γ`-dense, uniformly `γ`-dense or subset
optimal. -/
theorem louvain_guarantees_fail :
    LouvainIteration (1 / 7) (exampleGraph 0 le_rfl) examplePartition examplePartition ∧
      (∀ X : ℕ → Partition (Fin 12), X 0 = examplePartition →
        (∀ t, LouvainIteration (1 / 7) (exampleGraph 0 le_rfl) (X t) (X (t + 1))) →
        ∀ t, X t = examplePartition) ∧
      (¬ ∀ C ∈ examplePartition.parts, ConnectedSet (exampleGraph 0 le_rfl) (1 / 7) C) ∧
      (¬ ∀ C ∈ examplePartition.parts,
        SubpartitionDenseSet (exampleGraph 0 le_rfl) (1 / 7) examplePartition C) ∧
      ¬ UniformlyDense (exampleGraph 0 le_rfl) (1 / 7) examplePartition ∧
      ¬ SubsetOptimal (exampleGraph 0 le_rfl) (1 / 7) examplePartition := by
  have h := example_louvain le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h' : LouvainIteration (1 / 7) (exampleGraph 0 le_rfl) examplePartition examplePartition :=
    (louvainIteration_iff_eq (example_nodeOptimal le_rfl (by norm_num)) (louvain_separated h)).2 rfl
  have h1 : ¬ ∀ C ∈ examplePartition.parts, ConnectedSet (exampleGraph 0 le_rfl) (1 / 7) C :=
    fun hC => louvain_disconnected.2.2
      ((hC _ mem_examplePartition).isConnected (fun _ => one_pos) (by norm_num))
  have h2 : ¬ ∀ C ∈ examplePartition.parts,
      SubpartitionDenseSet (exampleGraph 0 le_rfl) (1 / 7) examplePartition C :=
    fun hC => h1 fun C hC' => (hC C hC').connectedSet
  have h3 : ¬ UniformlyDense (exampleGraph 0 le_rfl) (1 / 7) examplePartition :=
    fun hC => h2 hC.subpartitionDense
  exact ⟨h', fun X h0 hX => louvain_stable h' h0 hX, h1, h2, h3, fun hC => h3 hC.uniformlyDense⟩

/-- **The Louvain algorithm may return arbitrarily badly connected communities**
(`louvain-badly-connected`): for every `ε > 0` there is a graph for which it returns, from single
nodes, a connected community `C` with a part `S` such that `E(S, C - S) ≤ ε γ ‖S‖ ‖C - S‖`. -/
theorem louvain_badlyConnected {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : Sym2 (Fin 12) → ℝ) (hw : ∀ e, 0 ≤ w e) (P : Partition (Fin 12)),
      LouvainIteration (1 / 7) (cpm w hw) ⊥ P ∧ ∃ C ∈ P.parts, IsConnected (cpm w hw) C ∧
        ∃ S ⊆ C, S.Nonempty ∧ (C \ S).Nonempty ∧ (cpm w hw).edges S (C \ S) ≤
          ε * (1 / 7 * ((cpm w hw).setSize S * (cpm w hw).setSize (C \ S))) := by
  set δ : ℝ := min (1 / 2) ε with hδ
  have h0 : 0 < δ := lt_min (by norm_num) hε
  have h1 : δ ≤ 1 / 2 := min_le_left _ _
  have h2 : δ ≤ ε := min_le_right _ _
  refine ⟨exampleWeight δ, exampleWeight_nonneg h0.le, examplePartition,
    example_louvain h0.le h1, _, mem_examplePartition, ?_, {1, 2, 3}, by decide, by simp,
    ⟨4, by decide⟩, ?_⟩
  · rw [show ({1, 2, 3, 4, 5, 6} : Finset (Fin 12)) = [6, 4, 5, 2, 3, 1].toFinset by decide]
    refine isConnected_of_attached (w := edgeWeight (exampleEdges 7)) (fun u v h => ?_) (by decide)
      (by decide +kernel)
    have hne : u ≠ v := by
      rintro rfl
      exact absurd h ((by decide +kernel : ∀ u : Fin 12, ¬ 0 < edgeWeight (exampleEdges 7) u u) u)
    have h3 : 0 < 2 * δ * edgeWeight (exampleEdges 7) u v := by positivity
    have h4 : 0 ≤ (1 - 2 * δ) * (edgeWeight (exampleEdges 0) u v : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have h5 := exampleWeight_eq δ hne
    change 0 < exampleWeight δ s(u, v)
    linarith
  · have h3 := (exampleModel h0.le h1).excess_eq_of_sum
      (S := {1, 2, 3}) (T := {1, 2, 3, 4, 5, 6} \ {1, 2, 3}) disjoint_sdiff (z := -18) (z' := -11)
      (by decide +kernel) (by decide +kernel)
    rw [Graph.excess, exampleGraph, setSize_cpm, setSize_cpm,
      show #({1, 2, 3} : Finset (Fin 12)) = 3 by decide,
      show #({1, 2, 3, 4, 5, 6} \ {1, 2, 3} : Finset (Fin 12)) = 3 by decide] at h3
    rw [setSize_cpm, setSize_cpm, show #({1, 2, 3} : Finset (Fin 12)) = 3 by decide,
      show #({1, 2, 3, 4, 5, 6} \ {1, 2, 3} : Finset (Fin 12)) = 3 by decide]
    push_cast at h3 ⊢
    linarith

/-! ### A second iteration -/

/-- The edges of the graph of `louvain_iterated`: the graph of Appendix B, where the community that
node 0 joins is made of two triangles joined by three edges. -/
def iteratedEdges : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 4, 2), (1, 2, 1), (1, 3, 1), (4, 5, 1), (4, 6, 1), (0, 7, 1), (0, 8, 1),
    (0, 9, 1), (0, 10, 1), (0, 11, 1), (0, 12, 1), (7, 8, 1), (7, 9, 1), (8, 9, 1), (10, 11, 1),
    (10, 12, 1), (11, 12, 1), (7, 10, 1), (8, 11, 1), (9, 12, 1)]

/-- The graph of `louvain_iterated`, for the Constant Potts Model. -/
def iteratedGraph : Graph (Fin 13) := cpm (edgeWeights 13 iteratedEdges) (edgeWeights_nonneg _)

/-- The excesses of `iteratedGraph`, times `7`. -/
def iteratedExcess : ℕ → ℕ → ℤ := scaledExcess 7 (edgeWeight iteratedEdges) fun _ => 1

theorem iteratedModel :
    Model iteratedGraph (1 / 7) (.refl _) iteratedExcess iteratedExcess (7 : ℕ) 0 :=
  model_scaledExcess (by norm_num) (by norm_num) (fun _ _ _ => rfl) fun _ => Nat.cast_one.symm

/-- The partition into nodes 0 to 6 and the two triangles. -/
def iteratedLabels₀ (u : ℕ) : ℕ := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2].getD u 0

/-- The partition into nodes 0 to 6 and nodes 7 to 12. -/
def iteratedLabels₁ (u : ℕ) : ℕ := [0, 2, 2].getD (iteratedLabels₀ u) 0

/-- The partition into nodes 1 to 6 and nodes 0, 7, …, 12. -/
def iteratedLabels₂ (u : ℕ) : ℕ := [2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2].getD u 0

/-- The first local moving phase of `louvain_iterated`. -/
theorem iterated_moveNodes : MoveNodes iteratedGraph (1 / 7) ⊥
    (labelled (.refl (Fin 13)) iteratedLabels₀) := by
  have h : labelled (.refl (Fin 13)) iteratedLabels₀ = labelled (.refl (Fin 13))
      fun u => [0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 11, 11, 11].getD u 0 :=
    labelled_congr (by decide +kernel)
  rw [← labelled_id (.refl _), h]
  exact iteratedModel.moveNodes_of_check
    (r := [(1, 0), (4, 0), (2, 0), (3, 0), (5, 0), (6, 0), (7, 8), (8, 8), (9, 8), (10, 11),
      (11, 11), (12, 11), (0, 0)])
    (by decide +kernel) (fun i => i.2) (by decide +kernel) (by decide +kernel)
    (iteratedModel.moveNodes_self_of_check (by decide +kernel) (by decide +kernel)
      (by decide +kernel))

/-- The first iteration of `louvain_iterated`: after the first local moving phase, the two triangles
merge in the aggregate graph. -/
theorem iterated_first : LouvainIteration (1 / 7) iteratedGraph ⊥
    (labelled (.refl (Fin 13)) iteratedLabels₁) := by
  have hL : ∀ i : Fin 13, iteratedLabels₀ i < 3 := by decide +kernel
  have hL' : ∀ c : Fin 3, ∃ i : Fin 13, iteratedLabels₀ i = c := by decide +kernel
  have M := iteratedModel.aggregate (hL := hL) (hL' := hL')
  have hK : ∀ i : Fin 3, [0, 2, 2].getD (i : ℕ) 0 < 3 := by decide
  have h : LouvainIteration (1 / 7) (iteratedGraph.aggregate _) ⊥
      (labelled (labelEquiv (node := .refl (Fin 13)) iteratedLabels₀ hL hL')
        fun c => [0, 2, 2].getD c 0) := by
    rw [← labelled_id (labelEquiv (node := .refl (Fin 13)) iteratedLabels₀ hL hL')]
    exact .of_moveNodes
      (M.moveNodes_of_check (r := [(1, 2), (2, 2), (0, 0)]) (by decide +kernel) (fun i => i.2)
        (by decide +kernel) (by decide +kernel)
        (M.moveNodes_self_of_check hK (by decide +kernel) (by decide +kernel)))
      (M.separated_of_check hK (by decide +kernel) (by decide +kernel))
  have h1 := LouvainIteration.aggregate iterated_moveNodes
    (by rw [card_parts_labelled (hL := hL) (hL' := hL')]; simp) h
  rwa [flatten_labelled] at h1

/-- The second iteration of `louvain_iterated`: node 0 joins the nodes of the triangles. -/
theorem iterated_second : LouvainIteration (1 / 7) iteratedGraph
    (labelled (.refl (Fin 13)) iteratedLabels₁) (labelled (.refl (Fin 13)) iteratedLabels₂) := by
  have hL : ∀ i : Fin 13, iteratedLabels₂ i < 13 := by decide +kernel
  exact .of_moveNodes
    (iteratedModel.moveNodes_of_check
      (r := [(0, 2), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 2), (8, 2), (9, 2),
        (10, 2), (11, 2), (12, 2)]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (iteratedModel.moveNodes_self_of_check hL (by decide +kernel) (by decide +kernel)))
    (iteratedModel.separated_of_check hL (by decide +kernel) (by decide +kernel))

/-- **Iterating the Louvain algorithm may disconnect communities** (`louvain-iterated`): a first
iteration, from single nodes, returns connected communities, and a second one, which increases the
quality, returns a disconnected community. -/
theorem louvain_iterated : ∃ (w : Sym2 (Fin 13) → ℝ) (hw : ∀ e, 0 ≤ w e)
    (P₁ P₂ : Partition (Fin 13)),
    LouvainIteration (1 / 7) (cpm w hw) ⊥ P₁ ∧ (∀ C ∈ P₁.parts, IsConnected (cpm w hw) C) ∧
      LouvainIteration (1 / 7) (cpm w hw) P₁ P₂ ∧
      (cpm w hw).quality (1 / 7) P₁ < (cpm w hw).quality (1 / 7) P₂ ∧
      ∃ C ∈ P₂.parts, ¬ IsConnected (cpm w hw) C := by
  have h1 : ∀ C ∈ (labelled (.refl (Fin 13)) iteratedLabels₁).parts,
      IsConnected iteratedGraph C := by
    have key : ∀ i : Fin 13, cls (.refl (Fin 13)) iteratedLabels₁ (iteratedLabels₁ i) ∈
        [[6, 5, 4, 3, 2, 1, 0].toFinset, [12, 11, 10, 9, 8, 7].toFinset] := by decide +kernel
    have hw : ∀ u v : Fin 13, 0 < edgeWeight iteratedEdges u v → 0 < iteratedGraph.weight s(u, v) :=
      fun _ _ h => Nat.cast_pos.2 h
    intro C hC
    obtain ⟨i, rfl⟩ := mem_parts_labelled.1 hC
    rcases List.mem_pair.1 (key i) with h | h <;> rw [h]
    · exact isConnected_of_attached hw (by decide) (by decide +kernel)
    · exact isConnected_of_attached hw (by decide) (by decide +kernel)
  have h2 : cls (.refl (Fin 13)) iteratedLabels₂ (iteratedLabels₂ 1) ∈
      (labelled (.refl (Fin 13)) iteratedLabels₂).parts := mem_parts_labelled.2 ⟨1, rfl⟩
  have h3 : ¬ IsConnected iteratedGraph
      (cls (.refl (Fin 13)) iteratedLabels₂ (iteratedLabels₂ 1)) := by
    have key : ∀ u ∈ cls (.refl (Fin 13)) iteratedLabels₂ (iteratedLabels₂ 1),
        u ∈ ({1, 2, 3} : Finset (Fin 13)) →
        ∀ v ∈ cls (.refl (Fin 13)) iteratedLabels₂ (iteratedLabels₂ 1),
        v ∉ ({1, 2, 3} : Finset (Fin 13)) → edgeWeight iteratedEdges u v = 0 := by decide +kernel
    exact not_isConnected_of_split (S := {1, 2, 3}) (a := 1) (b := 4) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide) fun u hu hu' v hv hv' =>
        Nat.cast_eq_zero.2 (key u hu hu' v hv hv')
  refine ⟨_, _, _, _, iterated_first, h1, iterated_second, ?_, _, h2, h3⟩
  refine iterated_second.eq_or_lt.resolve_left fun h => h3 (h1 _ ?_)
  rw [← h]
  exact h2

/-! ### An unweighted graph -/

/-- The edges of an unweighted graph whose aggregate graph is the example: each node `x` of the
example is replaced by two adjacent nodes, `2x` and `2x + 1`, an edge of weight `1` by one edge
between two pairs, and an edge of weight `2` by two disjoint ones. -/
def pairedEdges : List (ℕ × ℕ × ℕ) :=
  (List.range 12).map (fun x => (2 * x, 2 * x + 1, 1)) ++
    (exampleEdges 0).flatMap fun e =>
      bif e.2.2.beq 28 then [(2 * e.1, 2 * e.2.1, 1), (2 * e.1 + 1, 2 * e.2.1 + 1, 1)]
      else bif e.2.2.beq 14 then [(2 * e.1, 2 * e.2.1, 1)] else []

/-- The unweighted graph whose aggregate graph is the example. -/
def pairedGraph : SimpleGraph (Fin 24) where
  Adj u v := u ≠ v ∧ edgeWeight pairedEdges u v = 1
  symm.symm _ _ h := ⟨h.1.symm, (edgeWeight_comm _ _ _).trans h.2⟩

instance : DecidableRel pairedGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ edgeWeight pairedEdges u v = 1))

theorem weight_pairedGraph {u v : Fin 24} (h : u ≠ v) :
    (unweighted pairedGraph).weight s(u, v) = edgeWeight pairedEdges u v := by
  have key : ∀ u v : Fin 24,
      edgeWeight pairedEdges u v = 0 ∨ edgeWeight pairedEdges u v = 1 := by decide +kernel
  have h1 : (unweighted pairedGraph).weight s(u, v) =
      if s(u, v) ∈ pairedGraph.edgeSet then 1 else 0 := rfl
  rw [h1]
  rcases key u v with h2 | h2 <;> simp [SimpleGraph.mem_edgeSet, pairedGraph, h, h2]

/-- The excesses of the unweighted graph, times `28`. -/
def pairedExcess : ℕ → ℕ → ℤ := scaledExcess 28 (edgeWeight pairedEdges) fun _ => 1

theorem pairedModel : Model (unweighted pairedGraph) (1 / 28) (.refl _) pairedExcess pairedExcess
    (28 : ℕ) 0 :=
  model_scaledExcess (by norm_num) (by norm_num) (fun _ _ h => weight_pairedGraph h)
    fun _ => Nat.cast_one.symm

/-- The label of a node is the node of the example that it comes from. -/
def pairLabels (u : ℕ) : ℕ := u / 2

theorem pairLabels_lt (i : Fin 24) : pairLabels i < 12 := by
  unfold pairLabels
  omega

theorem exists_pairLabels (c : Fin 12) : ∃ i : Fin 24, pairLabels i = c :=
  ⟨⟨2 * c, by omega⟩, by simp [pairLabels]⟩

/-- The nodes of the aggregate graph, numbered as in the example. -/
def pairEquiv : Fin 12 ≃ (labelled (.refl (Fin 24)) pairLabels).parts :=
  labelEquiv pairLabels pairLabels_lt exists_pairLabels

/-- The local moving phase of the unweighted graph may stop at the pairs. -/
theorem paired_moveNodes : MoveNodes (unweighted pairedGraph) (1 / 28) ⊥
    (labelled (.refl (Fin 24)) pairLabels) := by
  have h : labelled (.refl (Fin 24)) pairLabels = labelled (.refl (Fin 24))
      fun u => u / 2 * 2 + 1 := labelled_congr (by decide +kernel)
  rw [← labelled_id (.refl _), h]
  exact pairedModel.moveNodes_of_check
    (r := (List.finRange 24).map fun v => (v, (v : ℕ) / 2 * 2 + 1))
    (by decide +kernel) (fun i => i.2) (by decide +kernel) (by decide +kernel)
    (pairedModel.moveNodes_self_of_check (by decide +kernel) (by decide +kernel)
      (by decide +kernel))

/-- **The example is an aggregate graph of an unweighted graph**: at the resolution `1 / 28`, where
the nodes have size `2`, the excesses of the aggregate graph are those of the example at the
resolution `1 / 7`. -/
theorem pairedModel_aggregate : Model ((unweighted pairedGraph).aggregate (labelled (.refl _)
    pairLabels)) (1 / 28) pairEquiv (exampleExcess 0) (exampleExcess 7) 14 0 := by
  have M := pairedModel.aggregate (hL := pairLabels_lt) (hL' := exists_pairLabels)
  refine ⟨by norm_num, le_rfl, zero_le_one, fun i => by simp [exampleExcess], fun i j h => ?_⟩
  have key : ∀ i j : Fin 12, i ≠ j →
      (bif (i : ℕ).beq j then 0 else pairScore pairedExcess 24 pairLabels i j) =
        2 * exampleExcess 0 i j := by decide +kernel
  have h1 := M.excess_node i j h
  rw [key i j h] at h1
  push_cast at h1
  change _ * Graph.excess _ _ {pairEquiv i} {pairEquiv j} = _ at h1
  linarith

/-- **Disconnected communities in an unweighted graph** (`louvain-unweighted`): the example of
Appendix B, without its extra edge, is the aggregate graph of an unweighted graph by the partition
`Q` that the local moving phase finds from single nodes, up to the self-loops. The Louvain algorithm
then goes on as in the example, and returns a disconnected community. The nodes of the aggregate
graph have size `2`, and the resolution is `1 / 28` instead of `1 / 7`. -/
theorem louvain_unweighted : ∃ (H : SimpleGraph (Fin 24)) (_ : DecidableRel H.Adj)
    (Q P : Partition (Fin 24)) (e : Fin 12 ≃ Q.parts),
    MoveNodes (unweighted H) (1 / 28) ⊥ Q ∧ (∀ C ∈ Q.parts, #C = 2) ∧
      (∀ u v, u ≠ v → ((unweighted H).aggregate Q).weight s(e u, e v) = exampleWeight 0 s(u, v)) ∧
      LouvainIteration (1 / 28) (unweighted H) ⊥ P ∧ Q ≤ P ∧
      ∃ C ∈ P.parts, ¬ IsConnected (unweighted H) C := by
  have hcard : ∀ c : Fin 12, #(cls (.refl (Fin 24)) pairLabels c) = 2 := by decide +kernel
  refine ⟨pairedGraph, inferInstance, _, labelled (.refl _) fun u => exampleLabels (pairLabels u),
    pairEquiv, paired_moveNodes, fun C hC => ?_, fun u v h => ?_, ?_, ?_,
    cls (.refl (Fin 24)) (fun u => exampleLabels (pairLabels u)) 0,
    mem_parts_labelled.2 ⟨2, by decide +kernel⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := mem_parts_labelled.1 hC
    exact hcard ⟨pairLabels i, pairLabels_lt i⟩
  · have h1 := pairedModel_aggregate.excess_node u v h
    have h2 := (exampleModel le_rfl (by norm_num)).excess_node u v h
    have hs : ∀ c, ((unweighted pairedGraph).aggregate (labelled (.refl _) pairLabels)).setSize
        {pairEquiv c} = 2 := fun c => by
      rw [Graph.setSize_aggregate, flat_singleton, pairEquiv, labelEquiv_apply, unweighted,
        setSize_cpm, hcard, Nat.cast_ofNat]
    rw [Graph.excess, Graph.edges_singleton_singleton _ (pairEquiv.injective.ne h), hs, hs] at h1
    rw [Equiv.refl_apply, Equiv.refl_apply, Graph.excess, Graph.edges_singleton_singleton _ h,
      exampleGraph, setSize_cpm, setSize_cpm, card_singleton, card_singleton] at h2
    change 14 * (exampleWeight 0 s(u, v) - _) = _ at h2
    push_cast at h2
    linarith
  · have h := LouvainIteration.aggregate paired_moveNodes
      (by rw [card_parts_labelled (hL := pairLabels_lt) (hL' := exists_pairLabels)]; simp)
      (example_run pairedModel_aggregate)
    rwa [pairEquiv, flatten_labelled] at h
  · intro C hC
    obtain ⟨i, rfl⟩ := mem_parts_labelled.1 hC
    exact ⟨_, mem_parts_labelled.2 ⟨i, rfl⟩,
      fun x hx => mem_cls.2 (congrArg exampleLabels (mem_cls.1 hx))⟩
  · have key : ∀ u ∈ cls (.refl (Fin 24)) (fun u => exampleLabels (pairLabels u)) 0,
        u ∈ ({2, 3, 4, 5, 6, 7} : Finset (Fin 24)) →
        ∀ v ∈ cls (.refl (Fin 24)) (fun u => exampleLabels (pairLabels u)) 0,
        v ∉ ({2, 3, 4, 5, 6, 7} : Finset (Fin 24)) →
          u ≠ v ∧ edgeWeight pairedEdges u v = 0 := by
      decide +kernel
    refine not_isConnected_of_split (S := {2, 3, 4, 5, 6, 7}) (a := 2) (b := 8) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide) fun u hu hu' v hv hv' => ?_
    obtain ⟨h1, h2⟩ := key u hu hu' v hv hv'
    rw [weight_pairedGraph h1, h2, Nat.cast_zero]

/-! ### A smaller unweighted graph -/

/-- The edges of the graph of `louvain_unweighted_direct`: nodes 0 and 1 are adjacent, and joined to
nodes 2 and 3, which have two more neighbours each; nodes 8 to 13 are a complete graph, and each of
them is joined to node 0 or to node 1. -/
def unweightedEdges : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 1), (0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 3, 1), (2, 4, 1), (2, 5, 1), (3, 6, 1),
    (3, 7, 1), (0, 8, 1), (0, 10, 1), (0, 12, 1), (1, 9, 1), (1, 11, 1), (1, 13, 1), (8, 9, 1),
    (8, 10, 1), (8, 11, 1), (8, 12, 1), (8, 13, 1), (9, 10, 1), (9, 11, 1), (9, 12, 1), (9, 13, 1),
    (10, 11, 1), (10, 12, 1), (10, 13, 1), (11, 12, 1), (11, 13, 1), (12, 13, 1)]

/-- The graph of `louvain_unweighted_direct`. -/
def unweightedExample : SimpleGraph (Fin 14) where
  Adj u v := u ≠ v ∧ edgeWeight unweightedEdges u v = 1
  symm.symm _ _ h := ⟨h.1.symm, (edgeWeight_comm _ _ _).trans h.2⟩

instance : DecidableRel unweightedExample.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ edgeWeight unweightedEdges u v = 1))

theorem weight_unweightedExample {u v : Fin 14} (h : u ≠ v) :
    (unweighted unweightedExample).weight s(u, v) = edgeWeight unweightedEdges u v := by
  have key : ∀ u v : Fin 14,
      edgeWeight unweightedEdges u v = 0 ∨ edgeWeight unweightedEdges u v = 1 := by decide +kernel
  have h1 : (unweighted unweightedExample).weight s(u, v) =
      if s(u, v) ∈ unweightedExample.edgeSet then 1 else 0 := rfl
  rw [h1]
  rcases key u v with h2 | h2 <;> simp [SimpleGraph.mem_edgeSet, unweightedExample, h, h2]

/-- The excesses of the graph of `louvain_unweighted_direct`, times `8`. -/
def unweightedExcess : ℕ → ℕ → ℤ := scaledExcess 8 (edgeWeight unweightedEdges) fun _ => 1

theorem unweightedModel : Model (unweighted unweightedExample) (1 / 8) (.refl _) unweightedExcess
    unweightedExcess (8 : ℕ) 0 :=
  model_scaledExcess (by norm_num) (by norm_num) (fun _ _ h => weight_unweightedExample h)
    fun _ => Nat.cast_one.symm

/-- The partition into nodes 2 to 7 and the other nodes. -/
def unweightedLabels (u : ℕ) : ℕ := [9, 9, 1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9].getD u 0

/-- An unweighted graph on 14 nodes for which the Louvain algorithm returns a disconnected
community, with `γ = 1/8`: nodes 0 and 1 take the place of node 0 of Appendix B, and the algorithm
runs on the graph directly, without an aggregate graph. `louvain_unweighted` follows the paper's
argument, on a larger graph. -/
theorem louvain_unweighted_direct : ∃ (H : SimpleGraph (Fin 14)) (_ : DecidableRel H.Adj)
    (P : Partition (Fin 14)), LouvainIteration (1 / 8) (unweighted H) ⊥ P ∧
      ∃ C ∈ P.parts, ¬ IsConnected (unweighted H) C := by
  have hL : ∀ i : Fin 14, unweightedLabels i < 14 := by decide +kernel
  refine ⟨unweightedExample, inferInstance, labelled (.refl _) unweightedLabels, ?_,
    cls (.refl (Fin 14)) unweightedLabels (unweightedLabels 2), mem_parts_labelled.2 ⟨2, rfl⟩, ?_⟩
  · rw [← labelled_id (.refl _)]
    refine .of_moveNodes ?_ (unweightedModel.separated_of_check hL (by decide +kernel)
      (by decide +kernel))
    refine unweightedModel.moveNodes_of_check
      (L' := fun u => [1, 1, 1, 1, 1, 1, 1, 1, 9, 9, 9, 9, 9, 9].getD u 0)
      (r := [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 9), (9, 9),
        (10, 9), (11, 9), (12, 9), (13, 9)])
      (by decide +kernel) (fun i => i.2) (by decide +kernel) (by decide +kernel) ?_
    refine unweightedModel.moveNodes_of_check (L' := unweightedLabels)
      (r := [(0, 9), (1, 9), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 9), (9, 9),
        (10, 9), (11, 9), (12, 9), (13, 9)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    exact unweightedModel.moveNodes_self_of_check hL (by decide +kernel) (by decide +kernel)
  · have key : ∀ u ∈ cls (.refl (Fin 14)) unweightedLabels (unweightedLabels 2),
        u ∈ ({2, 4, 5} : Finset (Fin 14)) →
        ∀ v ∈ cls (.refl (Fin 14)) unweightedLabels (unweightedLabels 2),
        v ∉ ({2, 4, 5} : Finset (Fin 14)) → u ≠ v ∧ edgeWeight unweightedEdges u v = 0 := by
      decide +kernel
    refine not_isConnected_of_split (S := {2, 4, 5}) (a := 2) (b := 3) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide) fun u hu hu' v hv hv' => ?_
    obtain ⟨h1, h2⟩ := key u hu hu' v hv hv'
    rw [weight_unweightedExample h1, h2, Nat.cast_zero]

/-! ### Modularity -/

/-- The edges of the graph of `louvain_modularity`: the graph of Appendix B with one more node in
the community that node 0 joins, and a separate edge of weight `32`. -/
def modularityEdges : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 4, 2), (1, 2, 1), (1, 3, 1), (4, 5, 1), (4, 6, 1), (0, 7, 1), (0, 8, 1),
    (0, 9, 1), (0, 10, 1), (0, 11, 1), (0, 12, 1), (7, 8, 1), (7, 9, 1), (7, 10, 1), (7, 11, 1),
    (7, 12, 1), (8, 9, 1), (8, 10, 1), (8, 11, 1), (8, 12, 1), (9, 10, 1), (9, 11, 1), (9, 12, 1),
    (10, 11, 1), (10, 12, 1), (11, 12, 1), (13, 14, 32)]

/-- The degrees of the graph of `louvain_modularity`. -/
def modularityDegrees (u : ℕ) : ℕ := [10, 4, 1, 1, 4, 1, 1, 6, 6, 6, 6, 6, 6, 32, 32].getD u 0

/-- The graph of `louvain_modularity`, with the degrees as sizes. -/
def modularityGraph : Graph (Fin 15) :=
  modularity (edgeWeights 15 modularityEdges) (edgeWeights_nonneg _)

theorem size_modularityGraph (v : Fin 15) : modularityGraph.size v = modularityDegrees v := by
  have key : ∀ v : Fin 15, (∑ u : Fin 15, edgeWeight modularityEdges v u) +
      edgeWeight modularityEdges v v = modularityDegrees v := by decide +kernel
  rw [← key v]
  push_cast
  rfl

theorem totalWeight_modularityEdges : totalWeight (edgeWeights 15 modularityEdges) = 61 := by
  have h : ∑ v : Fin 15, modularityDegrees v = 2 * 61 := by decide +kernel
  have h1 := setSize_univ_modularity _ (edgeWeights_nonneg (n := 15) modularityEdges)
  have h2 : modularityGraph.setSize univ = 2 * 61 :=
    (sum_congr rfl fun v _ => size_modularityGraph v).trans (mod_cast h)
  exact mul_left_cancel₀ two_ne_zero (h1.symm.trans h2)

/-- The excesses of the graph of `louvain_modularity`, times `122`. -/
def modularityExcess : ℕ → ℕ → ℤ := scaledExcess 122 (edgeWeight modularityEdges) modularityDegrees

theorem modularityModel : Model modularityGraph
    (1 / (2 * totalWeight (edgeWeights 15 modularityEdges))) (.refl _) modularityExcess
      modularityExcess (122 : ℕ) 0 :=
  model_scaledExcess (by norm_num) (by rw [totalWeight_modularityEdges]; norm_num)
    (fun _ _ _ => rfl) size_modularityGraph

/-- The partition into nodes 1 to 6, nodes 0, 7, …, 12, and nodes 13 and 14. -/
def modularityLabels (u : ℕ) : ℕ := [12, 0, 0, 0, 0, 0, 0, 12, 12, 12, 12, 12, 12, 14, 14].getD u 0

/-- **Disconnected communities for modularity** (`louvain-modularity`), with the usual resolution
`γ = 1`. -/
theorem louvain_modularity : ∃ (w : Sym2 (Fin 15) → ℝ) (hw : ∀ e, 0 ≤ w e) (P : Partition (Fin 15)),
    0 < totalWeight w ∧ LouvainIteration (1 / (2 * totalWeight w)) (modularity w hw) ⊥ P ∧
      ∃ C ∈ P.parts, ¬ IsConnected (modularity w hw) C := by
  have hL : ∀ i : Fin 15, modularityLabels i < 15 := by decide +kernel
  refine ⟨edgeWeights 15 modularityEdges, edgeWeights_nonneg _, labelled (.refl _) modularityLabels,
    ?_, ?_, cls (.refl (Fin 15)) modularityLabels (modularityLabels 1),
    mem_parts_labelled.2 ⟨1, rfl⟩, ?_⟩
  · rw [totalWeight_modularityEdges]
    norm_num
  · rw [← labelled_id (.refl _)]
    exact .of_moveNodes
      (modularityModel.moveNodes_of_check
        (r := [(1, 0), (4, 0), (2, 0), (3, 0), (5, 0), (6, 0), (7, 12), (8, 12), (9, 12), (10, 12),
          (11, 12), (12, 12), (0, 12), (13, 14), (14, 14)])
        (by decide +kernel) (fun i => i.2) (by decide +kernel) (by decide +kernel)
        (modularityModel.moveNodes_self_of_check hL (by decide +kernel) (by decide +kernel)))
      (modularityModel.separated_of_check hL (by decide +kernel) (by decide +kernel))
  · have key : ∀ u ∈ cls (.refl (Fin 15)) modularityLabels (modularityLabels 1),
        u ∈ ({1, 2, 3} : Finset (Fin 15)) →
        ∀ v ∈ cls (.refl (Fin 15)) modularityLabels (modularityLabels 1),
        v ∉ ({1, 2, 3} : Finset (Fin 15)) → edgeWeight modularityEdges u v = 0 := by decide +kernel
    exact not_isConnected_of_split (S := {1, 2, 3}) (a := 1) (b := 4) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide) fun u hu hu' v hv hv' =>
        Nat.cast_eq_zero.2 (key u hu hu' v hv hv')

end Leiden

end
