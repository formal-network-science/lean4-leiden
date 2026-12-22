module

public import Leiden.Bounds.Optimality
public import Leiden.Bounds.Resolution
public import Leiden.Guarantees.Examples
public import Leiden.Guarantees.Subnetwork
public import Leiden.Louvain.Examples
public import Leiden.Probability.Convergence
public import Leiden.Reachability.Greedy

/-! # Leiden (Traag, Waltman, van Eck 2019): the proofs of the statements of record

Restates each theorem of `Leiden.Challenge` word for word, in the namespace `LeidenChallenge`, and
proves it from the library, where each has a copy of the same name in the namespace `Leiden`. It is
the entry point of the library. -/

@[expose] public section

universe u

namespace LeidenChallenge

open Finset Leiden
open scoped ENNReal

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ θ : ℝ}

/-! ### The quality functions -/

/-- **The Constant Potts Model** (`eq:CPM`): `H(G, P) = ∑_C [E(C, C) - γ (|C| choose 2)]`. -/
theorem quality_cpm (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (γ : ℝ) (P : Partition V) :
    (cpm w hw).quality γ P = ∑ C ∈ P.parts, ((cpm w hw).edges C C - γ * ((#C).choose 2 : ℕ)) :=
  Leiden.quality_cpm w hw γ P

/-- **Modularity** (`eq:modularity`): with degrees as sizes and the resolution `γ / 2m`, the quality
is `m` times the modularity plus the constant `γ / 2`. -/
theorem quality_modularity (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (hm : 0 < totalWeight w) (γ : ℝ)
    (P : Partition V) :
    (modularity w hw).quality (γ / (2 * totalWeight w)) P =
      totalWeight w * newmanModularity w hw γ P + γ / 2 :=
  Leiden.quality_modularity w hw hm γ P

/-- **Aggregation keeps the quality** (`quality-aggregate`): a partition of a graph and the
partition of its aggregate graph into single nodes have the same quality. -/
theorem quality_aggregate_bot (G : Graph V) (γ : ℝ) (P : Partition V) :
    (G.aggregate P).quality γ ⊥ = G.quality γ P :=
  G.quality_aggregate_bot γ P

/-! ### Reachability of optimal partitions -/

/-- **Theorem 1** (`thm:optimal_seq`): for an optimal partition `P*` there is a non-decreasing move
sequence of `n - |P*|` moves from the partition into single nodes to `P*`. -/
theorem theorem1 {Pstar : Partition V} (h : IsOptimal G γ Pstar) :
    ∃ X : ℕ → Partition V, X 0 = ⊥ ∧ X (Fintype.card V - #Pstar.parts) = Pstar ∧
      IsMoveSequence X (Fintype.card V - #Pstar.parts) ∧
      ∀ t < Fintype.card V - #Pstar.parts, G.quality γ (X t) ≤ G.quality γ (X (t + 1)) :=
  Leiden.theorem1 h

/-- **An optimal partition that no greedy move sequence reaches** (`greedy-unreachable`): from
single nodes, a greedy move sequence that cannot be continued with a gain ends in the partition of
Fig. C.1(a), and none reaches the optimal partition of Fig. C.1(b). -/
theorem greedy_example : IsOptimal greedyGraph 1 greedyOptimum ∧
    ∀ (X : ℕ → Partition (Fin 8)) (τ : ℕ), X 0 = ⊥ → IsGreedySequence greedyGraph 1 X τ →
      X τ ≠ greedyOptimum ∧ (NodeOptimal greedyGraph 1 (X τ) → X τ = greedyPartition) :=
  Leiden.greedy_example

/-! ### The Louvain algorithm -/

/-- **Each iteration of the Louvain algorithm returns a `γ`-separated partition**
(`louvain-separated`). -/
theorem louvain_separated {P P' : Partition V} (h : LouvainIteration γ G P P') :
    Separated G γ P' :=
  Leiden.louvain_separated h

/-- **A stable partition of the Louvain algorithm is node optimal** (`louvain-node-optimal`). -/
theorem louvain_nodeOptimal {P : Partition V} (h : LouvainIteration γ G P P) :
    NodeOptimal G γ P :=
  Leiden.louvain_nodeOptimal h

/-- **The Louvain algorithm may return disconnected communities** (`louvain-disconnected`). -/
theorem louvain_disconnected :
    LouvainIteration (1 / 7) (exampleGraph 0 le_rfl) ⊥ examplePartition ∧
      {1, 2, 3, 4, 5, 6} ∈ examplePartition.parts ∧
      ¬ IsConnected (exampleGraph 0 le_rfl) {1, 2, 3, 4, 5, 6} :=
  Leiden.louvain_disconnected

/-- **The Louvain algorithm may return arbitrarily badly connected communities**
(`louvain-badly-connected`): for every `ε > 0` there is a graph for which it returns, from single
nodes, a connected community `C` with a part `S` such that `E(S, C - S) ≤ ε γ ‖S‖ ‖C - S‖`. -/
theorem louvain_badlyConnected {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : Sym2 (Fin 12) → ℝ) (hw : ∀ e, 0 ≤ w e) (P : Partition (Fin 12)),
      LouvainIteration (1 / 7) (cpm w hw) ⊥ P ∧ ∃ C ∈ P.parts, IsConnected (cpm w hw) C ∧
        ∃ S ⊆ C, S.Nonempty ∧ (C \ S).Nonempty ∧ (cpm w hw).edges S (C \ S) ≤
          ε * (1 / 7 * ((cpm w hw).setSize S * (cpm w hw).setSize (C \ S))) :=
  Leiden.louvain_badlyConnected hε

/-! ### The guarantees of the Leiden algorithm -/

/-- From any partition, some choices let an iteration of the Leiden algorithm stop. -/
theorem exists_leidenIteration (G : Graph V) (γ : ℝ) (P : Partition V) :
    ∃ P', LeidenIteration γ G P P' :=
  Leiden.exists_leidenIteration G γ P

/-- **Theorem 4** (`thm:gamma_separation`): each iteration of the Leiden algorithm returns a
`γ`-separated partition. -/
theorem theorem4 (hγ : 0 < γ) {P P' : Partition V} (h : LeidenIteration γ G P P') :
    Separated G γ P' :=
  Leiden.theorem4 hγ h

/-- **Theorem 5** (`thm:gamma_connectedness`): each iteration of the Leiden algorithm returns a
`γ`-connected partition. -/
theorem theorem5 {P P' : Partition V} (h : LeidenIteration γ G P P') :
    ∀ C ∈ P'.parts, ConnectedSet G γ C :=
  Leiden.theorem5 h

/-- **The communities found by the Leiden algorithm are connected** (`leiden-connected`), whatever
the partition it starts from, when every node has a positive size: for modularity, when no node is
isolated. -/
theorem leiden_isConnected (hpos : ∀ v, 0 < G.size v) (hγ : 0 < γ) {P P' : Partition V}
    (h : LeidenIteration γ G P P') : ∀ C ∈ P'.parts, IsConnected G C :=
  Leiden.leiden_isConnected hpos hγ h

/-- **Theorem 6** (`thm:subpartition_gamma_density`): a stable partition of the Leiden algorithm is
subpartition `γ`-dense. -/
theorem theorem6 {P : Partition V} (h : LeidenIteration γ G P P) :
    ∀ C ∈ P.parts, SubpartitionDenseSet G γ P C :=
  Leiden.theorem6 h

/-- **Theorem 7** (`thm:node_optimality`): a stable partition of the Leiden algorithm is node
optimal. -/
theorem theorem7 {P : Partition V} (h : LeidenIteration γ G P P) :
    NodeOptimal G γ P :=
  Leiden.theorem7 h

/-- **Lemma 8** (`lem:convergence`): the partitions of a sequence of iterations of the Leiden
algorithm are the same from some iteration on. -/
theorem lemma8 {X : ℕ → Partition V} (hX : ∀ t, LeidenIteration γ G (X t) (X (t + 1))) :
    ∃ τ, ∀ t ≥ τ, X t = X τ :=
  Leiden.lemma8 hX

/-- **Theorem 11** (`thm:subset_optimality`): a partition is asymptotically stable if and only if it
is subset optimal. -/
theorem theorem11 {P : Partition V} :
    AsymptoticallyStable G γ P ↔ SubsetOptimal G γ P :=
  Leiden.theorem11

/-- **Corollary 12** (`cor:uniform`): an asymptotically stable partition is uniformly `γ`-dense. -/
theorem corollary12 {P : Partition V} (h : AsymptoticallyStable G γ P) :
    UniformlyDense G γ P :=
  Leiden.corollary12 h

/-! ### The probabilities -/

/-- **The possible outputs are those of positive probability** (`law-support`). -/
theorem leidenLaw_ne_zero_iff {P P' : Partition V} :
    leidenLaw G γ θ P P' ≠ 0 ↔ LeidenIteration γ G P P' :=
  Leiden.leidenLaw_ne_zero_iff

/-- **An iteration of the Leiden algorithm stops with probability one** (`leiden-stops`): the
probabilities of its outputs add up to `1`. -/
theorem sum_leidenLaw (G : Graph V) (γ θ : ℝ) (P : Partition V) :
    ∑ P', leidenLaw G γ θ P P' = 1 :=
  Leiden.sum_leidenLaw G γ θ P

/-- The iterated Leiden algorithm exists as a process. -/
theorem exists_isLeidenProcess (G : Graph V) (γ θ : ℝ) (P₀ : Partition V) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure μ) (X : ℕ → Ω → Partition V),
      IsLeidenProcess G γ θ P₀ μ X :=
  Leiden.exists_isLeidenProcess G γ θ P₀

/-- **The iterated Leiden algorithm converges to a subset optimal partition** (`leiden-converges`),
almost surely, from any partition. -/
theorem leiden_converges {Ω : Type*} [MeasurableSpace Ω] {P₀ : Partition V}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {X : ℕ → Ω → Partition V}
    (h : IsLeidenProcess G γ θ P₀ μ X) :
    ∀ᵐ ω ∂μ, ∃ τ, (∀ t ≥ τ, X t ω = X τ ω) ∧ SubsetOptimal G γ (X τ ω) :=
  Leiden.leiden_converges h

/-! ### The bound on optimality -/

/-- **Theorem 14** (`thm:bound_external_edges`): in an unweighted graph, for `0 < γ ≤ 1`, the
quality of an optimal partition exceeds that of a uniformly `γ`-dense partition by at most `1 - γ`
times the number of edges between its communities. The paper does not state the hypothesis `γ ≤ 1`,
without which the bound fails. -/
theorem theorem14 (H : SimpleGraph V) [DecidableRel H.Adj] (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {P Pstar : Partition V} (hP : UniformlyDense (unweighted H) γ P)
    (hopt : IsOptimal (unweighted H) γ Pstar) :
    (unweighted H).quality γ Pstar - (unweighted H).quality γ P ≤
      (1 - γ) * (1 / 2 * ∑ x ∈ P.parts.offDiag, (unweighted H).edges x.1 x.2) :=
  Leiden.theorem14 H hγ hγ1 hP hopt

end LeidenChallenge
