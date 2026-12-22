module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Sym.Card
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Partition.Finpartition

/-! # Leiden (Traag, Waltman, van Eck 2019): the statements of record

V. A. Traag, L. Waltman and N. J. van Eck, *From Louvain to Leiden: guaranteeing well-connected
communities*, Scientific Reports 9, 5233 (2019), <https://doi.org/10.1038/s41598-019-41695-z>
(arXiv:1810.08473v3).

The paper's main results, with `sorry` proofs, in the namespace `LeidenChallenge`. This module
imports only Lean and Mathlib.

## Conventions

- A graph (`Graph V`) has nonnegative edge weights on the unordered pairs of nodes (`s(v, v)`: the
  self-loops of `v`) and a size `‖v‖ ≥ 0` for each node, positive for a node with an edge to another
  one. The size is `1` for the Constant Potts Model (`cpm`, `unweighted`), the degree for modularity
  (`modularity`, with the resolution `γ / 2m`), and the size of the community in an aggregate graph.
  The guarantees and Theorem 1 are for this common form; the examples and Theorem 14 are for the
  Constant Potts Model.
- A partition is a `Finpartition` of the set of all nodes. Mathlib's `⊥` is the partition into
  single nodes. `P.part v` is the community of `v`.
- `G.edges C D` is `E(C, D)`, where an edge inside `C ∩ D` counts once; `G.setSize C` is `‖C‖`.
  `G.quality γ P` is `H(G, P)`, and `G.delta γ P S D` is `ΔH_P(S ↦ D)`; `D = ∅` is the empty
  community.
- `MoveNodes`, `MoveNodesFast`, `MergeNodesSubset`, `RefinePartition`, `LouvainIteration` and
  `LeidenIteration` relate the input of each function of the pseudo-code to each output that some
  order of the visits and some random choices give. The nodes of an aggregate graph are the
  communities of the partition; `flatten` is `flat*`.
- `leidenLaw G γ θ P P'` is the probability that an iteration from `P` returns `P'`: orders and ties
  are uniformly random, and the mergers of the refinement phase follow the probabilities of the
  pseudo-code with the parameter `θ`.

## The statements

- `quality_cpm`, `quality_modularity`, `quality_aggregate_bot`: `H` is the Constant Potts Model for
  sizes `1`; for degrees it is `m` times Newman and Girvan's modularity plus the constant `γ / 2`
  (the paper writes the factor as `2m`); aggregation keeps it.
- `theorem1`: an optimal partition `P*` of `n` nodes can be reached from single nodes by `n - |P*|`
  moves of single nodes that never decrease the quality. `greedy_example`: not always by greedy
  moves. On the graph of Fig. C.1 none of them reaches the optimal partition, and when no node can
  be moved with a gain any more, they are at the partition of Fig. C.1(a).
- `louvain_separated`, `louvain_nodeOptimal`: each iteration of the Louvain algorithm returns a
  partition of which no two communities can be merged with a gain, and when an iteration keeps the
  partition, no node can be moved with a gain.
  `louvain_disconnected`, `louvain_badlyConnected`: on the graph of Appendix B it returns a
  disconnected community, and on a variant of it a connected one held together by an edge as weak as
  one wants.
- `theorem4`, `theorem5`, `leiden_isConnected`: each iteration of the Leiden algorithm returns
  `γ`-separated, `γ`-connected and connected communities. Separation and connectivity assume
  `γ > 0`, as the paper does throughout. Connectivity also assumes that every node has a positive
  size, which the paper does not state: for modularity, an isolated node has size `0` and may be
  left in a community of others. `theorem6`, `theorem7`: when an iteration keeps the partition, it
  is subpartition `γ`-dense and node optimal. `lemma8`: the iterations are eventually constant.
  `theorem11`, `corollary12`: the asymptotically stable partitions are the subset optimal ones, and
  they are uniformly `γ`-dense. Here a partition is asymptotically stable when no sequence of
  iterations from it, whatever its random choices, ever changes it. `exists_leidenIteration`: an
  iteration has an output.
- `leidenLaw_ne_zero_iff`, `sum_leidenLaw`: the probabilities are those of the possible outputs, and
  add up to `1`: an iteration stops with probability one. `exists_isLeidenProcess`,
  `leiden_converges`: the successive partitions, as a random process, are almost surely constant
  from some iteration on, at a subset optimal partition. They hold for every real `θ`; the paper
  asks for `θ > 0`.
- `theorem14`: the quality of an optimal partition of an unweighted graph exceeds that of a
  uniformly `γ`-dense partition by at most `1 - γ` times the number of edges between the communities
  of the latter, for `0 < γ ≤ 1`. The paper does not state `γ ≤ 1`; for one edge and `γ = 2` the
  bound fails.

The other numbered results (Lemmas 2, 3, 9, 10 and 13), the claims of the paper's text and the
bounds for weighted graphs and for modularity are in the library, `Leiden/`. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
open Finset
open scoped ENNReal

universe u

noncomputable section

namespace Leiden

/-! ### Graphs, partitions and quality -/

/-- A partition of the nodes into nonempty, pairwise disjoint communities. -/
abbrev Partition (V : Type u) [Fintype V] [DecidableEq V] := Finpartition (univ : Finset V)

/-- An undirected graph with nonnegative edge weights (weight `0`: no edge; `s(v, v)`: the
self-loops of `v`), whose nodes have a size `‖v‖`. The size is `1` for the Constant Potts Model
(`cpm`), the degree for modularity (`modularity`), and the total size of the merged nodes in an
aggregate graph (`Graph.aggregate`). In all three, a node with an edge to another node has a
positive size. -/
structure Graph (V : Type u) where
  /-- The weight of the edges between the two ends of an unordered pair. -/
  weight : Sym2 V → ℝ
  /-- The size `‖v‖` of a node. -/
  size : V → ℝ
  weight_nonneg : ∀ e, 0 ≤ weight e
  size_nonneg : ∀ v, 0 ≤ size v
  size_pos_of_edge : ∀ u v, u ≠ v → 0 < weight s(u, v) → 0 < size u

section Quality

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- `E(C, D)`: the total weight of the edges with one end in `C` and the other in `D`. For `C = D`,
each edge inside `C` counts once. -/
def Graph.edges (G : Graph V) (C D : Finset V) : ℝ :=
  ∑ e : Sym2 V with ∃ u ∈ C, ∃ v ∈ D, s(u, v) = e, G.weight e

/-- The recursive size `‖C‖` of a set of nodes: the sum of the sizes of its nodes. -/
def Graph.setSize (G : Graph V) (C : Finset V) : ℝ := ∑ v ∈ C, G.size v

/-- The quality `H(G, P) = ∑_C [E(C, C) - γ ‖C‖ (‖C‖ - 1) / 2]`. -/
def Graph.quality (G : Graph V) (γ : ℝ) (P : Partition V) : ℝ :=
  ∑ C ∈ P.parts, (G.edges C C - γ * (G.setSize C * (G.setSize C - 1) / 2))

/-- A weighted graph as the Constant Potts Model sees it: every node has size `1`. -/
def cpm (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) : Graph V where
  weight := w
  size _ := 1
  weight_nonneg := hw
  size_nonneg _ := zero_le_one
  size_pos_of_edge _ _ _ _ := one_pos

/-- An unweighted graph for the Constant Potts Model: weight `1` on the edges of a simple graph. -/
def unweighted (H : SimpleGraph V) [DecidableRel H.Adj] : Graph V :=
  cpm (fun e => if e ∈ H.edgeSet then 1 else 0) fun e => by split_ifs <;> simp

/-- A weighted graph as modularity sees it: the size of a node is its degree, a self-loop counting
twice. Modularity with resolution `γ` is `Graph.quality` with `γ / (2 m)`. -/
def modularity (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) : Graph V where
  weight := w
  size v := (∑ u, w s(v, u)) + w s(v, v)
  weight_nonneg := hw
  size_nonneg _ := add_nonneg (sum_nonneg fun _ _ => hw _) (hw _)
  size_pos_of_edge u v _ h := add_pos_of_pos_of_nonneg
    (h.trans_le (single_le_sum (f := fun x => w s(u, x)) (fun _ _ => hw _) (mem_univ v))) (hw _)

/-- The total weight `m` of the edges. -/
def totalWeight (w : Sym2 V → ℝ) : ℝ := ∑ e, w e

/-- Modularity with the resolution `γ`, as Newman and Girvan (2004) and Reichardt and Bornholdt
(2006) define it: `(1 / 2m) ∑_C (e_C - γ K_C² / 2m)`, where `K_C` is the total degree of the
community and `e_C` twice the weight of the edges inside it. -/
def newmanModularity (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (γ : ℝ) (P : Partition V) : ℝ :=
  1 / (2 * totalWeight w) * ∑ C ∈ P.parts, (2 * (modularity w hw).edges C C -
    γ * (modularity w hw).setSize C ^ 2 / (2 * totalWeight w))

/-- The partition obtained from `P` by moving the set of nodes `S` to the community `D`, a community
of `P` or the empty community `∅`: `S ∪ D` becomes a community, and the other communities lose its
nodes. -/
def move (P : Partition V) (S D : Finset V) : Partition V :=
  if h : S ∪ D = ∅ then P else (P.avoid (S ∪ D)).extend h sdiff_disjoint (by simp)

/-- `ΔH_P(S ↦ D)`: the change of the quality when `S` moves to `D`. -/
def Graph.delta (G : Graph V) (γ : ℝ) (P : Partition V) (S D : Finset V) : ℝ :=
  G.quality γ (move P S D) - G.quality γ P

/-- `P` has the highest quality of all partitions. -/
def IsOptimal (G : Graph V) (γ : ℝ) (P : Partition V) : Prop :=
  ∀ Q : Partition V, G.quality γ Q ≤ G.quality γ P

/-! ### Aggregation -/

/-- The partition of the nodes by the values of `f`: two nodes are together when `f` takes the same
value on them. -/
def partitionBy {β : Type*} [DecidableEq β] (f : V → β) : Partition V :=
  letI : DecidableRel (Setoid.ker f) := fun u v => decEq (f u) (f v)
  Finpartition.ofSetoid (Setoid.ker f)

/-- The community of a node, as an element of the partition. -/
def community (P : Partition V) (v : V) : P.parts := ⟨P.part v, P.part_mem.2 (mem_univ v)⟩

/-- `AggregateGraph(G, P)`: its nodes are the communities of `P`, and each edge `(u, v)` of `G`
gives an edge between the communities of `u` and `v`. -/
def Graph.aggregate (G : Graph V) (P : Partition V) : Graph P.parts where
  weight e' := ∑ e : Sym2 V with e.map (community P) = e', G.weight e
  size C := G.setSize C
  weight_nonneg _ := sum_nonneg fun e _ => G.weight_nonneg e
  size_nonneg _ := sum_nonneg fun v _ => G.size_nonneg v
  size_pos_of_edge C D hCD h := by
    obtain ⟨e, he, hw⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    induction e with | _ u v
    have key : ∀ u v, community P u ≠ community P v → 0 < G.weight s(u, v) →
        0 < G.setSize (community P u) := fun u v h h' =>
      (G.size_pos_of_edge u v (fun e => h (e ▸ rfl)) h').trans_le (single_le_sum
        (fun x _ => G.size_nonneg x) (P.mem_part_self.2 (mem_univ u)))
    have hw' := (G.weight_nonneg s(u, v)).lt_of_ne' hw
    rcases Sym2.eq_iff.1 (mem_filter.1 he).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key u v hCD hw'
    · exact key v u hCD (Sym2.eq_swap ▸ hw')

/-- `flat*(Q)`: the partition of the nodes given by a partition `Q` of the communities of `R`. Two
nodes are together when `Q` puts their communities together. -/
def flatten (R : Partition V) (Q : Partition R.parts) : Partition V :=
  partitionBy fun v => Q.part (community R v)

/-- The partition `{{A ∈ R | A ⊆ C} | C ∈ P}` of the communities of a refinement `R` of `P`: two of
them are together when they are in the same community of `P`. -/
def maintain (R P : Partition V) : Partition R.parts :=
  partitionBy fun A => P.parts.filter fun C => A.1 ⊆ C

end Quality

/-! ### The algorithms, as relations between their input and their possible outputs

The random and unspecified choices of the pseudo-code (the order in which nodes are visited, the
choice between equally good communities, the random community of a merger) are existential: the
relation holds between the input and every partition that some sequence of choices returns. -/

/-- The orderings of a finite set. -/
def orders {α : Type*} [DecidableEq α] (S : Finset α) : Finset (List α) :=
  S.toList.permutations.toFinset

/-- `visit step l s t`: from the state `s`, taking a step for each entry of the list `l`, in order,
can lead to the state `t`. -/
def visit {α σ : Type*} (step : α → σ → σ → Prop) : List α → σ → σ → Prop
  | [], s, t => t = s
  | a :: l, s, t => ∃ s', step a s s' ∧ visit step l s' t

section Algorithms

variable {V : Type u} [Fintype V] [DecidableEq V]

open Classical in
/-- `argmax_{C ∈ P ∪ ∅} ΔH_P(v ↦ C)`: the best communities for the node `v`. -/
def bestCommunities (G : Graph V) (γ : ℝ) (P : Partition V) (v : V) : Finset (Finset V) :=
  {C ∈ insert ∅ P.parts | ∀ D ∈ insert ∅ P.parts, G.delta γ P {v} D ≤ G.delta γ P {v} C}

/-- The visit of the node `v` by `MoveNodes`: `v` moves to a best community if this strictly
increases the quality. -/
def MoveStep (G : Graph V) (γ : ℝ) (v : V) (P P' : Partition V) : Prop :=
  ∃ C ∈ bestCommunities G γ P v,
    0 < G.delta γ P {v} C ∧ P' = move P {v} C ∨ ¬ 0 < G.delta γ P {v} C ∧ P' = P

/-- `MoveNodes(G, P)`, the local moving phase of the Louvain algorithm: all nodes are visited, in
any order, again and again until a round does not increase the quality. -/
inductive MoveNodes (G : Graph V) (γ : ℝ) : Partition V → Partition V → Prop
  | stop {P P' : Partition V} {l : List V} (hl : l ∈ orders univ)
      (h : visit (MoveStep G γ) l P P') (hq : ¬ G.quality γ P < G.quality γ P') :
      MoveNodes G γ P P'
  | again {P P' P'' : Partition V} {l : List V} (hl : l ∈ orders univ)
      (h : visit (MoveStep G γ) l P P') (hq : G.quality γ P < G.quality γ P')
      (h' : MoveNodes G γ P' P'') : MoveNodes G γ P P''

open Classical in
/-- `N - Q`: the neighbours of `v` outside its new community `C ∪ {v}` that are not in the queue. -/
def toVisit (G : Graph V) (v : V) (C : Finset V) (Q : List V) : Finset V :=
  {u | 0 < G.weight s(u, v) ∧ u ∉ insert v C ∧ u ∉ Q}

/-- One evaluation of a node by `MoveNodesFast`, between states made of the partition and the queue.
The first node `v` of the queue leaves it. If moving it to a best community `C` strictly increases
the quality, it moves, and its neighbours outside its new community that are not in the queue join
the rear of the queue, in any order. -/
inductive FastStep (G : Graph V) (γ : ℝ) : Partition V × List V → Partition V × List V → Prop
  | stay {P : Partition V} {v : V} {Q : List V} {C : Finset V}
      (hC : C ∈ bestCommunities G γ P v) (h : ¬ 0 < G.delta γ P {v} C) :
      FastStep G γ (P, v :: Q) (P, Q)
  | move {P : Partition V} {v : V} {Q N : List V} {C : Finset V}
      (hC : C ∈ bestCommunities G γ P v) (h : 0 < G.delta γ P {v} C)
      (hN : N ∈ orders (toVisit G v C Q)) :
      FastStep G γ (P, v :: Q) (Leiden.move P {v} C, Q ++ N)

/-- `MoveNodesFast(G, P)`, the local moving phase of the Leiden algorithm: from a queue of all
nodes, in any order, nodes are evaluated until the queue is empty. -/
def MoveNodesFast (G : Graph V) (γ : ℝ) (P P' : Partition V) : Prop :=
  ∃ l ∈ orders (univ : Finset V), Relation.ReflTransGen (FastStep G γ) (P, l) (P', [])

/-- `E(C, S - C) ≥ γ ‖C‖ (‖S‖ - ‖C‖)`: the set `C` is well connected within `S`. -/
def Graph.WellConnected (G : Graph V) (γ : ℝ) (S C : Finset V) : Prop :=
  γ * (G.setSize C * (G.setSize S - G.setSize C)) ≤ G.edges C (S \ C)

open Classical in
/-- `R`: the nodes of `S` that are well connected within `S`. -/
def candidates (G : Graph V) (γ : ℝ) (S : Finset V) : Finset V :=
  {v ∈ S | G.WellConnected γ S {v}}

open Classical in
/-- `T`: the communities of `P` inside `S` that are well connected within `S`. -/
def targets (G : Graph V) (γ : ℝ) (S : Finset V) (P : Partition V) : Finset (Finset V) :=
  {C ∈ P.parts | C ⊆ S ∧ G.WellConnected γ S C}

/-- The visit of the node `v` by `MergeNodesSubset`: if `v` is alone in its community, it moves to a
community of `T` for which the quality does not decrease. -/
def MergeStep (G : Graph V) (γ : ℝ) (S : Finset V) (v : V) (P P' : Partition V) : Prop :=
  {v} ∈ P.parts ∧ (∃ C ∈ targets G γ S P, 0 ≤ G.delta γ P {v} C ∧ P' = move P {v} C) ∨
    {v} ∉ P.parts ∧ P' = P

/-- `MergeNodesSubset(G, P, S)`: the well connected nodes of `S` are visited, in any order. -/
def MergeNodesSubset (G : Graph V) (γ : ℝ) (S : Finset V) (P P' : Partition V) : Prop :=
  ∃ l ∈ orders (candidates G γ S), visit (MergeStep G γ S) l P P'

/-- `RefinePartition(G, P)`: from the partition into single nodes, `MergeNodesSubset` refines each
community of `P`, in any order. -/
def RefinePartition (G : Graph V) (γ : ℝ) (P P' : Partition V) : Prop :=
  ∃ l ∈ orders P.parts, visit (MergeNodesSubset G γ) l ⊥ P'

end Algorithms

/-- `Louvain(G, P)`: one iteration of the Louvain algorithm from the partition `P`. -/
inductive LouvainIteration (γ : ℝ) : ∀ {V : Type u} [Fintype V] [DecidableEq V],
    Graph V → Partition V → Partition V → Prop
  | done {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {P P' : Partition V}
      (h : MoveNodes G γ P P') (hdone : #P'.parts = Fintype.card V) : LouvainIteration γ G P P'
  | aggregate {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {P P₁ : Partition V}
      {Q : Partition P₁.parts} (h : MoveNodes G γ P P₁) (hdone : #P₁.parts ≠ Fintype.card V)
      (hQ : LouvainIteration γ (G.aggregate P₁) ⊥ Q) : LouvainIteration γ G P (flatten P₁ Q)

/-- `Leiden(G, P)`: one iteration of the Leiden algorithm from the partition `P`. The aggregate
graph is made of the refined partition `R`, and it starts from the partition that was refined. -/
inductive LeidenIteration (γ : ℝ) : ∀ {V : Type u} [Fintype V] [DecidableEq V],
    Graph V → Partition V → Partition V → Prop
  | done {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {P P' : Partition V}
      (h : MoveNodesFast G γ P P') (hdone : #P'.parts = Fintype.card V) : LeidenIteration γ G P P'
  | aggregate {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {P P₁ R : Partition V}
      {Q : Partition R.parts} (h : MoveNodesFast G γ P P₁) (hdone : #P₁.parts ≠ Fintype.card V)
      (hR : RefinePartition G γ P₁ R) (hQ : LeidenIteration γ (G.aggregate R) (maintain R P₁) Q) :
      LeidenIteration γ G P (flatten R Q)

/-! ### The probabilities of the Leiden algorithm

The same algorithm with probabilities: every order is uniformly random, so is the choice between
equally good communities, and a merger is drawn with the probabilities of the pseudo-code, with the
degree of randomness `θ`. A loop is the limit of its first `n` rounds. -/

/-- The mean of `f` over a finite set. -/
def mean {α : Type*} (S : Finset α) (f : α → ℝ≥0∞) : ℝ≥0∞ := (∑ a ∈ S, f a) / #S

/-- The probability that the steps of the list `l`, in order, lead from the state `s` to `t`. -/
def visitLaw {α σ : Type*} [Fintype σ] [DecidableEq σ] (step : α → σ → σ → ℝ≥0∞) :
    List α → σ → σ → ℝ≥0∞
  | [], s, t => if t = s then 1 else 0
  | a :: l, s, t => ∑ s', step a s s' * visitLaw step l s' t

section Laws

variable {V : Type u} [Fintype V] [DecidableEq V]

open Classical in
/-- The probability that `MoveNodesFast` empties the queue within `n` evaluations, and that the
partition is then `P'`. -/
def fastLaw (G : Graph V) (γ : ℝ) : ℕ → Partition V → List V → Partition V → ℝ≥0∞
  | _, P, [], P' => if P' = P then 1 else 0
  | 0, _, _ :: _, _ => 0
  | n + 1, P, v :: Q, P' => mean (bestCommunities G γ P v) fun C =>
      if 0 < G.delta γ P {v} C then
        mean (orders (toVisit G v C Q)) fun N => fastLaw G γ n (move P {v} C) (Q ++ N) P'
      else fastLaw G γ n P Q P'

/-- The probability that `MoveNodesFast(G, P)` returns `P'`. -/
def moveNodesFastLaw (G : Graph V) (γ : ℝ) (P P' : Partition V) : ℝ≥0∞ :=
  mean (orders univ) fun l => ⨆ n, fastLaw G γ n P l P'

open Classical in
/-- `exp(ΔH_P(v ↦ C) / θ)` if `ΔH_P(v ↦ C) ≥ 0`, and `0` otherwise: the probability that `v` merges
with `C` is proportional to it. -/
def mergeWeight (G : Graph V) (γ θ : ℝ) (P : Partition V) (v : V) (C : Finset V) : ℝ≥0∞ :=
  if 0 ≤ G.delta γ P {v} C then ENNReal.ofReal (Real.exp (G.delta γ P {v} C / θ)) else 0

/-- The probability that the visit of `v` by `MergeNodesSubset` leads from `P` to `P'`. -/
def mergeStepLaw (G : Graph V) (γ θ : ℝ) (S : Finset V) (v : V) (P P' : Partition V) : ℝ≥0∞ :=
  if {v} ∈ P.parts then
    (∑ C ∈ targets G γ S P with P' = move P {v} C, mergeWeight G γ θ P v C) /
      ∑ C ∈ targets G γ S P, mergeWeight G γ θ P v C
  else if P' = P then 1 else 0

/-- The probability that `MergeNodesSubset(G, P, S)` returns `P'`. -/
def mergeNodesSubsetLaw (G : Graph V) (γ θ : ℝ) (S : Finset V) (P P' : Partition V) : ℝ≥0∞ :=
  mean (orders (candidates G γ S)) fun l => visitLaw (mergeStepLaw G γ θ S) l P P'

/-- The probability that `RefinePartition(G, P)` returns `P'`. -/
def refinePartitionLaw (G : Graph V) (γ θ : ℝ) (P P' : Partition V) : ℝ≥0∞ :=
  mean (orders P.parts) fun l => visitLaw (mergeNodesSubsetLaw G γ θ) l ⊥ P'

end Laws

/-- The probability that `Leiden(G, P)` stops within `n` levels of aggregation and returns `P'`. -/
def leidenLawWithin (γ θ : ℝ) : ℕ → ∀ {V : Type u} [Fintype V] [DecidableEq V],
    Graph V → Partition V → Partition V → ℝ≥0∞
  | 0, _, _, _, _, _, _ => 0
  | n + 1, V, _, _, G, P, P' => ∑ P₁, moveNodesFastLaw G γ P P₁ *
      if #P₁.parts = Fintype.card V then (if P' = P₁ then 1 else 0)
      else ∑ R, refinePartitionLaw G γ θ P₁ R *
        ∑ Q with P' = flatten R Q, leidenLawWithin γ θ n (G.aggregate R) (maintain R P₁) Q

section Guarantees

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The probability that `Leiden(G, P)` returns `P'`. -/
def leidenLaw (G : Graph V) (γ θ : ℝ) (P P' : Partition V) : ℝ≥0∞ :=
  ⨆ n, leidenLawWithin γ θ n G P P'

/-! ### The guarantees -/

/-- `γ`-separation: no two communities can be merged with a gain. -/
def Separated (G : Graph V) (γ : ℝ) (P : Partition V) : Prop :=
  ∀ C ∈ P.parts, ∀ D ∈ P.parts, G.delta γ P C D ≤ 0

/-- A `γ`-connected set of nodes: a single node, or the union of two disjoint `γ`-connected sets `R`
and `T` with `E(R, T) ≥ γ ‖R‖ ‖T‖`. -/
inductive ConnectedSet (G : Graph V) (γ : ℝ) : Finset V → Prop
  | single (v : V) : ConnectedSet G γ {v}
  | union {R T : Finset V} (hR : ConnectedSet G γ R) (hT : ConnectedSet G γ T)
      (hRT : Disjoint R T) (h : γ * (G.setSize R * G.setSize T) ≤ G.edges R T) :
      ConnectedSet G γ (R ∪ T)

/-- A subpartition `γ`-dense set of nodes `S` of a community of `P`: `ΔH(S ↦ ∅) ≤ 0`, and `S` is a
single node or the union of two disjoint subpartition `γ`-dense sets `R` and `T` with
`E(R, T) ≥ γ ‖R‖ ‖T‖`. -/
inductive SubpartitionDenseSet (G : Graph V) (γ : ℝ) (P : Partition V) : Finset V → Prop
  | single (v : V) (h : G.delta γ P {v} ∅ ≤ 0) : SubpartitionDenseSet G γ P {v}
  | union {R T : Finset V} (hR : SubpartitionDenseSet G γ P R) (hT : SubpartitionDenseSet G γ P T)
      (hRT : Disjoint R T) (h : γ * (G.setSize R * G.setSize T) ≤ G.edges R T)
      (h' : G.delta γ P (R ∪ T) ∅ ≤ 0) : SubpartitionDenseSet G γ P (R ∪ T)

/-- Node optimality: no node can be moved to another or to an empty community with a gain. -/
def NodeOptimal (G : Graph V) (γ : ℝ) (P : Partition V) : Prop :=
  ∀ v, ∀ D ∈ insert ∅ P.parts, G.delta γ P {v} D ≤ 0

/-- Uniform `γ`-density: no subset can be separated from its community with a gain. -/
def UniformlyDense (G : Graph V) (γ : ℝ) (P : Partition V) : Prop :=
  ∀ C ∈ P.parts, ∀ S ⊆ C, G.delta γ P S ∅ ≤ 0

/-- Subset optimality: no subset of a community can be moved to another or to an empty community
with a gain. -/
def SubsetOptimal (G : Graph V) (γ : ℝ) (P : Partition V) : Prop :=
  ∀ C ∈ P.parts, ∀ S ⊆ C, ∀ D ∈ insert ∅ P.parts, G.delta γ P S D ≤ 0

/-- The graph of the pairs of distinct nodes joined by an edge. -/
def Graph.toSimpleGraph (G : Graph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ 0 < G.weight s(u, v)
  symm.symm _ _ h := ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩

/-- A community is connected when the subgraph that it induces is connected. -/
def IsConnected (G : Graph V) (C : Finset V) : Prop :=
  (G.toSimpleGraph.induce (C : Set V)).Connected

/-- Asymptotic stability: no iteration of the Leiden algorithm from `P` on, whatever its random
choices, changes the partition. -/
def AsymptoticallyStable (G : Graph V) (γ : ℝ) (P : Partition V) : Prop :=
  ∀ X : ℕ → Partition V, X 0 = P → (∀ t, LeidenIteration γ G (X t) (X (t + 1))) → ∀ t, X t = P

/-! ### Move sequences -/

/-- A move sequence of length `τ`: each partition is obtained from the one before by moving one node
`v` to a community or to the empty community. -/
def IsMoveSequence (P : ℕ → Partition V) (τ : ℕ) : Prop :=
  ∀ t < τ, ∃ v, ∃ C ∈ insert ∅ (P t).parts, P (t + 1) = move (P t) {v} C

/-- A greedy move sequence: each node moves to a best community. -/
def IsGreedySequence (G : Graph V) (γ : ℝ) (P : ℕ → Partition V) (τ : ℕ) : Prop :=
  ∀ t < τ, ∃ v, ∃ C ∈ bestCommunities G γ (P t) v, P (t + 1) = move (P t) {v} C

/-! ### The iterated algorithm -/

/-- The successive partitions of the iterated Leiden algorithm from `P₀`: the first is `P₀`, and
given the partitions so far, the next one is drawn with the probabilities `leidenLaw` of an
iteration from the last one. -/
structure IsLeidenProcess {Ω : Type*} [MeasurableSpace Ω] (G : Graph V) (γ θ : ℝ)
    (P₀ : Partition V) (μ : MeasureTheory.Measure Ω) (X : ℕ → Ω → Partition V) : Prop where
  measurable : ∀ t P, MeasurableSet {ω | X t ω = P}
  zero : ∀ ω, X 0 ω = P₀
  succ : ∀ (t : ℕ) (p : ℕ → Partition V), μ {ω | ∀ s ≤ t + 1, X s ω = p s} =
    μ {ω | ∀ s ≤ t, X s ω = p s} * leidenLaw G γ θ (p t) (p (t + 1))

end Guarantees

/-! ### The graphs of the examples -/

/-- The edge weights of the example of Appendix B: `2` between node 0 and nodes 1 and 4, `1` between
node 1 and nodes 2 and 3, between node 4 and nodes 5 and 6, and between any two of the nodes
0, 7, …, 11; and `δ` between nodes 2 and 5. -/
def exampleWeight (δ : ℝ) (e : Sym2 (Fin 12)) : ℝ :=
  if e ∈ ({s(0, 1), s(0, 4)} : Finset (Sym2 (Fin 12))) then 2
  else if e ∈ ({s(1, 2), s(1, 3), s(4, 5), s(4, 6)} : Finset (Sym2 (Fin 12))) then 1
  else if e = s(2, 5) then δ
  else if ¬ e.IsDiag ∧ ∀ v ∈ e, v = 0 ∨ 7 ≤ v then 1 else 0

theorem exampleWeight_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (e : Sym2 (Fin 12)) : 0 ≤ exampleWeight δ e := by
  unfold exampleWeight; split_ifs <;> positivity

/-- The graph of the example, for the Constant Potts Model. -/
def exampleGraph (δ : ℝ) (hδ : 0 ≤ δ) : Graph (Fin 12) :=
  cpm (exampleWeight δ) (exampleWeight_nonneg hδ)

/-- The partition into nodes 1 to 6 and nodes 0, 7, …, 11. -/
def examplePartition : Partition (Fin 12) := partitionBy fun v => decide (1 ≤ v ∧ v ≤ 6)

/-- The edge weights of Fig. C.1: `3` between nodes 0 and 1, in the triangle 2, 3, 4 and in the
triangle 5, 6, 7, and `3/2` between node 0 and the first triangle and between node 1 and the
second. -/
def greedyWeight (e : Sym2 (Fin 8)) : ℝ :=
  if e.IsDiag then 0
  else if e = s(0, 1) ∨ (∀ v ∈ e, 2 ≤ v ∧ v ≤ 4) ∨ ∀ v ∈ e, 5 ≤ v then 3
  else if (∀ v ∈ e, v = 0 ∨ 2 ≤ v ∧ v ≤ 4) ∨ ∀ v ∈ e, v = 1 ∨ 5 ≤ v then 3 / 2 else 0

theorem greedyWeight_nonneg (e : Sym2 (Fin 8)) : 0 ≤ greedyWeight e := by
  unfold greedyWeight; split_ifs <;> positivity

/-- The graph of Fig. C.1, for the Constant Potts Model. -/
def greedyGraph : Graph (Fin 8) := cpm greedyWeight greedyWeight_nonneg

/-- The partition of Fig. C.1(a): `{0, 1}`, `{2, 3, 4}`, `{5, 6, 7}`. -/
def greedyPartition : Partition (Fin 8) := partitionBy ![0, 0, 1, 1, 1, 2, 2, 2]

/-- The partition of Fig. C.1(b): `{0, 2, 3, 4}`, `{1, 5, 6, 7}`. -/
def greedyOptimum : Partition (Fin 8) := partitionBy ![0, 1, 0, 0, 0, 1, 1, 1]

end Leiden

end
-- END SHARED DEFINITIONS

namespace LeidenChallenge

open Finset Leiden
open scoped ENNReal

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ θ : ℝ}

/-! ### The quality functions -/

/-- **The Constant Potts Model** (`eq:CPM`): `H(G, P) = ∑_C [E(C, C) - γ (|C| choose 2)]`. -/
theorem quality_cpm (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (γ : ℝ) (P : Partition V) :
    (cpm w hw).quality γ P = ∑ C ∈ P.parts, ((cpm w hw).edges C C - γ * ((#C).choose 2 : ℕ)) := by
  sorry

/-- **Modularity** (`eq:modularity`): with degrees as sizes and the resolution `γ / 2m`, the quality
is `m` times the modularity plus the constant `γ / 2`. -/
theorem quality_modularity (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (hm : 0 < totalWeight w) (γ : ℝ)
    (P : Partition V) :
    (modularity w hw).quality (γ / (2 * totalWeight w)) P =
      totalWeight w * newmanModularity w hw γ P + γ / 2 := by
  sorry

/-- **Aggregation keeps the quality** (`quality-aggregate`): a partition of a graph and the
partition of its aggregate graph into single nodes have the same quality. -/
theorem quality_aggregate_bot (G : Graph V) (γ : ℝ) (P : Partition V) :
    (G.aggregate P).quality γ ⊥ = G.quality γ P := by
  sorry

/-! ### Reachability of optimal partitions -/

/-- **Theorem 1** (`thm:optimal_seq`): for an optimal partition `P*` there is a non-decreasing move
sequence of `n - |P*|` moves from the partition into single nodes to `P*`. -/
theorem theorem1 {Pstar : Partition V} (h : IsOptimal G γ Pstar) :
    ∃ X : ℕ → Partition V, X 0 = ⊥ ∧ X (Fintype.card V - #Pstar.parts) = Pstar ∧
      IsMoveSequence X (Fintype.card V - #Pstar.parts) ∧
      ∀ t < Fintype.card V - #Pstar.parts, G.quality γ (X t) ≤ G.quality γ (X (t + 1)) := by
  sorry

/-- **An optimal partition that no greedy move sequence reaches** (`greedy-unreachable`): from
single nodes, a greedy move sequence that cannot be continued with a gain ends in the partition of
Fig. C.1(a), and none reaches the optimal partition of Fig. C.1(b). -/
theorem greedy_example : IsOptimal greedyGraph 1 greedyOptimum ∧
    ∀ (X : ℕ → Partition (Fin 8)) (τ : ℕ), X 0 = ⊥ → IsGreedySequence greedyGraph 1 X τ →
      X τ ≠ greedyOptimum ∧ (NodeOptimal greedyGraph 1 (X τ) → X τ = greedyPartition) := by
  sorry

/-! ### The Louvain algorithm -/

/-- **Each iteration of the Louvain algorithm returns a `γ`-separated partition**
(`louvain-separated`). -/
theorem louvain_separated {P P' : Partition V} (h : LouvainIteration γ G P P') :
    Separated G γ P' := by
  sorry

/-- **A stable partition of the Louvain algorithm is node optimal** (`louvain-node-optimal`). -/
theorem louvain_nodeOptimal {P : Partition V} (h : LouvainIteration γ G P P) :
    NodeOptimal G γ P := by
  sorry

/-- **The Louvain algorithm may return disconnected communities** (`louvain-disconnected`). -/
theorem louvain_disconnected :
    LouvainIteration (1 / 7) (exampleGraph 0 le_rfl) ⊥ examplePartition ∧
      {1, 2, 3, 4, 5, 6} ∈ examplePartition.parts ∧
      ¬ IsConnected (exampleGraph 0 le_rfl) {1, 2, 3, 4, 5, 6} := by
  sorry

/-- **The Louvain algorithm may return arbitrarily badly connected communities**
(`louvain-badly-connected`): for every `ε > 0` there is a graph for which it returns, from single
nodes, a connected community `C` with a part `S` such that `E(S, C - S) ≤ ε γ ‖S‖ ‖C - S‖`. -/
theorem louvain_badlyConnected {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : Sym2 (Fin 12) → ℝ) (hw : ∀ e, 0 ≤ w e) (P : Partition (Fin 12)),
      LouvainIteration (1 / 7) (cpm w hw) ⊥ P ∧ ∃ C ∈ P.parts, IsConnected (cpm w hw) C ∧
        ∃ S ⊆ C, S.Nonempty ∧ (C \ S).Nonempty ∧ (cpm w hw).edges S (C \ S) ≤
          ε * (1 / 7 * ((cpm w hw).setSize S * (cpm w hw).setSize (C \ S))) := by
  sorry

/-! ### The guarantees of the Leiden algorithm -/

/-- From any partition, some choices let an iteration of the Leiden algorithm stop. -/
theorem exists_leidenIteration (G : Graph V) (γ : ℝ) (P : Partition V) :
    ∃ P', LeidenIteration γ G P P' := by
  sorry

/-- **Theorem 4** (`thm:gamma_separation`): each iteration of the Leiden algorithm returns a
`γ`-separated partition. -/
theorem theorem4 (hγ : 0 < γ) {P P' : Partition V} (h : LeidenIteration γ G P P') :
    Separated G γ P' := by
  sorry

/-- **Theorem 5** (`thm:gamma_connectedness`): each iteration of the Leiden algorithm returns a
`γ`-connected partition. -/
theorem theorem5 {P P' : Partition V} (h : LeidenIteration γ G P P') :
    ∀ C ∈ P'.parts, ConnectedSet G γ C := by
  sorry

/-- **The communities found by the Leiden algorithm are connected** (`leiden-connected`), whatever
the partition it starts from, when every node has a positive size: for modularity, when no node is
isolated. -/
theorem leiden_isConnected (hpos : ∀ v, 0 < G.size v) (hγ : 0 < γ) {P P' : Partition V}
    (h : LeidenIteration γ G P P') : ∀ C ∈ P'.parts, IsConnected G C := by
  sorry

/-- **Theorem 6** (`thm:subpartition_gamma_density`): a stable partition of the Leiden algorithm is
subpartition `γ`-dense. -/
theorem theorem6 {P : Partition V} (h : LeidenIteration γ G P P) :
    ∀ C ∈ P.parts, SubpartitionDenseSet G γ P C := by
  sorry

/-- **Theorem 7** (`thm:node_optimality`): a stable partition of the Leiden algorithm is node
optimal. -/
theorem theorem7 {P : Partition V} (h : LeidenIteration γ G P P) :
    NodeOptimal G γ P := by
  sorry

/-- **Lemma 8** (`lem:convergence`): the partitions of a sequence of iterations of the Leiden
algorithm are the same from some iteration on. -/
theorem lemma8 {X : ℕ → Partition V} (hX : ∀ t, LeidenIteration γ G (X t) (X (t + 1))) :
    ∃ τ, ∀ t ≥ τ, X t = X τ := by
  sorry

/-- **Theorem 11** (`thm:subset_optimality`): a partition is asymptotically stable if and only if it
is subset optimal. -/
theorem theorem11 {P : Partition V} :
    AsymptoticallyStable G γ P ↔ SubsetOptimal G γ P := by
  sorry

/-- **Corollary 12** (`cor:uniform`): an asymptotically stable partition is uniformly `γ`-dense. -/
theorem corollary12 {P : Partition V} (h : AsymptoticallyStable G γ P) :
    UniformlyDense G γ P := by
  sorry

/-! ### The probabilities -/

/-- **The possible outputs are those of positive probability** (`law-support`). -/
theorem leidenLaw_ne_zero_iff {P P' : Partition V} :
    leidenLaw G γ θ P P' ≠ 0 ↔ LeidenIteration γ G P P' := by
  sorry

/-- **An iteration of the Leiden algorithm stops with probability one** (`leiden-stops`): the
probabilities of its outputs add up to `1`. -/
theorem sum_leidenLaw (G : Graph V) (γ θ : ℝ) (P : Partition V) :
    ∑ P', leidenLaw G γ θ P P' = 1 := by
  sorry

/-- The iterated Leiden algorithm exists as a process. -/
theorem exists_isLeidenProcess (G : Graph V) (γ θ : ℝ) (P₀ : Partition V) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure μ) (X : ℕ → Ω → Partition V),
      IsLeidenProcess G γ θ P₀ μ X := by
  sorry

/-- **The iterated Leiden algorithm converges to a subset optimal partition** (`leiden-converges`),
almost surely, from any partition. -/
theorem leiden_converges {Ω : Type*} [MeasurableSpace Ω] {P₀ : Partition V}
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {X : ℕ → Ω → Partition V}
    (h : IsLeidenProcess G γ θ P₀ μ X) :
    ∀ᵐ ω ∂μ, ∃ τ, (∀ t ≥ τ, X t ω = X τ ω) ∧ SubsetOptimal G γ (X τ ω) := by
  sorry

/-! ### The bound on optimality -/

/-- **Theorem 14** (`thm:bound_external_edges`): in an unweighted graph, for `0 < γ ≤ 1`, the
quality of an optimal partition exceeds that of a uniformly `γ`-dense partition by at most `1 - γ`
times the number of edges between its communities. The paper does not state the hypothesis `γ ≤ 1`,
without which the bound fails. -/
theorem theorem14 (H : SimpleGraph V) [DecidableRel H.Adj] (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {P Pstar : Partition V} (hP : UniformlyDense (unweighted H) γ P)
    (hopt : IsOptimal (unweighted H) γ Pstar) :
    (unweighted H).quality γ Pstar - (unweighted H).quality γ P ≤
      (1 - γ) * (1 / 2 * ∑ x ∈ P.parts.offDiag, (unweighted H).edges x.1 x.2) := by
  sorry

end LeidenChallenge
