# Audit of the paper and the formalization

Paper: V. A. Traag, L. Waltman and N. J. van Eck, *From Louvain to Leiden: guaranteeing
well-connected communities*, Scientific Reports 9, 5233 (2019),
<https://doi.org/10.1038/s41598-019-41695-z>, arXiv:1810.08473v3. The audit was made against the
arXiv LaTeX source of version 3, which contains the appendices with the pseudo-code and the proofs.
Section, result and equation numbers are the paper's, and line numbers (l.) are those of that
source. Theorems, lemmas and corollaries share one counter: Theorem 1, Lemmas 2 and 3,
Theorems 4 to 7, Lemmas 8 to 10, Theorem 11, Corollary 12, Lemma 13 and Theorem 14.

Status of the formalization:

- Every mathematical claim of the paper is stated and proved: the numbered results, the examples
  of Appendices B and C, Table 1 with its empty cells, and the claims made in running text. The
  experiments (Section IV) are not formalized (Section 9).
- Some statements are proved with a hypothesis that the paper does not state: `γ ≤ 1` in Theorem 14,
  with its analogues in the other bounds of Appendix E (E14), and nodes of positive size in Lemma 2,
  in the connectivity of the communities and in the property of splitting of Appendix A (E4).
  Some claims of the running text are corrected in other ways (E1 to E3, E5, E6).
  Theorem 11 holds with asymptotic stability read as a property of all possible runs (E12).
- The paper's proofs use no result of another work, and nothing is assumed.
- Every proof follows the paper's argument, except one step of Lemma 3, where the paper's step fails
  for nodes of size `0` (Section 7).
- `lake build` succeeds, and the only `sorry`s are the Challenge's, by design. [`scripts/Audit.lean`](../../scripts/Audit.lean)
  checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
  [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). Comparator accepts the Solution against the Challenge, with Lean's kernel and
  NanoDa.

## 1. Summary

| Kind | Findings |
| --- | --- |
| False as stated | the bound of Theorem 14 for `γ > 1` (E14); Lemma 2 and the connectivity of the communities with nodes of size `0`, which are the isolated nodes for modularity (E4); Theorem 11, if asymptotic stability is read on a single run (E12); "higher resolutions lead to more communities" (E2) |
| Errors that leave the results intact | the number of edges in Eq. (1) must count each edge twice (E1); the density between communities may equal `γ` (E3); splitting a community need not increase the quality (E5); the factor between the two forms of modularity is `m`, not `2m` (E6) |
| Gaps in proofs, repaired along the paper's lines | a level of the algorithm may repeat itself (E7); the unweighted base graph of the example of Appendix B (E8); the example of Appendix C (E9); the proofs of Lemmas 2, 3 and 9 (E10, E11, E13); a step of the proof of Theorem 11 (Section 7) |
| Misprints | E15 |
| Claims about earlier work | the problem of disconnected communities "has never been studied for the Louvain algorithm" (l. 269): a thesis that the paper cites had observed and explained them (Section 10) |
| Missing hypotheses | Section 4 |
| Redundant hypotheses | Section 5: the optimality of `P*` in Theorem 14, `γ > 0` in most results |
| Use of cited results | none in the proofs (Section 2) |

None of the findings changes what the paper concludes about the Leiden algorithm on networks
without isolated nodes: its guarantees hold in each iteration, in stable iterations and
asymptotically, as Table 1 states them.

## 2. Results from prior work and how the paper uses them

The paper's proofs are self-contained: no proof cites a result of another work, and
[`Leiden/External/`](../../Leiden/External) holds none.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| A Markov chain with given transition probabilities exists | Sec. III.A, App. D.3: "when we keep iterating the Leiden algorithm, it will converge" | [`ProbabilityTheory.exists_markovChain`](../../Leiden/Basic/Probability/MarkovChain.lean#L55), from Mathlib's product measures |
| A Markov chain does not stay forever in a state that it leaves with a positive probability | the same claim | [`ProbabilityTheory.ae_not_eventually_eq`](../../Leiden/Basic/Probability/MarkovChain.lean#L118) |
| The number of partitions of a finite set is finite | the proof of Lemma 8 | Mathlib's `Finpartition` is a finite type |

### Citations that only give context

- the definition of modularity and its resolution parameter (Newman and Girvan 2004, Reichardt and
  Bornholdt 2006), restated here as [`newmanModularity`](../../Leiden/Defs.lean#L96);
- the Constant Potts Model (Traag, Van Dooren and Nesterov 2011), restated in Eq. (2);
- the NP-hardness of modularity optimization (Brandes et al. 2008);
- the resolution limit of modularity, and its absence for the Constant Potts Model (Fortunato and
  Barthélemy 2007, Traag, Van Dooren and Nesterov 2011);
- the approximation bounds for modularity (Dinh et al. 2015);
- the algorithms that the paper builds on or compares with, and the data of the experiments.

## 3. Errors and gaps in the paper

### E1. Eq. (1): the number of edges in a community

Lines 125-130. The paper denotes by `e_c` "the actual number of edges in community `c`", by `K_c`
the sum of the degrees of its nodes and by `m` the number of edges, and defines modularity as
`1/2m ∑_c (e_c - γ K_c²/2m)`. With `e_c` the number of edges, this is not modularity: a graph with
one edge and one community would have the value `1/2 (1 - 2) = -1/2` for `γ = 1`, where the
modularity of a single community is `0`. For the formula to be modularity, `e_c` must count each
edge inside the community twice, as [`newmanModularity`](../../Leiden/Defs.lean#L96) does. Nothing else in the paper depends on
Eq. (1).

### E2. Section I: higher resolutions and the number of communities

Line 133, and line 149 in nearly the same words: "Higher resolutions lead to more communities, while
lower resolutions lead to fewer communities." As a statement about optimal partitions this is false:
[`resolution_card`](../../Leiden/Bounds/Resolution.lean#L72) gives a weighted graph on seven nodes whose only optimal partition has four
communities at `γ = 19/20` and three at `γ = 21/20`. What does not decrease with the resolution is
the number of pairs of nodes that are separated: [`resolution_antitone`](../../Leiden/Bounds/Resolution.lean#L27) proves that
`∑_C ‖C‖(‖C‖ - 1)/2` does not increase from an optimal partition for `γ₁` to one for `γ₂ > γ₁`.

### E3. Section I: the density between communities

Line 148: "communities should have a density of at least `γ`, while the density between communities
should be lower than `γ`". The second density may equal `γ`: two nodes joined by an edge, with
`γ = 1`, are as well placed apart as together ([`split_tie`](../../Leiden/Guarantees/Subnetwork.lean#L132)). [`density_threshold`](../../Leiden/Guarantees/Properties.lean#L154) proves that in a
subset optimal partition the first density is at least `γ` and the second at most `γ`.

### E4. Nodes of size 0: connectivity and Lemma 2 for modularity

Section III.A says that `γ`-connectivity "is a slightly stronger variant of ordinary connectivity",
Appendix D that "ordinary connectivity is implied by `γ`-connectivity" (l. 1145), and Fig. 4 that
"communities found by the Leiden algorithm are guaranteed to be connected"; Appendix A asks of a
quality function that separating two disconnected parts of a community increases the quality
(l. 764), and Lemma 2 (l. 1171) says that a node outside the queue is alone or has an edge to its
community. For `γ > 0` all of these hold when every node has a positive size. For modularity the
size of a node is its degree, so an isolated node has size `0`: it has the same gain, `0`, in every
community, and all of these claims fail for it.

[`leiden_disconnected_isolated`](../../Leiden/Guarantees/Examples.lean#L423) proves it on the smallest case: for one edge and an isolated node,
with modularity and `γ = 1`, the Leiden algorithm may keep the three nodes in one community, in a
stable iteration. On larger graphs it also happens from the partition into single nodes. Two runs
were computed with exact arithmetic, outside Lean:

- seven nodes, edges 02, 03, 04, 05, 14, 15 and 34, node 6 isolated, `γ = 3/2`: an iteration may
  return `{0, 2, 6}`, `{1, 4}`, `{3}`, `{5}`;
- nine nodes, edges 04, 05, 06, 07, 14, 27, 36, 37, 47, 57 and 67, node 8 isolated, `γ = 1`: an
  iteration may return `{0, 5}`, `{1, 4}`, `{2, 3, 6, 7, 8}`, which is subset optimal.

From single nodes, the isolated node gets company in the local moving phase: for a node that gains
by leaving its community, joining the isolated node is as good as the empty community. The
refinement phase, which accepts gains of `0`, may then merge the two. The formalization states the
hypothesis that all sizes are positive in [`lemma2`](../../Leiden/Guarantees/MoveNodesFast.lean#L356), [`leiden_isConnected`](../../Leiden/Guarantees/EachIteration.lean#L131),
[`ConnectedSet.isConnected`](../../Leiden/Guarantees/Properties.lean#L133), [`Graph.delta_pos_of_disconnected`](../../Leiden/Notation/Quality.lean#L217) and
[`Graph.quality_lt_splitComponents`](../../Leiden/Notation/Quality.lean#L362). For the Constant Potts Model it always holds, and for modularity
it says that there is no isolated node. Brandes et al. (2008) make the same exception for partitions
of maximum modularity (Section 10). The other guarantees need no such hypothesis: Theorems 4 to 7
and 11 are proved for nodes of any size.

### E5. Section IV.A: splitting a community

Line 479: "Note that if Leiden finds subcommunities, splitting up the community is guaranteed to
increase modularity." It is guaranteed not to decrease it. [`split_community`](../../Leiden/Guarantees/Subnetwork.lean#L112) proves this for the
output of an iteration on the subnetwork of a community, with the sizes of the whole network; and
[`split_tie`](../../Leiden/Guarantees/Subnetwork.lean#L132) shows that the quality may stay the same: for two nodes joined by an edge and `γ = 1`,
the algorithm returns two communities, as good as one. That example is for the Constant Potts Model.
For modularity with `γ = 1`, the same tie occurs between two adjacent nodes whose degrees have the
product `2m`, such as the two centres, of degrees `3` and `4`, of a tree with `6` edges. The refined
partitions, and hence the communities returned, may be tied with the community that they split. The
next sentence of the paper, that finding no subcommunities does not exclude a better split, is
[`split_missed`](../../Leiden/Guarantees/Examples.lean#L374).

### E6. Appendix A: the two forms of modularity

Line 838: "in addition to the overall multiplicative factor of `1/2m`, this adds a constant
`γ/2m ∑_C ‖C‖/2 = γ/2` to the ordinary definition of modularity". With
`H = ∑_C [E(C, C) - (γ/2m) (‖C‖ choose 2)]`, where `E(C, C)` counts each edge once, the relation is
`H = m Q + γ/2`, where `Q` is the ordinary modularity ([`quality_modularity`](../../Leiden/Notation/Quality.lean#L127)). The factor is `1/m`,
not `1/2m`. As the paper says, constants and factors do not matter for optimization.

### E7. Algorithm A.2: a level may repeat itself

The loop of the function Leiden ends when the local moving phase puts every node of the current
graph in a community of its own. Nothing excludes that the refinement leaves every node alone: a
node may always stay in its own community (the paper says so in the proof of Lemma 10). The
aggregate graph is then a copy of the graph, with the same partition, and the level repeats itself.
So some sequence of random choices never stops, and "each iteration" of the algorithm has an output
only with probability one, which the paper does not discuss. [`sum_leidenLaw`](../../Leiden/Probability/Termination.lean#L183) proves that the
probabilities of the outputs add up to `1`, and [`exists_leidenIteration`](../../Leiden/Guarantees/Asymptotic.lean#L343) that an iteration always
has an output. The paper's results are about the outputs, and are not affected.

### E8. Appendix B: the example in unweighted graphs

Line 986: "this graph can be assumed to be an aggregate graph of an unweighted base graph, thus
extending the example also to unweighted graphs". The paper gives no such base graph, and does not
say that the resolution changes with it. An edge of weight `2` cannot join two nodes of size `1` of
an unweighted graph, so the nodes of the aggregate graph must be larger, and `γ` smaller than the
`1/7` of the example. With this change the claim is true. [`louvain_unweighted`](../../Leiden/Louvain/Examples.lean#L446) replaces each node by
two adjacent nodes, joins two pairs by one edge for a weight `1` and by two disjoint edges for a
weight `2`, and takes `γ = 1/28`: the local moving phase can first form the pairs, their aggregate
graph has the weights of the example, up to the self-loops, and every gain on it is that of the
example, so the algorithm goes on in the same way and returns a disconnected community.
[`louvain_unweighted_direct`](../../Leiden/Louvain/Examples.lean#L533) is a smaller graph, on 14 nodes with `γ = 1/8`, without an aggregate
graph. The claim that "similar examples can be given for modularity" is [`louvain_modularity`](../../Leiden/Louvain/Examples.lean#L607).

### E9. Appendix C: the example of an unreachable optimal partition

Lines 1070-1084 argue that greedy moves always put nodes 0 and 1 together, and conclude that "the
partition reached by a greedy move sequence always consists of three communities" and that the one
with two communities is optimal. The argument considers only nodes 0 and 1, when their triangles are
complete. It does not say what the nodes of the triangles do, nor why a greedy sequence ends only at
the partition of Fig. C.1(a), nor why no partition has a quality above 15. All of it holds:
[`greedy_example`](../../Leiden/Reachability/Greedy.lean#L219) proves, by a search through all partitions, that the partition of Fig. C.1(b) is
optimal, that no greedy sequence from single nodes reaches it, and that one which cannot be
continued with a gain ends at the partition of Fig. C.1(a). "Always reaches" is read in this last
sense: a shorter greedy sequence has not reached any of the two.

### E10. Proof of Lemma 2: a node that joins an isolated community

Line 1201: when a node `u` with no edge to `v` moves, "it is not possible that the movement of node
`u` causes node `v` to become disconnected from the rest of its community". It would be possible if
`v` were alone and `u` joined it. This does not happen because `u` moves to a best community: the
gain of joining `v` is `-γ ‖u‖ ‖v‖ < 0`, less than that of the empty community. The proof needs this
sentence, and with it `γ > 0` and positive sizes (E4).

### E11. Proof of Lemma 3: two communities that appear at once

Line 1216: "Without loss of generality, we assume that `C ∉ P_{t-1}` and `D ∈ P_{t-1}`." The two
communities `{v}` and `{w}` can also appear in the same evaluation, when `w` leaves the community
`{v, w}`. In that case `w` moved to the empty community, so staying with `v` was not better, which
is the claim ([`singleton_invariant`](../../Leiden/Guarantees/MoveNodesFast.lean#L377)).

### E12. The definition of asymptotic stability

Line 1390 calls `P_τ` asymptotically stable "if `P_t = P_τ` for all `t ≥ τ`", for a given sequence
of iterations. By Lemma 8 every sequence contains such a partition. But with this reading Theorem 11
is false: a sequence may stay forever at a partition that is not subset optimal, although this has
probability zero. On the path 3, 0, 2, 1 with `γ = 3/10`, an iteration may keep the partition into
one community, and may also leave it ([`stable_improvable`](../../Leiden/Guarantees/Examples.lean#L362)), so the constant sequence is a possible
run, and the partition is not subset optimal. The text before the definition has the intended
meaning: "a partition will be obtained for which the Leiden algorithm is unable to make any further
improvements". The formalization reads the definition so: `P` is asymptotically stable when no
sequence of iterations from `P`, whatever its random choices, ever leaves `P`
([`AsymptoticallyStable`](../../Leiden/Defs.lean#L392)). With it, Theorem 11 holds as printed. The claim of Section III.A, that the
iterated algorithm "will converge" to a subset optimal partition, does not follow from Lemma 8 and
Theorem 11 alone, since Lemma 8 gives only a sequence that is constant from some iteration on. It is
proved in the form that the randomness gives it: almost surely ([`leiden_converges`](../../Leiden/Probability/Convergence.lean#L50)).

### E13. Proof of Lemma 9: the set to split off

Line 1409: if `{S}` is not an optimal partition of the subgraph induced by `S`, "there then exists a
set `S₁`" with `E(S₁, S₂) - γ ‖S₁‖ ‖S₂‖ < 0`, where `S₂ = S - S₁`. This is not argued. It holds: for
a better partition `Q` of `S`, the sum of `E(A, S - A) - γ ‖A‖ ‖S - A‖` over the communities `A` of
`Q` is twice the difference of the qualities of `{S}` and `Q`, hence negative, and so is one of its
terms ([`isOptimal_of_excess_nonneg`](../../Leiden/Guarantees/Asymptotic.lean#L114)).

### E14. Theorem 14 needs `γ ≤ 1`

Line 1559 states, for every unweighted graph and every resolution, that

`H(P*) - H(P) ≤ (1 - γ) 1/2 ∑_{C ≠ D} E(C, D)`

when `P` is uniformly `γ`-dense and `P*` optimal. For `γ > 1` the right-hand side is negative as
soon as an edge joins two communities, and the left-hand side is not. For one edge and `γ = 2`, the
partition into single nodes is optimal and uniformly `γ`-dense, and the bound would say `0 ≤ -1`
([`bound_fails`](../../Leiden/Bounds/Optimality.lean#L321)). The proof uses `1 - γ ≥ 0` without saying so at l. 1588, where it bounds a part of
the edges that leave a community by all of them. [`theorem14`](../../Leiden/Bounds/Optimality.lean#L310) has the hypothesis `γ ≤ 1`. In the same
way the bound for weighted graphs needs `γ ≤ w̄` (l. 1605, [`bound_weighted`](../../Leiden/Bounds/Optimality.lean#L360)), and that for
modularity `γ ≤ 2m` (l. 1612, [`bound_modularity`](../../Leiden/Bounds/Optimality.lean#L384)), which covers the usual `γ = 1`.

The paper's argument also gives a bound without any condition on `γ`, for every graph
([`bound_gains`](../../Leiden/Bounds/Optimality.lean#L288)):

`H(P*) - H(P) ≤ ∑ max(0, w_{uv} - γ ‖u‖ ‖v‖)`,

where the sum is over the pairs of nodes in different communities of `P`. For an unweighted graph
and `γ ≤ 1` it is the bound of Theorem 14. For `γ ≥ 1` its right-hand side is `0`: a uniformly
`γ`-dense partition of an unweighted graph is then optimal.

The main text (l. 415) concludes that the quality of a uniformly `γ`-dense partition "is not too far
from optimal". The bound is additive, in terms of the edges between the communities, which may be
all the edges: in a complete graph with `γ < 1`, the partition into single nodes is uniformly
`γ`-dense and has quality `0`, and the bound is the quality `(1 - γ) m` of the optimal partition.

### E15. Misprints

- Line 318: in the refinement phase "a node may be merged with any community for which the quality
  function increases"; the pseudo-code also accepts gains of `0`, on which the
  paper's proof of Lemma 10 relies.
- Line 780: "`flat(s) = s` if `s` is not a set itself" should be `flat(s) = {s}`, for
  `flat(S) = ⋃ flat(s)` to be a set of nodes.
- Line 798: `‖S‖ = |flat(S)|` holds when the elements of `S` flatten to disjoint sets, as the
  communities of a partition do, and not for `S = {{a}, {a, b}}`.
- Lines 996-998 announce the result on greedy sequences first and the one on non-decreasing
  sequences second; the appendix proves them in the other order.
- Line 1409: `S₁ ∈ S` should be `S₁ ⊂ S`.
- Line 1451: MergeNodeSubset should be MergeNodesSubset.
- The proof of Lemma 10 numbers the partitions up to `|C|`; the function visits only the
  well-connected nodes `R` of `C`.
- Line 1491: `S ⊂ C` should be `S ⊆ C`: a whole community can be a minimal non-optimal subset, when
  it should merge with another one.
- Line 1605: the sum should be over `C ≠ D`, as in Theorem 14. The printed
  inequality is weaker, and also holds ([`bound_weighted_printed`](../../Leiden/Bounds/Optimality.lean#L370)).

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Theorem 14 (l. 1559) | `γ ≤ 1` | one edge, `γ = 2` ([`bound_fails`](../../Leiden/Bounds/Optimality.lean#L321)) | [`theorem14`](../../Leiden/Bounds/Optimality.lean#L310) (E14) |
| Bound for weighted graphs (l. 1605) | `γ ≤ w̄` | the same | [`bound_weighted`](../../Leiden/Bounds/Optimality.lean#L360), [`bound_weighted_printed`](../../Leiden/Bounds/Optimality.lean#L370) |
| Trivial bound, and the bound with missing links (l. 1618) | `γ ≤ 1` | one edge, `γ = 2`: `H(P*) = 0` and `(1 - γ) m = -1` | [`trivial_bound`](../../Leiden/Bounds/Optimality.lean#L463), [`bound_missing_links`](../../Leiden/Bounds/Optimality.lean#L491) (E14) |
| Bound for modularity (l. 1612) | `γ ≤ 2m` | the same graph, where `m = 1` and the degrees are `1`, with `γ = 4` | [`bound_modularity`](../../Leiden/Bounds/Optimality.lean#L384) |
| Connectivity of the communities (Sec. III.A, l. 1145) | every node has a positive size (for modularity, no isolated node) | one edge and an isolated node ([`leiden_disconnected_isolated`](../../Leiden/Guarantees/Examples.lean#L423)) | [`leiden_isConnected`](../../Leiden/Guarantees/EachIteration.lean#L131), [`ConnectedSet.isConnected`](../../Leiden/Guarantees/Properties.lean#L133) (E4) |
| Lemma 2 (l. 1171) | the same | the same graph, where the isolated node is evaluated in the community of the three nodes and stays | [`lemma2`](../../Leiden/Guarantees/MoveNodesFast.lean#L356) (E4) |
| Property of splitting (l. 764) | the same | the same: separating the isolated node changes nothing | [`Graph.delta_pos_of_disconnected`](../../Leiden/Notation/Quality.lean#L217), [`Graph.quality_lt_splitComponents`](../../Leiden/Notation/Quality.lean#L362) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Theorem 14 and its variants | that `P*` is optimal: the bound holds for every partition | [`bound_general`](../../Leiden/Bounds/Optimality.lean#L264), [`bound_gains`](../../Leiden/Bounds/Optimality.lean#L288) leave it out; [`theorem14`](../../Leiden/Bounds/Optimality.lean#L310) keeps it, as the paper states it |
| Theorems 1, 5, 6, 7, 11, Lemmas 8, 9, 10, 13, Corollary 12 | `γ > 0` | left out. It is used in Lemmas 2 and 3, Theorem 4, the connectivity of the communities and the splitting of a community, and it is a hypothesis of Theorem 14 and its variants, but not of [`bound_gains`](../../Leiden/Bounds/Optimality.lean#L288) |
| The guarantees of the possible outputs (Appendix D) | `θ > 0`, "we therefore require that `θ > 0`" | left out: the laws are defined for every real `θ` (division by `0` gives `0` in Lean), and every merger that the pseudo-code allows has a positive probability. `θ > 0` is used only for the claim that a larger gain is more likely ([`mergeWeight_lt`](../../Leiden/Probability/Laws.lean#L220)) |
| Theorem 11 | that the partition is flat | every partition of the nodes of a graph, aggregate or not |

## 6. How the formalization reads the paper

Objects:

- **Graphs.** A graph ([`Graph`](../../Leiden/Defs.lean#L43)) has nonnegative real weights on the unordered pairs of nodes, the
  self-loops included, and a nonnegative size for each node. A node with an edge to another one has
  a positive size. One type serves the graphs of the paper: `cpm` (every size is `1`), [`unweighted`](../../Leiden/Defs.lean#L77)
  (a simple graph, with weight `1` on its edges), [`modularity`](../../Leiden/Defs.lean#L82) (the size is the degree, a self-loop
  counting twice) and the aggregate graphs. The paper's multisets of edges are weights: for the
  multigraphs of the collection's root library, the aggregate graph is the quotient by the
  partition ([`aggregate_multigraph`](../../Leiden/Notation/Multigraph.lean#L62)).
- **Partitions.** A partition is a `Finpartition` of the set of all nodes. The communities of a
  partition are the nodes of the aggregate graph, as in the paper; [`flatten`](../../Leiden/Defs.lean#L146) is `flat*`, and the
  sizes in the aggregate graph are the recursive sizes ([`setSize_aggregate_cpm`](../../Leiden/Notation/Quality.lean#L41)).
- **`E(C, D)`** counts an edge inside `C ∩ D` once. The paper uses it for disjoint sets and for
  `C = D`, where its Eq. (2) counts each edge once.
- **Moves.** `S ↦ D` takes the nodes of `S` out of their communities and adds them to `D`, a
  community or the empty set ([`move`](../../Leiden/Defs.lean#L103)), and `ΔH` is the difference of the qualities ([`Graph.delta`](../../Leiden/Defs.lean#L107)).

Algorithms:

- The pseudo-code leaves choices open: the order of the visits, the community among equally good
  ones, the random mergers. The functions are formalized as relations between an input and each
  output that some choices give ([`MoveNodes`](../../Leiden/Defs.lean#L189), [`MoveNodesFast`](../../Leiden/Defs.lean#L217), [`RefinePartition`](../../Leiden/Defs.lean#L246),
  [`LouvainIteration`](../../Leiden/Defs.lean#L252), [`LeidenIteration`](../../Leiden/Defs.lean#L262)). A guarantee holds for every output, and a claim that
  something "may" happen gives one run.
- The claims about probabilities use the same algorithms with laws ([`leidenLaw`](../../Leiden/Defs.lean#L342)): the orders are
  uniformly random, and so is the choice among equally good communities, which the paper leaves
  open; the mergers have the probabilities of the pseudo-code. An output is possible if and only if
  its probability is positive ([`leidenLaw_ne_zero_iff`](../../Leiden/Probability/Laws.lean#L338)). The iterated algorithm is a process whose
  next partition is drawn with this law from the last one ([`IsLeidenProcess`](../../Leiden/Defs.lean#L411)), and such a process
  exists ([`exists_isLeidenProcess`](../../Leiden/Probability/Convergence.lean#L27)).
- The order in which new nodes join the queue is arbitrary too.

Statements:

- **"Arbitrarily badly connected"** (Section II.A): for every `ε > 0` there is a graph for which the
  Louvain algorithm returns a connected community `C` with a part `S` such that
  `E(S, C - S) ≤ ε γ ‖S‖ ‖C - S‖` ([`louvain_badlyConnected`](../../Leiden/Louvain/Examples.lean#L217)).
- **The example of Appendix B** leaves the rest of the network open ("suppose there are 5 nodes in
  the new community, all of which are connected to node 0"). The formalization takes the smallest
  one: these five nodes, joined to node 0 and to one another with weight `1` ([`exampleGraph`](../../Leiden/Defs.lean#L435)).
- **"Always reaches"** (Appendix C) and **"asymptotically stable"** (Appendix D): E9 and E12.
- **"Converges"** (Section III.A): almost surely (E12).
- **"Fully consistent" optimization on a subnetwork** (Section IV.A, footnote): the subgraph induced
  by the community, with the sizes and the resolution of the whole network ([`Graph.induce`](../../Leiden/Notation/Induce.lean#L24)).
- **"Higher resolutions lead to more communities"**: E2.
- **The bound of the introduction**, that "the quality of such an asymptotically stable partition
  provides an upper bound on the quality of an optimal partition", is Theorem 14 through
  Corollary 12 ([`bound_asymptoticallyStable`](../../Leiden/Bounds/Optimality.lean#L500)).

The corrected statements are those of Section 4 and, for claims made in running text, E2 to E6 and
E12.

The guarantees, Theorem 1 and Lemma 13 are proved for graphs with sizes, which covers the Constant
Potts Model, modularity and aggregate graphs at once. This is the paper's own remark, that "results
for modularity are straightforward to prove by redefining the recursive size".

The Challenge states the main results, and has compared theorems for its definitions: [`quality_cpm`](../../Leiden/Notation/Quality.lean#L27)
and [`quality_modularity`](../../Leiden/Notation/Quality.lean#L127) tie the quality to the Constant Potts Model and to Newman and Girvan's
modularity, [`quality_aggregate_bot`](../../palomar/Leiden/Challenge.lean#L549) ties the aggregate graph to the base graph, and
[`exists_leidenIteration`](../../Leiden/Guarantees/Asymptotic.lean#L343), [`sum_leidenLaw`](../../Leiden/Probability/Termination.lean#L183) and [`exists_isLeidenProcess`](../../Leiden/Probability/Convergence.lean#L27) show that the relations, the
laws and the processes of the statements are not empty.

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Lemma 3 | when a node `u` without an edge to `v` leaves the community `{u, v}`, Lemma 2 says that `v` is in the queue | the same step uses the invariant that Lemma 2 is proved from ([`queue_invariant`](../../Leiden/Guarantees/MoveNodesFast.lean#L256)), for nodes of any size: `v` is in the queue, or the rest of its community has size `0`, or `v` has an edge to it, or `v` has size `0` | Lemma 2 fails for nodes of size `0`, and Lemma 3 and Theorem 4 hold for them | E4 |

In every other proof the argument is the paper's, with the gaps E7 to E11 and E13 filled at the step
where they occur. In Theorem 11 the paper says that the subset `S` "will be moved" (l. 1494);
another node may move first, and later levels move nodes too. The iteration still cannot return `P`,
since every change strictly increases the quality.

Some differences of form remain. In Lemma 3, "the last evaluation after which both nodes are alone"
is an induction over the evaluations, with the same cases. In Theorem 7, the proof by contradiction
is read forwards. In the examples, every gain of a run is recomputed by a checker in integer
arithmetic, not only the gains that the paper displays.

## 8. What each result depends on

No result uses a cited result, and every one depends only on the axioms [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
[`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). The table comes from the output of [`scripts/Audit.lean`](../../scripts/Audit.lean). The
labels are the paper's, or, for claims without one, those of [`docs/Leiden/paper_routes.tsv`](paper_routes.tsv), where
each row also gives the results that the paper's proof cites. The route check compares them with the
formal proofs: they use the same results, except for the differences recorded with their reasons in
[`docs/Leiden/route_differences.tsv`](route_differences.tsv).

| Paper | Label | Lean |
| --- | --- | --- |
| Eq. (2), App. A | `eq:CPM` | [`quality_cpm`](../../Leiden/Notation/Quality.lean#L27) |
| App. A | `aggregate-multigraph` | [`aggregate_multigraph`](../../Leiden/Notation/Multigraph.lean#L62) |
| App. A | `quality-aggregate` | [`Graph.quality_aggregate_bot`](../../Leiden/Notation/Aggregate.lean#L295) |
| App. A | `disconnected-gain` | [`Graph.delta_pos_of_disconnected`](../../Leiden/Notation/Quality.lean#L217) |
| App. A | `split-components` | [`Graph.quality_lt_splitComponents`](../../Leiden/Notation/Quality.lean#L362) |
| App. A | `recursive-size` | [`setSize_aggregate_cpm`](../../Leiden/Notation/Quality.lean#L41) |
| App. A, example | `recursive-size-example` | [`recursiveSize_example`](../../Leiden/Notation/Quality.lean#L53) |
| App. A | `eq:modularity` | [`quality_modularity`](../../Leiden/Notation/Quality.lean#L127) |
| App. A | `modularity-aggregate` | [`size_aggregate_modularity`](../../Leiden/Notation/Quality.lean#L148) |
| Introduction | `resolution-monotone` | [`resolution_antitone`](../../Leiden/Bounds/Resolution.lean#L27) |
| Introduction | `resolution-communities` | [`resolution_card`](../../Leiden/Bounds/Resolution.lean#L72) |
| Introduction | `resolution-threshold` | [`density_threshold`](../../Leiden/Guarantees/Properties.lean#L154) |
| Sec. III | `fast-first-visit` | [`visit_moveStep_iff`](../../Leiden/Guarantees/MoveNodesFast.lean#L225) |
| Sec. III | `merge-likely` | [`mergeWeight_lt`](../../Leiden/Probability/Laws.lean#L220) |
| Sec. IV.A | `split-gain` | [`split_community`](../../Leiden/Guarantees/Subnetwork.lean#L112) |
| Sec. IV.A, addition | `split-tie` | [`split_tie`](../../Leiden/Guarantees/Subnetwork.lean#L132) |
| Sec. IV.A | `split-missed` | [`split_missed`](../../Leiden/Guarantees/Examples.lean#L374) |
| App. B, example | `example-benefits` | [`example_benefits`](../../Leiden/Louvain/Examples.lean#L107) |
| App. B, example | `example-louvain` | [`example_louvain`](../../Leiden/Louvain/Examples.lean#L141) |
| Sec. II.A, App. B | `louvain-disconnected` | [`louvain_disconnected`](../../Leiden/Louvain/Examples.lean#L169) |
| Sec. II.A | `example-split` | [`example_split`](../../Leiden/Louvain/Examples.lean#L177) |
| Table 1 | `louvain-guarantees-fail` | [`louvain_guarantees_fail`](../../Leiden/Louvain/Examples.lean#L191) |
| Sec. II.A | `louvain-badly-connected` | [`louvain_badlyConnected`](../../Leiden/Louvain/Examples.lean#L217) |
| Sec. II.A | `louvain-iterated` | [`louvain_iterated`](../../Leiden/Louvain/Examples.lean#L330) |
| App. B | `louvain-unweighted` | [`louvain_unweighted`](../../Leiden/Louvain/Examples.lean#L446) |
| App. B | `louvain-modularity` | [`louvain_modularity`](../../Leiden/Louvain/Examples.lean#L607) |
| App. D.1 | `move-nodes-optimal` | [`MoveNodes.nodeOptimal`](../../Leiden/Louvain/Guarantees.lean#L68) |
| App. D.1 | `louvain-separated` | [`louvain_separated`](../../Leiden/Louvain/Guarantees.lean#L157) |
| App. D.2 | `louvain-strict` | [`LouvainIteration.eq_or_lt`](../../Leiden/Louvain/Guarantees.lean#L172) |
| App. D.2 | `louvain-node-optimal` | [`louvain_nodeOptimal`](../../Leiden/Louvain/Guarantees.lean#L202) |
| App. D.2 | `louvain-stable` | [`louvain_stable`](../../Leiden/Louvain/Guarantees.lean#L235) |
| Sec. II.A | `louvain-converges` | [`louvain_converges`](../../Leiden/Louvain/Guarantees.lean#L246) |
| Sec. II.A, App. B | `louvain-no-repair` | [`LouvainIteration.exists_le`](../../Leiden/Louvain/Guarantees.lean#L256) |
| App. C | `reach-any` | [`exists_moveSequence`](../../Leiden/Reachability/NonDecreasing.lean#L142) |
| Theorem 1 | `thm:optimal_seq` | [`theorem1`](../../Leiden/Reachability/NonDecreasing.lean#L154) |
| App. C | `greedy-non-decreasing` | [`IsGreedySequence.quality_le`](../../Leiden/Reachability/Greedy.lean#L26) |
| App. C, example | `greedy-unreachable` | [`greedy_example`](../../Leiden/Reachability/Greedy.lean#L219) |
| App. C | `non-decreasing-not-greedy` | [`exists_nonDecreasing_not_greedy`](../../Leiden/Reachability/Greedy.lean#L246) |
| App. D, example | `subset-optimal-not-optimal` | [`subsetOptimal_not_isOptimal`](../../Leiden/Reachability/Greedy.lean#L232) |
| App. C | `greedy-modularity` | [`greedy_modularity`](../../Leiden/Reachability/Greedy.lean#L266) |
| App. D | `uniform-density-edges` | [`uniformlyDense_iff`](../../Leiden/Guarantees/Properties.lean#L49) |
| App. D | `subset-optimal-uniform` | [`SubsetOptimal.uniformlyDense`](../../Leiden/Guarantees/Properties.lean#L55) |
| App. D | `subset-optimal-node` | [`SubsetOptimal.nodeOptimal`](../../Leiden/Guarantees/Properties.lean#L59) |
| App. D | `subset-optimal-separated` | [`SubsetOptimal.separated`](../../Leiden/Guarantees/Properties.lean#L63) |
| App. D | `uniform-subpartition` | [`UniformlyDense.subpartitionDense`](../../Leiden/Guarantees/Properties.lean#L83) |
| App. D | `subpartition-connected` | [`SubpartitionDenseSet.connectedSet`](../../Leiden/Guarantees/Properties.lean#L111) |
| App. D | `subpartition-node` | [`SubpartitionDenseSet.delta_singleton`](../../Leiden/Guarantees/Properties.lean#L119) |
| App. D | `subpartition-not-node` | [`subpartitionDense_not_nodeOptimal`](../../Leiden/Guarantees/Examples.lean#L205) |
| App. D | `connected-ordinary` | [`ConnectedSet.isConnected`](../../Leiden/Guarantees/Properties.lean#L133) |
| App. D | `connected-not-gamma` | [`connected_not_connectedSet`](../../Leiden/Guarantees/Examples.lean#L170) |
| App. D | `optimal-subset-optimal` | [`IsOptimal.subsetOptimal`](../../Leiden/Guarantees/Properties.lean#L148) |
| Lemma 2 | `lem:move_nodes_fast1` | [`lemma2`](../../Leiden/Guarantees/MoveNodesFast.lean#L356) |
| Lemma 3 | `lem:move_nodes_fast2` | [`lemma3`](../../Leiden/Guarantees/MoveNodesFast.lean#L490) |
| App. D.1 | `fast-not-optimal` | [`moveNodesFast_not_nodeOptimal`](../../Leiden/Guarantees/Examples.lean#L271) |
| Table 1 | `iteration-not-optimal` | [`leidenIteration_not_nodeOptimal`](../../Leiden/Guarantees/Examples.lean#L277) |
| Theorem 4 | `thm:gamma_separation` | [`theorem4`](../../Leiden/Guarantees/EachIteration.lean#L47) |
| Theorem 5 | `thm:gamma_connectedness` | [`theorem5`](../../Leiden/Guarantees/EachIteration.lean#L123) |
| Sec. III.A | `leiden-connected` | [`leiden_isConnected`](../../Leiden/Guarantees/EachIteration.lean#L131) |
| Sec. III.A, addition | `isolated-disconnected` | [`leiden_disconnected_isolated`](../../Leiden/Guarantees/Examples.lean#L423) |
| App. D.2 | `strict-improvement` | [`LeidenIteration.eq_or_lt`](../../Leiden/Guarantees/StableIteration.lean#L26) |
| Theorem 6 | `thm:subpartition_gamma_density` | [`theorem6`](../../Leiden/Guarantees/StableIteration.lean#L138) |
| Theorem 7 | `thm:node_optimality` | [`theorem7`](../../Leiden/Guarantees/StableIteration.lean#L145) |
| App. D.3 | `stable-improvable` | [`stable_improvable`](../../Leiden/Guarantees/Examples.lean#L362) |
| Lemma 8 | `lem:convergence` | [`lemma8`](../../Leiden/Guarantees/Asymptotic.lean#L32) |
| Lemma 9 | `lem:minimal_non_optimal_subset` | [`lemma9`](../../Leiden/Guarantees/Asymptotic.lean#L153) |
| Lemma 10 | `lem:find_optimal` | [`lemma10`](../../Leiden/Guarantees/Asymptotic.lean#L308) |
| Theorem 11 | `thm:subset_optimality` | [`theorem11`](../../Leiden/Guarantees/Asymptotic.lean#L458) |
| Corollary 12 | `cor:uniform` | [`corollary12`](../../Leiden/Guarantees/Asymptotic.lean#L478) |
| App. D, addition | `law-support` | [`leidenLaw_ne_zero_iff`](../../Leiden/Probability/Laws.lean#L338) |
| App. D.3, addition | `leiden-stops` | [`sum_leidenLaw`](../../Leiden/Probability/Termination.lean#L183) |
| Sec. III.A, App. D.3 | `leiden-converges` | [`leiden_converges`](../../Leiden/Probability/Convergence.lean#L50) |
| App. E, definition | `def:intersection` | [`mem_parts_inf_iff`](../../Leiden/Bounds/Optimality.lean#L30) |
| App. E | `not-together` | [`not_together_both`](../../Leiden/Bounds/Optimality.lean#L41) |
| Lemma 13 | `lem:diff_partition` | [`lemma13`](../../Leiden/Bounds/Optimality.lean#L80) |
| Theorem 14 | `thm:bound_external_edges` | [`theorem14`](../../Leiden/Bounds/Optimality.lean#L310) |
| App. E, addition | `bound-fails` | [`bound_fails`](../../Leiden/Bounds/Optimality.lean#L321) |
| App. E, weighted graphs | `eq:bound_weighted` | [`bound_weighted`](../../Leiden/Bounds/Optimality.lean#L360), [`bound_weighted_printed`](../../Leiden/Bounds/Optimality.lean#L370) |
| App. E | `bound-modularity` | [`bound_modularity`](../../Leiden/Bounds/Optimality.lean#L384) |
| App. E | `trivial-bound` | [`trivial_bound`](../../Leiden/Bounds/Optimality.lean#L463) |
| App. E | `bound-missing-links` | [`bound_eq_missing_links`](../../Leiden/Bounds/Optimality.lean#L479), [`bound_missing_links`](../../Leiden/Bounds/Optimality.lean#L491) |
| Introduction | `bound-stable` | [`bound_asymptoticallyStable`](../../Leiden/Bounds/Optimality.lean#L500) |

## 9. Not formalized

- The experiments (Section IV): the percentages of badly connected communities in the empirical
  networks, the running times and the qualities on benchmark and empirical networks, and the
  comparisons drawn from them, such as "iterating the Louvain algorithm aggravates the problem". The
  formalization proves that an iteration can disconnect a community ([`louvain_iterated`](../../Leiden/Louvain/Examples.lean#L330)).
- The claims on speed: that the fast local move procedure is more efficient. What it says about the
  algorithm, that the first visit to all nodes is that of the Louvain algorithm, is
  [`visit_moveStep_iff`](../../Leiden/Guarantees/MoveNodesFast.lean#L225).
- The claims on other works (Section 2): the NP-hardness of modularity optimization, the resolution
  limit and its absence for the Constant Potts Model, the approximation bounds for modularity, the
  comparison of Theorem 14 with the guarantee of a semidefinite program (l. 1616), and the remark on
  quality functions for negative links (l. 766). They give context and no proof uses them.

## 10. The paper in the literature

Searched on 21 December 2026: arXiv, Crossref, the web, GitHub (repositories, code and issues), the
publishers' pages, and the references of the works found. The lists of citing works in OpenAlex and
Semantic Scholar could not be read (both services refused the requests), so a work that cites the
paper under an unrelated title may be missing. The works below are those that prove or claim
something about the paper's guarantees, about the Louvain algorithm or about the two quality
functions, and every correction that was found; works that only apply the algorithm to data are left
out. Statements are taken from the works themselves. "Preprint" means that no published version was
found.

The paper has three versions on arXiv ([1810.08473](https://arxiv.org/abs/1810.08473), first posted
on 19 October 2018), whose appendices are the same, and the supplement of the
[published version](https://doi.org/10.1038/s41598-019-41695-z) has the same text up to the numbers
of the citations. No erratum was found.

### Before the paper

No proof in the paper uses a result of another work (Section 2). The works of this subsection are
its sources, and the earlier observations that bear on its claims.

**The quality functions.**

- M. E. J. Newman, M. Girvan, Phys. Rev. E 69, 026113 (2004),
  [arXiv:cond-mat/0308217](https://arxiv.org/abs/cond-mat/0308217), introduce modularity.
- J. Reichardt, S. Bornholdt, Phys. Rev. E 74, 016110 (2006),
  [arXiv:cond-mat/0603718](https://arxiv.org/abs/cond-mat/0603718), add the resolution parameter
  `γ`. They also describe the optimal partitions, and the partitions that no move of a set of nodes
  improves: a part of a community is tied to the rest of it at least as strongly as to any other
  community, relative to what the null model expects; the total tie of the two is not negative; and
  two communities are not tied more than the null model expects. These are, as properties of optimal
  partitions, the paper's subset optimality, uniform `γ`-density and `γ`-separation. The paper cites
  this work for the resolution parameter and for simulated annealing. What it adds is an algorithm,
  faster in its experiments than the Louvain algorithm, for which such properties are proved.
- S. Fortunato, M. Barthélemy, Proc. Natl. Acad. Sci. USA 104, 36 (2007),
  [arXiv:physics/0607100](https://arxiv.org/abs/physics/0607100), show that maximizing modularity
  can merge communities that are small compared with the whole network, the resolution limit.
- U. Brandes et al., IEEE Trans. Knowl. Data Eng. 20, 172 (2008),
  <https://doi.org/10.1109/TKDE.2007.190689>, prove that maximizing modularity is strongly NP-hard
  (Theorem 4.4). They also prove that no partition of maximum modularity has a disconnected
  community, when no node is isolated (Corollary 3.5), and that isolated nodes have no effect on
  modularity (Corollary 3.2). So a disconnected community is a defect of the algorithm and not of
  modularity, and the exception of isolated nodes is the one of Section 3, E4.
- V. A. Traag, P. Van Dooren, Y. Nesterov, Phys. Rev. E 84, 016114 (2011),
  [arXiv:1104.3083](https://arxiv.org/abs/1104.3083), introduce the Constant Potts Model, read `γ`
  as a threshold between the density inside communities and the density between them, and prove that
  this quality function has no resolution limit in the sense that they define.
- T. N. Dinh, X. Li, M. T. Thai, ICDM 2015, [arXiv:1602.01016](https://arxiv.org/abs/1602.01016),
  prove that no polynomial-time algorithm approximates modularity within any factor unless P = NP,
  and give an algorithm by semidefinite programming with an additive error. This is the bound that
  the paper compares with Theorem 14. Y. Kawase, T. Matsui, A. Miyauchi, J. Comput. Syst. Sci. 117,
  182 (2021), [arXiv:1601.03316](https://arxiv.org/abs/1601.03316), first posted in January 2016 and
  not cited by the paper, have the smaller additive error 0.42084.

**The algorithms.**

- V. D. Blondel, J.-L. Guillaume, R. Lambiotte, E. Lefebvre, J. Stat. Mech. P10008 (2008),
  [arXiv:0803.0476](https://arxiv.org/abs/0803.0476), introduce the Louvain algorithm.
- L. Waltman, N. J. van Eck, Eur. Phys. J. B 86, 471 (2013),
  [arXiv:1308.6604](https://arxiv.org/abs/1308.6604), introduce smart local moving, which looks for
  communities inside each community and aggregates by them. The refinement phase develops this idea,
  which M. Rosvall and C. T. Bergstrom, PLoS ONE 6, e18209 (2011),
  [arXiv:1010.0431](https://arxiv.org/abs/1010.0431), had used for the map equation. Waltman and van
  Eck also state that the Louvain algorithm, iterated until nothing changes, returns a partition
  that is improved neither by merging two communities nor by moving one node, and that a split or
  the move of a set of nodes may still improve it. The first part is the paper's claim that a stable
  iteration of the Louvain algorithm is `γ`-separated and node optimal.
- N. Ozaki, H. Tezuka, M. Inaba, Int. J. Comput. Electr. Eng. 8, 207 (2016),
  <https://doi.org/10.17706/IJCEE.2016.8.3.207-218>, and S.-H. Bae et al., ACM Trans. Knowl. Discov.
  Data 11(3) (2017), <https://doi.org/10.1145/2992785>, visit again only the nodes whose
  neighbourhood has changed, the idea of the fast local move procedure. V. A. Traag, Phys. Rev. E
  92, 032801 (2015), [arXiv:1503.01322](https://arxiv.org/abs/1503.01322), moves a node to the
  community of a random neighbour, the idea of the random choice in the refinement phase.
- A. Kappes, *Engineering Graph Clustering Algorithms*, dissertation, Karlsruhe Institute of
  Technology (2015), <https://doi.org/10.5445/IR/1000049269>, notes that on an unweighted graph the
  Louvain algorithm for modularity makes `O(m²)` moves, and gives graphs and orders of the nodes for
  which the first level needs `Ω(n)` rounds (Proposition 3.1). The paper does not cite it.

**Disconnected communities.** The paper says that the problem "has never been studied for the
Louvain algorithm". It had been observed and explained.

- M. D. Luecken,
  [doctoral thesis, Oxford (2016)](https://ora.ox.ac.uk/objects/uuid:b49187be-8203-4aa0-abbd-bff1a507ff6f),
  Appendix C, "Disconnected communities in the Louvain algorithm", finds such communities in protein
  interaction networks, for modularity and for the Constant Potts Model, with two implementations.
  The explanation is that of Fig. 2 of the paper: a hub joins a community early and leaves it later.
  The thesis notes that splitting the community into its components improves modularity, and reports
  that V. A. Traag confirmed the finding and supplied a version of his program that splits such
  communities.
- F. A. Wolf et al., Genome Biology 20, 59 (2019), <https://doi.org/10.1186/s13059-019-1663-x>,
  first posted in October 2017, describe the same mechanism and the same repair in their
  [supplement](https://edoc.mdc-berlin.de/id/eprint/18120/7/18120suppl.pdf).
- U. N. Raghavan, R. Albert, S. Kumara, Phys. Rev. E 76, 036106 (2007),
  [arXiv:0709.2938](https://arxiv.org/abs/0709.2938), find disconnected communities in label
  propagation, and split them.

The paper cites these works, the first two only for the repair by components. What it adds to them
is an example with numbers, the notion of a badly connected community, of which a disconnected one
is the extreme case, measurements on large networks, and an algorithm that is proved to avoid both.
No theorem of the paper was found in an earlier work, apart from the statements of Waltman and van
Eck and the properties of optimal partitions of Reichardt and Bornholdt mentioned above.

### Concurrent work

N. Veldt, D. F. Gleich, A. Wirth, *A correlation clustering framework for community detection*, WWW
2018, <https://doi.org/10.1145/3178876.3186110>, first posted as
[arXiv:1712.05825](https://arxiv.org/abs/1712.05825) in December 2017, ten months before the paper.
The two works do not cite each other. Their objective LambdaCC, with a parameter `λ`, is for nodes
of weight one the Constant Potts Model with `γ = λ`, up to a constant, and for nodes weighted by
their degrees it is modularity (Theorem 1). Several statements overlap with the paper's:

- the clusters of an optimal clustering have density at least `λ` (Theorem 3), and the cut between a
  cluster and the rest of the graph is bounded in terms of `λ` (Theorem 2);
- the output of the Louvain algorithm for this objective satisfies the same bound on its cuts,
  because no two of its clusters can be merged (Theorem 10). This uses the `γ`-separation that the
  paper proves for the Louvain algorithm.

They do not consider disconnected communities or a refinement of the algorithm. In
[arXiv:1809.09493](https://arxiv.org/abs/1809.09493), posted in September 2018, the same authors
study how well the objective can be approximated. No independent work with the algorithm of the
paper or with its guarantees for sets of nodes was found.

### Since the paper

No work that corrects a theorem of the paper, refutes one, or points out the errors of Section 3 was
found. One preprint claimed a counterexample and withdrew the claim (the first entry below).

**The guarantees.**

- S. Sahu, [arXiv:2402.11454](https://arxiv.org/abs/2402.11454) (preprint), claimed in its first two
  versions, of February 2024, that the Leiden algorithm can return disconnected communities, with a
  counterexample and measurements. The later versions, from March 2024, do not have the claim: they
  present another way to repair the Louvain algorithm, and the third says that the measurements had
  errors. The counterexample is not a run of Algorithm A.2. In it a node that has already been
  merged leaves its community during the refinement phase, while the algorithm moves only nodes that
  are still alone; and it ends at a level where a community of the local moving phase still has
  several nodes, where the algorithm goes on.
- S. Sahu, K. Kothapalli, D. S. Banerjee, *Fast Leiden algorithm for community detection in shared
  memory setting*, ICPP 2024, <https://doi.org/10.1145/3673038.3673146>,
  [arXiv:2312.13936](https://arxiv.org/abs/2312.13936), give a parallel version. The early versions
  of the preprint report a small fraction of disconnected communities for the original program and
  for igraph. From the fifth version on there is none, and those numbers are attributed to isolated
  nodes lost in a change of file format and to the numerical precision of one quality function of
  the original program. They still report disconnected communities for the parallel programs of
  NetworKit and cuGraph.
- M. S. Gilbert, K. Madduri, IPDPS 2026, <https://doi.org/10.1109/IPDPS65963.2026.00020>,
  [arXiv:2608.01503](https://arxiv.org/abs/2608.01503), restate the paper's guarantees for a graph
  with signed weights, note that the proofs do not depend on the probabilities of the refinement
  phase but on which choices are possible, and give a parallel refinement that reaches the same
  partitions as the paper's (Lemmas 1 and 2), hence has the same guarantees (Theorem 1). According
  to them the refinement in the parallel program of Sahu et al. has race conditions that break the
  guarantees, and that of NetworKit is not random, so that uniform `γ`-density and subset optimality
  are not guaranteed in the limit.
- C. Lin et al., [arXiv:2601.08554](https://arxiv.org/abs/2601.08554) (preprint), maintain the
  communities while the graph changes. They claim that the earlier dynamic versions of the Leiden
  algorithm can do an amount of work that is not bounded in terms of the change, and that theirs is
  bounded relative to the algorithm (Theorem 1). Subpartition `γ`-density is observed for most of
  its communities in experiments and not proved. Other dynamic versions, by S. Sahu,
  <https://doi.org/10.1109/SCI68648.2025.11333864>
  ([arXiv:2405.11658](https://arxiv.org/abs/2405.11658)) and
  <https://doi.org/10.1145/3806645.3807601> ([arXiv:2410.15451](https://arxiv.org/abs/2410.15451)),
  and by Bokov et al., [arXiv:2502.18497](https://arxiv.org/abs/2502.18497) (preprint), prove none
  of the guarantees.
- M. Park et al., *Well-connectedness and community detection*, PLOS Complex Systems 1, e0000009
  (2024), <https://doi.org/10.1371/journal.pcsy.0000009>,
  [arXiv:2303.02813](https://arxiv.org/abs/2303.02813), find that communities returned by the Leiden
  algorithm often have a small edge cut, of at most `log₁₀ n` edges for a community of `n` nodes.
  They derive from the paper's inequality that every edge cut of a community of an optimal partition
  for the Constant Potts Model has at least `γ (n - 1)` edges, and note that this says little for
  small `γ`. This does not contradict the paper, whose guarantee is relative to `γ`: they ask for a
  different notion of a well connected community.
- J. Willson, T. Warnow, PLOS Complex Systems 1, e0000011 (2024),
  <https://doi.org/10.1371/journal.pcsy.0000011>,
  [arXiv:2309.09386](https://arxiv.org/abs/2309.09386), prove that optimal partitions for the
  Constant Potts Model satisfy their axioms for a clustering method, one of which asks for well
  connected clusters, and that those for modularity do not.
- M. Dollmann,
  [*Graph Clustering: A Comparison of Louvain and Leiden*](https://hpi.de/oldsite/fileadmin/user_upload/fachgebiete/friedrich/documents/Schirneck/Dollmann_bachelor_thesis.pdf),
  bachelor thesis, Vienna (2023), retells the paper's proofs, and says that the sequence of moves
  needed for subset optimality occurs eventually with probability one, which the paper leaves
  implicit (Section 3, E12). One of its sentences says that the Leiden algorithm reaches an optimal
  partition, which is not what subset optimality gives, as the thesis itself notes elsewhere.

**Local moves and their number.**

- L. L. Felipe, K. Avrachenkov, D. S. Menasché, Physica A 680, 130989 (2025),
  <https://doi.org/10.1016/j.physa.2025.130989>,
  [arXiv:2509.03834](https://arxiv.org/abs/2509.03834), treat the moves of single nodes under the
  Constant Potts Model as a game, and prove that for a rational resolution `γ = b/c` improving moves
  reach a node optimal partition of an unweighted graph on `n` nodes within `O(c n²)` steps. They
  leave irrational `γ` open.
- V. Cohen-Addad, A. Kosowski, F. Mallmann-Trenn, D. Saulpic, *On the power of Louvain in the
  stochastic block model*, NeurIPS 2020,
  [proceedings](https://papers.nips.cc/paper/2020/file/29a6aa8af3c942a277478a90aa4cae21-Paper.pdf),
  prove that a local algorithm close to the first phase of the Louvain algorithm recovers two
  planted communities with high probability. V. Cohen-Addad, F. Mallmann-Trenn, D. Saulpic, PODC
  2022, <https://doi.org/10.1145/3519270.3538449>, give a parallel version.
- S. Bhamidi et al., ICALP 2026,
  [proceedings](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/LIPIcs.ICALP.2026.28/LIPIcs.ICALP.2026.28.pdf),
  [arXiv:2605.10911](https://arxiv.org/abs/2605.10911), prove that with three planted communities or
  more modularity has the overlap gap property, which rules out a class of local algorithms. They
  note that the local moves of the Louvain and Leiden algorithms can be trapped.
- J. Shi et al., Proc. VLDB Endow. 14, 2305 (2021), <https://doi.org/10.14778/3476249.3476282>,
  [arXiv:2108.01731](https://arxiv.org/abs/2108.01731), prove that computing the partition that the
  Louvain algorithm returns for the correlation clustering objective is P-complete (Theorem D.1 of
  the preprint), with graphs that have negative weights.

No bound on the number of iterations that the Leiden algorithm needs to become stable, or to reach a
subset optimal partition, was found.

**How far a locally optimal partition is from an optimal one.** The paper asks for an a priori bound
on the quality of a uniformly `γ`-dense partition. No work that answers this question was found. The
closest ones are about other bounds:

- V. Cohen-Addad et al., *Combinatorial correlation clustering*, STOC 2024,
  <https://doi.org/10.1145/3618260.3649712>, [arXiv:2404.05433](https://arxiv.org/abs/2404.05433),
  prove that a partition which is not improved by making any set of nodes a new community, taken
  from all the others at once, has at most twice the smallest number of disagreements (Lemma 14).
  The lemma has a weight for each pair of nodes, so it covers LambdaCC for every `λ`; the main
  results are for unweighted correlation clustering, which is LambdaCC with `λ = 1/2`. The condition
  is stronger than subset optimality, where the set lies in one community, and the factor is for the
  number of disagreements and not for the quality of the paper.
- For partitions that no move of a single node improves, M. Hoefer, dissertation, Konstanz (2007),
  <https://algo.rwth-aachen.de/team/hoefer/papers/diss.pdf>, Theorem 8.1, and M. Feldman, L.
  Lewin-Eytan, J. Naor, ACM Trans. Parallel Comput. 2 (2015), <https://doi.org/10.1145/2742345>,
  bound how far they can be from an optimal one in correlation clustering: by a factor of order `n`
  for the number of disagreements (Theorem 5.12 of the second) and of order `√n` for the number of
  agreements.
- Brandes et al. (2008, above) prove that the greedy algorithm that merges communities has no finite
  approximation factor for modularity (Theorem 5.1).
- D. García-Soriano, A. Miyauchi, [arXiv:2609.35453](https://arxiv.org/abs/2609.35453) (preprint),
  claim a polynomial-time algorithm that maximizes modularity with an additive error of 0.3790,
  smaller than those of Dinh et al. and of Kawase et al.

**Programs.** Some reported failures concern programs that differ from the algorithm of the paper,
and not its theorems.

- The original program does not test, in the refinement phase, whether a community is well connected
  in the sense of Algorithm A.2, since the test has no meaning for some of its quality functions.
  Its author confirms this and says that the Java program of the authors and igraph follow the paper
  ([leidenalg #73](https://github.com/vtraag/leidenalg/issues/73),
  [libleidenalg #24](https://github.com/vtraag/libleidenalg/issues/24)).
- A version of igraph dropped the moves of the last level, and could return a disconnected community
  and never stop ([igraph #2934](https://github.com/igraph/igraph/issues/2934), corrected). Runs
  that never stop because of rounding are reported in
  [igraph #3123](https://github.com/igraph/igraph/pull/3123) and
  [leidenalg #243](https://github.com/vtraag/leidenalg/issues/243), and disconnected communities in
  very large graphs because of rounding in
  [leidenalg #175](https://github.com/vtraag/leidenalg/issues/175).

### Formalizations

None of the formalizations below was used for this one.

- [andreswebs/meso](https://github.com/andreswebs/meso), a library in Go for community detection,
  has in its directory `verification/lean` a model in Lean 4 of the Louvain and Leiden algorithms,
  derived from the paper, in a repository created in July 2026. This description follows its
  documentation and its main statements; its proofs were not read or built. For modularity and the
  Constant Potts Model it proves that aggregation keeps the quality and that a run never lowers it.
  It also proves that the refinement phase gives connected communities, and that the loops stop. For
  the Constant Potts Model its theorem `leidenGuarantees_of_stable` proves `γ`-separation, a form of
  `γ`-connectivity, and that no community has a split with too few edges between the two parts. Its
  hypotheses are that no node move, no merging of communities and no move of a set of nodes improves
  the partition, and that the partition is built by mergers from communities that are already well
  connected. That no move of a set of nodes improves the partition is the paper's subset optimality
  itself, which the paper proves for asymptotically stable partitions; the documentation has no
  theorem that the algorithm reaches such a partition. The `γ`-connectivity there means that a
  community is connected and that its density, in the normalization of that model, is at least `γ`,
  instead of the recursive definition of the paper. The random choices, the convergence of the
  iterations, the reachability of optimal partitions (Appendix C) and the bound of Theorem 14 are
  not in the documentation.
- [lean4-louvain](https://github.com/formal-network-science/lean4-louvain) (Lean 4, December 2026),
  in the same collection as this work, formalizes Blondel et al. (2008): the gain of a move, that
  the two loops stop, that aggregation keeps the modularity, that no two communities of the output
  can be merged with a gain, and the paper's examples. It does not treat the connectivity of the
  communities.
- Modularity, without the Leiden algorithm, is in the collections of Google DeepMind (Lean 4,
  December 2026). The shared library
  [formal-papers](https://github.com/google-deepmind/formal-papers) has the modularity of a
  multigraph (`PaperLib/Combinatorics/Graph/Modularity.lean`). In
  [formal-papers-2022](https://github.com/google-deepmind/formal-papers-2022) the entry on
  arXiv:2209.11617 proves the gain formula of the Louvain algorithm and that its aggregation keeps
  the modularity. In [formal-papers-2023](https://github.com/google-deepmind/formal-papers-2023) the
  entry on arXiv:2311.05196 proves the range `-1/2 ≤ Q < 1` of the weighted modularity, for `γ = 1`.
  The entries on arXiv:2504.17615 and arXiv:2509.09023 in
  [formal-papers-2025](https://github.com/google-deepmind/formal-papers-2025) treat modularity under
  the coarsening of a graph, and the one on arXiv:2609.07896 in
  [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026) treats modularity in
  the planted partition model. Only their public descriptions were read.

No formalization of the Leiden algorithm with its random choices, or in a system other than Lean,
was found.

## 11. What's next

### Open directions

- **An a priori bound** (the paper's open problem, l. 1627). Theorem 14 bounds the quality of an
  optimal partition by that of a given partition; the paper asks for a bound on the minimal quality
  of a uniformly `γ`-dense partition. Taken literally, the question has a complete answer: over all
  uniformly `γ`-dense partitions the minimum is the quality of the partition into single nodes, for
  every graph ([`isLeast_quality_uniformlyDense`](../../Leiden/Bounds/Optimality.lean#L193)), which is `0` for an unweighted graph and the
  Constant Potts Model ([`quality_unweighted_bot`](../../Leiden/Bounds/Optimality.lean#L201)). This is no guarantee of being close to optimal,
  since the partition into single nodes may be as far from it as `H(P*)` itself. A useful bound has
  to use more than uniform `γ`-density, such as the subset optimality of the partitions to which the
  algorithm converges. How far those partitions can be from optimal is not treated here.
- **The time to reach subset optimality.** [`leiden_converges`](../../Leiden/Probability/Convergence.lean#L50) proves almost sure convergence and
  gives no rate. The proof gives a positive lower bound on the probability that an iteration leaves
  a partition that is not subset optimal, which depends on `θ` and on the graph. A useful bound on
  the expected number of iterations would have to control the probability that the refinement
  assembles a given minimal non-optimal subset, which is a product of merger probabilities over its
  nodes.
- **Isolated nodes, and ties.** The connectivity of the communities fails only for nodes of size
  `0`, which the refinement phase may merge because it accepts gains of `0`; the local moving phase
  may put one with another node, because a community of size `0` ties with the empty one. With
  strictly positive gains only, no isolated node would be merged, and Lemma 10 would still hold:
  every split of a minimal non-optimal subset has a positive excess ("Simpler proofs", below), so
  the moves that build it can be chosen with positive gains. But a level could then repeat itself
  forever, when a community is as good as its split. The aim is a rule for ties, or for stopping,
  with which an iteration always stops and all the guarantees, connectivity included, hold for every
  graph.
- **The bound without unit weights.** [`bound_gains`](../../Leiden/Bounds/Optimality.lean#L288) replaces `(1 - γ/w̄) E(C, D)` by a sum over the
  pairs of nodes, and one heavy edge does not weaken the bound for all the others. How far it is
  from the quality of an optimal partition on given networks is not treated here.

### Simpler proofs

- **Theorem 14** never uses that `P*` is optimal, and the inequality `E(S, R) ≤ ‖S‖ ‖R‖` that the
  paper uses for sets is a sum over pairs of nodes. [`bound_gains`](../../Leiden/Bounds/Optimality.lean#L288) states the result in that form,
  for every graph and every `γ`; the bounds for unweighted graphs, for weighted graphs and for
  modularity are special cases of its proof ([`bound_of_le`](../../Leiden/Bounds/Optimality.lean#L219)). Checked in Lean.
- **Lemma 9** assumes that a split of `S` has a negative excess and derives a contradiction.
  Directly: for `S = S₁ ∪ S₂`, the gain of moving `S` to `D` is the sum of the gains of moving `S₁`
  and `S₂` to `D`, plus `2 (E(S₁, S₂) - γ ‖S₁‖ ‖S₂‖)`. If `S` gains and neither part does, then
  `E(S₁, S₂) > γ ‖S₁‖ ‖S₂‖`. Every split of `S` has a positive excess, which says more than the
  optimality of `{S}`. Checked on paper.

### The formalization

- [`Leiden/Basic/`](../../Leiden/Basic) holds general developments that could go to Mathlib: a search through all
  partitions of `Fin n` that the kernel can run ([`Leiden.Basic.Combinatorics.FinpartitionSearch`](../../Leiden/Basic/Combinatorics/FinpartitionSearch.lean)),
  which depends only on `Finpartition`, the construction of a Markov chain on a countable set with
  given transition probabilities, with a criterion for not staying in a state
  ([`Leiden.Basic.Probability.MarkovChain`](../../Leiden/Basic/Probability/MarkovChain.lean)), which depends on the product measures of Mathlib; and
  the fact that a sequence in a finite type, in which each step keeps the element or strictly
  increases a function of it, is constant from some index on ([`Leiden.Basic.Order.EventuallyConst`](../../Leiden/Basic/Order/EventuallyConst.lean)).
- The definitions of the Louvain algorithm and of modularity here are those of this paper, for
  graphs with sizes. A formalization of Blondel et al. (2008) has the algorithm with its own
  conventions; a bridge between the two belongs in the library of the hub.
- The running times (the fast local move procedure visits a node only when its neighbourhood
  changed) could be stated in a model that counts steps.
