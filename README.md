# Leiden (Traag, Waltman, van Eck 2019), in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-leiden/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-leiden/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Vincent A. Traag, Ludo Waltman and Nees Jan van Eck (2019), "From Louvain
to Leiden: guaranteeing well-connected communities", Scientific Reports 9, 5233,
<https://doi.org/10.1038/s41598-019-41695-z> (arXiv:1810.08473). It belongs to the hub
[lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection)
(Community detection), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

Louvain and Leiden are algorithms that look for a partition of the nodes of a network with a high
modularity, or a high value of the Constant Potts Model. The paper shows that the Louvain algorithm
may return communities that are badly connected, or even disconnected. It introduces the Leiden
algorithm and proves what its partitions guarantee: in each iteration no two communities should be
merged and each one is well connected, and iterations converge to a partition in which no set of
nodes of a community should move.

Every mathematical claim of the paper is formalized and proved, for the algorithms as the
pseudo-code gives them, with their random choices. Nothing is assumed. The experiments are not
formalized. Some statements needed a hypothesis that the paper does not give: `γ ≤ 1` in the bound of
Theorem 14, and, for modularity, no isolated nodes in Lemma 2 and in the claim that all communities
are connected.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Sections I to III: quality functions, Louvain's badly connected communities, the Leiden algorithm, Table 1 | proved; claims on the resolution corrected (E2, E3); connectivity for nodes of positive size (E4) |
| Section IV: experiments | not formalized, except the claims on splitting a community, one of them corrected (E5) |
| Appendix A: definitions and pseudo-code | formalized; the algorithms as relations between input and possible outputs, and with their probabilities |
| Appendix B: a disconnected community of the Louvain algorithm | proved, with examples for unweighted graphs and for modularity |
| Appendix C: move sequences, Theorem 1 | proved |
| Appendix D: guarantees, Lemmas 2 to 10, Theorems 4 to 11, Corollary 12 | proved; Lemma 2 for nodes of positive size (E4); asymptotic stability read over all possible runs (E12) |
| Appendix E: bounds, Lemma 13 and Theorem 14 | proved, with `γ ≤ 1` in Theorem 14 (E14), and a bound for every `γ` |

## Main results

The theorems marked ★ are in the Challenge, [`palomar/Leiden/Challenge.lean`](palomar/Leiden/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](Leiden/Reachability/NonDecreasing.lean#L154) ★ | an optimal partition `P*` of `n` nodes is reached from single nodes by `n - \|P*\|` moves of single nodes, none of which decreases the quality |
| Appendix C | [`greedy_example`](Leiden/Reachability/Greedy.lean#L219) ★ | greedy moves do not always reach one |
| Section II, Appendix B | [`louvain_disconnected`](Leiden/Louvain/Examples.lean#L169) ★, [`louvain_badlyConnected`](Leiden/Louvain/Examples.lean#L217) ★ | the Louvain algorithm may return a disconnected community, and connected ones held together as weakly as one wants |
| Appendix B | [`louvain_unweighted`](Leiden/Louvain/Examples.lean#L446), [`louvain_modularity`](Leiden/Louvain/Examples.lean#L607) | the same for an unweighted graph, of which the example is an aggregate graph, and for modularity |
| Appendix D | [`louvain_separated`](Leiden/Louvain/Guarantees.lean#L148) ★, [`louvain_nodeOptimal`](Leiden/Louvain/Guarantees.lean#L193) ★ | each iteration of the Louvain algorithm returns a partition of which no two communities can be merged with a gain, and a stable one is node optimal |
| Section II | [`louvain_converges`](Leiden/Louvain/Guarantees.lean#L237) | iterating the Louvain algorithm ends in a stable partition |
| Theorem 4 | [`theorem4`](Leiden/Guarantees/EachIteration.lean#L47) ★ | each iteration of the Leiden algorithm returns a partition of which no two communities can be merged with a gain |
| Theorem 5 | [`theorem5`](Leiden/Guarantees/EachIteration.lean#L123) ★, [`leiden_isConnected`](Leiden/Guarantees/EachIteration.lean#L131) ★ | its communities are `γ`-connected, and connected when every node has a positive size |
| Theorems 6, 7 | [`theorem6`](Leiden/Guarantees/StableIteration.lean#L138) ★, [`theorem7`](Leiden/Guarantees/StableIteration.lean#L145) ★ | a partition that an iteration keeps is subpartition `γ`-dense and node optimal |
| Lemma 8 | [`lemma8`](Leiden/Guarantees/Asymptotic.lean#L32) ★ | the partitions of a sequence of iterations are the same from some iteration on |
| Theorem 11, Corollary 12 | [`theorem11`](Leiden/Guarantees/Asymptotic.lean#L458) ★, [`corollary12`](Leiden/Guarantees/Asymptotic.lean#L478) ★ | the partitions that no iteration can change are the subset optimal ones, and they are uniformly `γ`-dense |
| Section III.A | [`leiden_converges`](Leiden/Probability/Convergence.lean#L50) ★ | almost surely, the iterated algorithm ends at a subset optimal partition |
| Pseudo-code | [`sum_leidenLaw`](Leiden/Probability/Termination.lean#L183) ★ | an iteration stops with probability one |
| Theorem 14 | [`theorem14`](Leiden/Bounds/Optimality.lean#L310) ★ | in an unweighted graph, for `0 < γ ≤ 1`, `H(P*) - H(P) ≤ (1 - γ) 1/2 ∑_{C ≠ D} E(C, D)` for `P` uniformly `γ`-dense and `P*` optimal |
| Appendix E | [`bound_weighted`](Leiden/Bounds/Optimality.lean#L360), [`bound_modularity`](Leiden/Bounds/Optimality.lean#L384), [`bound_gains`](Leiden/Bounds/Optimality.lean#L288) | the bounds for weighted graphs and for modularity, and one for every graph and every `γ` |

Every result, with its label, is in [`docs/Leiden/REPORT.md`](docs/Leiden/REPORT.md), Section 8.

## What the audit found

| | Finding |
| --- | --- |
| E14 | Theorem 14 is false for `γ > 1`: one edge and `γ = 2` ([`bound_fails`](Leiden/Bounds/Optimality.lean#L321)). It holds for `γ ≤ 1`, and its version for modularity for `γ ≤ 2m`, which covers `γ = 1` |
| E4 | For modularity, the Leiden algorithm may keep an isolated node in a community with other nodes, so its communities are connected only when there is no isolated node ([`leiden_disconnected_isolated`](Leiden/Guarantees/Examples.lean#L423)). Lemma 2 needs the same hypothesis; Theorems 4 to 11 do not |
| E12 | "Asymptotically stable" is defined on one sequence of iterations. With that reading Theorem 11 is false ([`stable_improvable`](Leiden/Guarantees/Examples.lean#L362)); it holds when no possible iteration changes the partition |
| E2 | A higher resolution can give fewer communities ([`resolution_card`](Leiden/Bounds/Resolution.lean#L72)). It never puts more pairs of nodes together ([`resolution_antitone`](Leiden/Bounds/Resolution.lean#L27)) |
| E5 | Splitting a community as the Leiden algorithm finds never decreases the quality, but need not increase it |
| E7 | Some sequence of random choices never stops; the algorithm stops with probability one |
| E8, E9 | The examples of Appendices B and C are correct, and their arguments incomplete |
| E1, E6 | A factor `2` in Eq. (1) and in the relation between the two forms of modularity |

The full list is in [`docs/Leiden/REPORT.md`](docs/Leiden/REPORT.md), Sections 3 to 5. The proofs follow the paper's, except
one step of Lemma 3, where the paper's step fails for nodes of size `0` ([`docs/Leiden/REPORT.md`](docs/Leiden/REPORT.md), Section 7).

## Trust

- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the libraries it
  requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof cites; the
  differences, with their reasons, are in [`docs/Leiden/route_differences.tsv`](docs/Leiden/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa.
- AI reviews independent of their writing checked the statements and the proofs against the TeX
  source, and the findings and the account of the literature against their sources. No person has
  reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | finite partitions, simple graphs and their connectivity, product measures |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`) | the multigraphs and their quotients, to which the aggregate graphs are compared, and the sequences in a finite type that stop changing, for the iterations |
| [lean4-netsci-community-detection](https://github.com/formal-network-science/lean4-netsci-community-detection) (`NetSciCommunityDetection`) | local moving: rounds of strictly improving moves stop at a local optimum |

## Palomar

The submission is in [`palomar/Leiden/`](palomar/Leiden): [`Challenge.lean`](palomar/Leiden/Challenge.lean) states the theorems of record in Mathlib's
vocabulary, [`Solution.lean`](palomar/Leiden/Solution.lean) proves them from the library, and [`comparator.json`](palomar/Leiden/comparator.json) configures
Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Leiden/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Leiden/`](Leiden) | the paper's library: `Defs.lean` (the definitions of the Challenge), and by section `Notation/` (App. A), `Louvain/` (App. B and the guarantees of the Louvain algorithm), `Reachability/` (App. C), `Guarantees/` (App. D), `Probability/` (the laws of the algorithm and its convergence) and `Bounds/` (App. E and the resolution) |
| [`Leiden/Basic/`](Leiden/Basic) | general mathematics |
| [`Leiden/External/`](Leiden/External) | the place of cited results; the proofs use none |
| [`palomar/Leiden/`](palomar/Leiden) | the Palomar submission |
| [`docs/Leiden/`](docs/Leiden) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- Another Lean 4 model of the Louvain and Leiden algorithms is in
  [andreswebs/meso](https://github.com/andreswebs/meso): it proves guarantees of the partitions that no
  move of a set of nodes improves, without the random choices, the convergence or the bounds. The
  Louvain algorithm of Blondel et al. (2008) is formalized in
  [lean4-louvain](https://github.com/formal-network-science/lean4-louvain). Neither is used here.
- The paper in the literature: [`docs/Leiden/REPORT.md`](docs/Leiden/REPORT.md), Section 10; what
  could come next: Section 11.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`docs/Leiden/CREDITS.md`](docs/Leiden/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
