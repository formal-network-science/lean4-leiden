module

public import Leiden.Notation.Aggregate
public import NetworkScience.Multigraph.Blocks

/-! # The multigraphs of the collection

The paper describes its aggregate graphs as multigraphs. The multigraphs of the root library
`NetworkScience`, each edge having weight `1`, are graphs of this formalization: the degrees and the
number of edges agree, and `AggregateGraph` is the quotient of the multigraph by the partition,
whose edges are those of the multigraph. -/

@[expose] public section

open Finset NetworkScience

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The weights of a multigraph: the numbers of edges between the pairs of nodes. -/
def multigraphWeight (G : Multigraph V) (e : Sym2 V) : ℝ := G.mult e

omit [Fintype V] [DecidableEq V] in
theorem multigraphWeight_nonneg (G : Multigraph V) (e : Sym2 V) : 0 ≤ multigraphWeight G e :=
  Nat.cast_nonneg _

omit [Fintype V] [DecidableEq V] in
/-- A simple graph is the same graph, taken directly or as a multigraph. -/
theorem cpm_ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] :
    cpm (multigraphWeight (Multigraph.ofSimpleGraph H)) (multigraphWeight_nonneg _) =
      unweighted H := by
  have h : multigraphWeight (Multigraph.ofSimpleGraph H) =
      fun e => if e ∈ H.edgeSet then 1 else 0 := funext fun e => by
    simp only [multigraphWeight, Multigraph.ofSimpleGraph, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  simp only [unweighted, h]

/-- The size of a node for modularity is its degree in the multigraph. -/
theorem size_modularity_multigraph (G : Multigraph V) (v : V) :
    (modularity (multigraphWeight G) (multigraphWeight_nonneg G)).size v = G.degree v := by
  have h : ∀ u, G.adj v u = G.mult s(v, u) + if v = u then G.mult s(v, v) else 0 := fun u => by
    by_cases h : v = u
    · subst h
      rw [G.adj_self, ite_eq_left rfl, two_mul]
    · rw [G.adj_of_ne h, ite_eq_right h, add_zero]
  simp only [modularity, multigraphWeight, Multigraph.degree, h, sum_add_distrib, sum_ite_eq,
    mem_univ, ite_true, Nat.cast_add, Nat.cast_sum]

omit [DecidableEq V] in
/-- The total weight is the number of edges of the multigraph. -/
theorem totalWeight_multigraph (G : Multigraph V) :
    totalWeight (multigraphWeight G) = G.numEdges := by
  simp only [totalWeight, multigraphWeight, Multigraph.numEdges, Nat.cast_sum]

/-- **The aggregate graph is a multigraph** (`aggregate-multigraph`): its weights are the numbers of
edges of the quotient of the multigraph by the partition, which has the same edges. -/
theorem aggregate_multigraph (G : Multigraph V) (P : Partition V) :
    ((cpm (multigraphWeight G) (multigraphWeight_nonneg G)).aggregate P).weight =
        multigraphWeight (G.quotient (community P)) ∧
      (G.quotient (community P)).numEdges = G.numEdges := by
  refine ⟨funext fun e => ?_, G.numEdges_quotient _⟩
  simp only [Graph.aggregate, cpm, multigraphWeight, Multigraph.quotient, Nat.cast_sum]

end Leiden
