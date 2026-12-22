module

public import Leiden.Notation.Quality

/-! # Induced subgraphs

The subgraph induced by a set of nodes `C` (`Graph.induce`) keeps the weights of its edges and the
sizes of its nodes, so that sets of nodes have in it the qualities and the excesses that they have
in the whole graph. A set of its nodes is a set of nodes of the whole graph by `lift`. -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The subgraph induced by a set of nodes. -/
def Graph.induce (G : Graph V) (S : Finset V) : Graph S where
  weight e := G.weight (e.map Subtype.val)
  size v := G.size v
  weight_nonneg _ := G.weight_nonneg _
  size_nonneg _ := G.size_nonneg _
  size_pos_of_edge u v huv h := G.size_pos_of_edge u v (fun e => huv (Subtype.ext e)) h

/-- A set of nodes of the subgraph induced by `C`, as a set of nodes of the whole graph. -/
abbrev lift {C : Finset V} (S : Finset C) : Finset V := S.map (Function.Embedding.subtype (· ∈ C))

variable (G : Graph V) (γ : ℝ) {C : Finset V}

theorem Graph.edges_induce (S T : Finset C) :
    (G.induce C).edges S T = G.edges (lift S) (lift T) := by
  rw [Graph.edges, Graph.edges]
  refine sum_nbij (Sym2.map Subtype.val) ?_ (Sym2.map.injective Subtype.val_injective).injOn ?_
    fun _ _ => rfl
  · intro e he
    obtain ⟨-, u, hu, v, hv, rfl⟩ := mem_filter.1 he
    exact mem_filter.2 ⟨mem_univ _, u, mem_map_of_mem _ hu, v, mem_map_of_mem _ hv, rfl⟩
  · intro e he
    obtain ⟨-, u, hu, v, hv, rfl⟩ := mem_filter.1 (mem_coe.1 he)
    obtain ⟨u, hu', rfl⟩ := mem_map.1 hu
    obtain ⟨v, hv', rfl⟩ := mem_map.1 hv
    exact ⟨s(u, v), mem_coe.2 (mem_filter.2 ⟨mem_univ _, u, hu', v, hv', rfl⟩), rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem Graph.setSize_induce (S : Finset C) : (G.induce C).setSize S = G.setSize (lift S) :=
  (sum_map S (Function.Embedding.subtype (· ∈ C)) G.size).symm

theorem Graph.setQuality_induce (S : Finset C) :
    (G.induce C).setQuality γ S = G.setQuality γ (lift S) := by
  rw [Graph.setQuality, Graph.setQuality, G.edges_induce, G.setSize_induce]

theorem Graph.excess_induce (S T : Finset C) :
    (G.induce C).excess γ S T = G.excess γ (lift S) (lift T) := by
  rw [Graph.excess, Graph.excess, G.edges_induce, G.setSize_induce, G.setSize_induce]

end Leiden

end
