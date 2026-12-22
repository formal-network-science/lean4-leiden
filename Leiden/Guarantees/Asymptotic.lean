module

public import Leiden.Guarantees.StableIteration
public import Leiden.Reachability.NonDecreasing

/-! # The asymptotic guarantees (Appendix D.3)

A sequence of iterations of the Leiden algorithm is eventually constant (Lemma 8,
`lemma8`). A minimal non-optimal subset of a community is optimal by itself (Lemma 9) and
can be found by `MergeNodesSubset` (Lemma 10), so that the partitions that no iteration changes,
whatever its random choices, are the subset optimal ones (Theorem 11, `theorem11`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- **Lemma 8** (`lem:convergence`): the partitions of a sequence of iterations of the Leiden algorithm
are the same from some iteration on. -/
theorem lemma8 {X : ℕ → Partition V} (hX : ∀ t, LeidenIteration γ G (X t) (X (t + 1))) :
    ∃ τ, ∀ t ≥ τ, X t = X τ := by
  sorry

/-- A non-optimal subset of a community of `P`: it can be moved to another or to an empty community
with a gain. -/
def NonOptimalSubset (G : Graph V) (γ : ℝ) (P : Partition V) (S : Finset V) : Prop :=
  (∃ C ∈ P.parts, S ⊆ C) ∧ ∃ D ∈ insert ∅ P.parts, 0 < G.delta γ P S D

/-- A minimal non-optimal subset: a non-optimal subset of which no proper subset is non-optimal. -/
def MinimalNonOptimalSubset (G : Graph V) (γ : ℝ) (P : Partition V) (S : Finset V) : Prop :=
  NonOptimalSubset G γ P S ∧ ∀ S' ⊂ S, ¬ NonOptimalSubset G γ P S'

/-- The subgraph induced by a set of nodes. -/
def Graph.induce (G : Graph V) (S : Finset V) : Graph S where
  weight e := G.weight (e.map Subtype.val)
  size v := G.size v
  weight_nonneg _ := G.weight_nonneg _
  size_nonneg _ := G.size_nonneg _
  size_pos_of_edge u v huv h := G.size_pos_of_edge u v (fun e => huv (Subtype.ext e)) h

/-- **Lemma 9** (`lem:minimal_non_optimal_subset`): for a minimal non-optimal subset `S`, the partition
`{S}` of the subgraph induced by `S` is optimal. -/
theorem lemma9 {P : Partition V} {S : Finset V} (h : MinimalNonOptimalSubset G γ P S) :
    ∀ Q : Partition S, Q.parts = {univ} → IsOptimal (G.induce S) γ Q := by
  sorry

/-- **Lemma 10** (`lem:find_optimal`): `MergeNodesSubset` can find any minimal non-optimal subset of a
community `C`: some choices lead from the partition into single nodes to a partition with the
community `S`. -/
theorem lemma10 {P : Partition V} {C S : Finset V} (hC : C ∈ P.parts) (hS : S ⊆ C)
    (h : MinimalNonOptimalSubset G γ P S) : ∃ R, MergeNodesSubset G γ C ⊥ R ∧ S ∈ R.parts := by
  sorry

/-- From any partition, some choices let the Leiden algorithm stop. -/
theorem exists_leidenIteration (G : Graph V) (γ : ℝ) (P : Partition V) :
    ∃ P', LeidenIteration γ G P P' := by
  sorry

/-- An iteration of the Leiden algorithm keeps a subset optimal partition, whatever its choices. -/
theorem SubsetOptimal.eq_of_leidenIteration {P P' : Partition V} (h : SubsetOptimal G γ P)
    (h' : LeidenIteration γ G P P') : P' = P := by
  sorry

/-- From a partition that is not subset optimal, some choices let an iteration of the Leiden algorithm
improve the partition. -/
theorem exists_leidenIteration_ne {P : Partition V} (h : ¬ SubsetOptimal G γ P) :
    ∃ P', LeidenIteration γ G P P' ∧ P' ≠ P := by
  sorry

/-- **Theorem 11** (`thm:subset_optimality`): a partition is asymptotically stable if and only if it is
subset optimal. -/
theorem theorem11 {P : Partition V} :
    AsymptoticallyStable G γ P ↔ SubsetOptimal G γ P := by
  sorry

/-- **Corollary 12** (`cor:uniform`): an asymptotically stable partition is uniformly `γ`-dense. -/
theorem corollary12 {P : Partition V} (h : AsymptoticallyStable G γ P) :
    UniformlyDense G γ P := by
  sorry

end Leiden

end
