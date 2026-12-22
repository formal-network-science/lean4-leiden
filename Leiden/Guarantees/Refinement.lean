module

public import Leiden.Guarantees.MoveNodesFast

/-! # The refinement phase

`RefinePartition(G, P)` refines `P` (`RefinePartition.le`), and each of its communities is made by
adding nodes one at a time (`RefinePartition.induction`): a node `u` joins a set `C` only if
`E(u, C) ≥ γ ‖u‖ ‖C‖` and `C` is well connected within its community of `P`. -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- A set of nodes built by `MergeNodesSubset` within `S`: single nodes, to which nodes `u` are added
one at a time with `E(u, C) ≥ γ ‖u‖ ‖C‖`, each time to a set `C` that is well connected within
`S`. It is the sequence `S₁, …, S_k` of the proofs of Theorems 5 and 6. -/
inductive Grown (G : Graph V) (γ : ℝ) (S : Finset V) : Finset V → Prop
  | single {v : V} (hv : v ∈ S) : Grown G γ S {v}
  | add {C : Finset V} {u : V} (hC : Grown G γ S C) (hu : u ∈ S) (huC : u ∉ C)
      (hwell : 0 ≤ G.excess γ C (S \ C)) (h : 0 ≤ G.excess γ {u} C) : Grown G γ S (insert u C)

theorem RefinePartition.le {P R : Partition V} (h : RefinePartition G γ P R) : R ≤ P := by
  sorry

/-- Every community of the refined partition is built by adding nodes one at a time. -/
theorem RefinePartition.grown {P R : Partition V} (h : RefinePartition G γ P R) {A C : Finset V}
    (hA : A ∈ R.parts) (hC : C ∈ P.parts) (hAC : A ⊆ C) : Grown G γ C A := by
  sorry

/-- The choices of `RefinePartition` can be made for each community separately: if `MergeNodesSubset`
can lead from the partition into single nodes to a partition with the community `S ⊆ C`, so can
`RefinePartition`. -/
theorem exists_refinePartition {P : Partition V} {C S : Finset V} (hC : C ∈ P.parts) (hS : S ⊆ C)
    (hS' : S.Nonempty) (h : ∃ R, MergeNodesSubset G γ C ⊥ R ∧ S ∈ R.parts) :
    ∃ R, RefinePartition G γ P R ∧ S ∈ R.parts := by
  sorry

/-- `RefinePartition` always returns a partition. -/
theorem exists_refinePartition' (G : Graph V) (γ : ℝ) (P : Partition V) :
    ∃ R, RefinePartition G γ P R := by
  sorry

end Leiden

end
