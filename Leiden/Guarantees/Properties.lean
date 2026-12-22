module

public import Leiden.Notation.Quality

/-! # The properties of partitions of Appendix D, and the implications between them

Subset optimality implies uniform `γ`-density, node optimality and `γ`-separation; uniform
`γ`-density implies subpartition `γ`-density, which implies `γ`-connectivity, which implies
connectivity. An optimal partition is subset optimal. -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ} {P : Partition V}

theorem separated_iff : Separated G γ P ↔
    ∀ C ∈ P.parts, ∀ D ∈ P.parts, C ≠ D → G.excess γ C D ≤ 0 := by
  sorry

theorem nodeOptimal_iff_excess : NodeOptimal G γ P ↔ ∀ v, ∀ D ∈ insert ∅ P.parts, D ≠ P.part v →
    G.excess γ {v} D ≤ G.excess γ {v} (P.part v \ {v}) := by
  sorry

/-- **Uniform `γ`-density, in terms of edges** (`uniform-density-edges`):
`E(S, C - S) ≥ γ ‖S‖ ‖C - S‖` for every subset `S` of every community `C`. -/
theorem uniformlyDense_iff : UniformlyDense G γ P ↔
    ∀ C ∈ P.parts, ∀ S ⊆ C, γ * (G.setSize S * G.setSize (C \ S)) ≤ G.edges S (C \ S) := by
  sorry

/-- **Subset optimality implies uniform `γ`-density** (`subset-optimal-uniform`). -/
theorem SubsetOptimal.uniformlyDense (h : SubsetOptimal G γ P) : UniformlyDense G γ P := by
  sorry

/-- **Subset optimality implies node optimality** (`subset-optimal-node`). -/
theorem SubsetOptimal.nodeOptimal (h : SubsetOptimal G γ P) : NodeOptimal G γ P := by
  sorry

/-- **Subset optimality implies `γ`-separation** (`subset-optimal-separated`). -/
theorem SubsetOptimal.separated (h : SubsetOptimal G γ P) : Separated G γ P := by
  sorry

/-- In a set all of whose splits satisfy `E ≥ γ ‖·‖ ‖·‖`, every nonempty proper subset `C` can be
extended by a node `v` with `E(v, C) ≥ γ ‖v‖ ‖C‖`: the step of the proof of Theorem 1. -/
theorem exists_excess_nonneg {C S : Finset V} (hS : ∀ R ⊆ S, 0 ≤ G.excess γ R (S \ R)) (hCS : C ⊆ S)
    (hne : C ≠ S) : ∃ v ∈ S \ C, 0 ≤ G.excess γ {v} C := by
  sorry

/-- **Uniform `γ`-density implies subpartition `γ`-density** (`uniform-subpartition`). -/
theorem UniformlyDense.subpartitionDense (h : UniformlyDense G γ P) :
    ∀ C ∈ P.parts, SubpartitionDenseSet G γ P C := by
  sorry

/-- **Subpartition `γ`-density implies `γ`-connectivity** (`subpartition-connected`). -/
theorem SubpartitionDenseSet.connectedSet {S : Finset V} (h : SubpartitionDenseSet G γ P S) :
    ConnectedSet G γ S := by
  sorry

/-- **In a subpartition `γ`-dense set, no node can be split from its community**
(`subpartition-node`). -/
theorem SubpartitionDenseSet.delta_singleton {S : Finset V} (h : SubpartitionDenseSet G γ P S)
    {v : V} (hv : v ∈ S) : G.delta γ P {v} ∅ ≤ 0 := by
  sorry

/-- **`γ`-connectivity implies connectivity** (`connected-ordinary`), for `γ > 0` and nodes of positive
size. -/
theorem ConnectedSet.isConnected (hpos : ∀ v, 0 < G.size v) (hγ : 0 < γ) {S : Finset V}
    (h : ConnectedSet G γ S) : IsConnected G S := by
  sorry

/-- **An optimal partition is subset optimal** (`optimal-subset-optimal`). -/
theorem IsOptimal.subsetOptimal (h : IsOptimal G γ P) : SubsetOptimal G γ P := by
  sorry

/-- **The resolution is a threshold for densities** (`resolution-threshold`): in a subset optimal
partition for the Constant Potts Model, a community has a density of at least `γ`, and the density
between two communities is at most `γ`. -/
theorem density_threshold {w : Sym2 V → ℝ} {hw : ∀ e, 0 ≤ w e}
    (h : SubsetOptimal (cpm w hw) γ P) :
    (∀ C ∈ P.parts, γ * ((#C).choose 2 : ℕ) ≤ (cpm w hw).edges C C) ∧
      ∀ C ∈ P.parts, ∀ D ∈ P.parts, C ≠ D → (cpm w hw).edges C D ≤ γ * (#C * #D) := by
  sorry

end Leiden

end
