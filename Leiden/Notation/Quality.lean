module

public import Leiden.Notation.Aggregate
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FieldSimp

/-! # The quality functions of Appendix A

The Constant Potts Model and modularity as instances of `Graph.quality`, and the two properties that
Appendix A asks of a quality function: the same value on a graph and on its aggregate graph
(`Graph.quality_aggregate_bot`), and a gain when a disconnected community is split
(`Graph.delta_pos_of_disconnected`, `Graph.quality_lt_splitComponents`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **The Constant Potts Model** (`eq:CPM`): `H(G, P) = ∑_C [E(C, C) - γ (|C| choose 2)]`. -/
theorem quality_cpm (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (γ : ℝ) (P : Partition V) :
    (cpm w hw).quality γ P = ∑ C ∈ P.parts, ((cpm w hw).edges C C - γ * ((#C).choose 2 : ℕ)) := by
  sorry

/-- For the Constant Potts Model, the recursive size of a set of nodes is its number of nodes. -/
theorem setSize_cpm (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (C : Finset V) :
    (cpm w hw).setSize C = #C := by
  sorry

/-- **The recursive size is the size of the flattening** (`recursive-size`), `‖S‖ = |flat(S)|`, for
a set `S` of communities. -/
theorem setSize_aggregate_cpm (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (P : Partition V)
    (S : Finset P.parts) : ((cpm w hw).aggregate P).setSize S = #(flat S) := by
  sorry

/-- **The example of a recursive size** (`recursive-size-example`): for the partition
`S = {{a, b}, {c}, {d, e, f}}`, `‖S‖ = 6`, `|S| = 3` and `flat(S) = {a, b, c, d, e, f}`. -/
theorem recursiveSize_example (w : Sym2 (Fin 6) → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ P : Partition (Fin 6), P.parts = {{0, 1}, {2}, {3, 4, 5}} ∧
      ((cpm w hw).aggregate P).setSize univ = 6 ∧ #P.parts = 3 ∧
      flat (univ : Finset P.parts) = {0, 1, 2, 3, 4, 5} := by
  sorry

/-- The degrees add up to twice the total weight. -/
theorem setSize_univ_modularity (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (modularity w hw).setSize univ = 2 * totalWeight w := by
  sorry

/-- **Modularity** (`eq:modularity`): with degrees as sizes and the resolution `γ / 2m`, the quality is
`m` times the modularity plus the constant `γ / 2`. (The paper gives the factor as `2m`.) -/
theorem quality_modularity (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (hm : 0 < totalWeight w) (γ : ℝ)
    (P : Partition V) :
    (modularity w hw).quality (γ / (2 * totalWeight w)) P =
      totalWeight w * newmanModularity w hw γ P + γ / 2 := by
  sorry

/-- The aggregate graph of a graph seen by modularity has the degrees of its own edges as sizes
(`modularity-aggregate`): modularity stays modularity at every level. -/
theorem size_aggregate_modularity (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) (P : Partition V)
    (C : P.parts) :
    ((modularity w hw).aggregate P).size C =
      (modularity ((modularity w hw).aggregate P).weight
        ((modularity w hw).aggregate P).weight_nonneg).size C := by
  sorry

namespace Graph

variable (G : Graph V) {γ : ℝ}

omit [Fintype V] [DecidableEq V] in
theorem setSize_pos (hpos : ∀ v, 0 < G.size v) {C : Finset V} (hC : C.Nonempty) : 0 < G.setSize C :=
  sum_pos (fun v _ => hpos v) hC

/-- **A disconnected community can be split with a gain** (`disconnected-gain`): when a community is
the union of two parts with no edge between them, separating either part increases the quality. -/
theorem delta_pos_of_disconnected (hpos : ∀ v, 0 < G.size v) (hγ : 0 < γ) {P : Partition V}
    {C S₁ S₂ : Finset V} (hC : C ∈ P.parts) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty)
    (hdisj : Disjoint S₁ S₂) (hunion : S₁ ∪ S₂ = C) (hE : G.edges S₁ S₂ = 0) :
    0 < G.delta γ P S₁ ∅ ∧ 0 < G.delta γ P S₂ ∅ := by
  sorry

open Classical in
/-- The partition of the nodes into the connected components of the communities of `P`. -/
def splitComponents (P : Partition V) : Partition V :=
  partitionBy (SimpleGraph.connectedComponentMk (V := V)
    { Adj := fun u v => G.toSimpleGraph.Adj u v ∧ P.part u = P.part v
      symm.symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩ })

/-- **Splitting the communities into their connected components** (`split-components`) gives connected
communities, and increases the quality if one of them was disconnected. -/
theorem quality_lt_splitComponents (hpos : ∀ v, 0 < G.size v) (hγ : 0 < γ) (P : Partition V) :
    (∀ C ∈ (G.splitComponents P).parts, IsConnected G C) ∧
      ((∃ C ∈ P.parts, ¬ IsConnected G C) →
        G.quality γ P < G.quality γ (G.splitComponents P)) := by
  sorry

end Graph

end Leiden

end
