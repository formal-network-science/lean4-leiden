module

public import Leiden.Guarantees.Asymptotic

/-! # Bounds on optimality (Appendix E)

The difference of quality of two partitions in terms of their intersection (Lemma 13,
`lemma13`), and the bound on the quality of an optimal partition that a uniformly `γ`-dense
partition gives (Theorem 14, `theorem14`), with its versions for weighted graphs and for
modularity. The intersection `P₁ ⊓ P₂` is Mathlib's infimum of partitions. -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- `S ~ R` in `P`: the sets `S` and `R` are inside the same community of `P`. -/
def Together (P : Partition V) (S R : Finset V) : Prop := ∃ C ∈ P.parts, S ⊆ C ∧ R ⊆ C

/-- The communities of the intersection of two partitions (`def:intersection`). -/
theorem mem_parts_inf_iff {P₁ P₂ : Partition V} {A : Finset V} :
    A ∈ (P₁ ⊓ P₂).parts ↔ A.Nonempty ∧ ∃ C ∈ P₁.parts, ∃ D ∈ P₂.parts, C ∩ D = A := by
  sorry

/-- **Two distinct communities of the intersection are not together in both partitions**
(`not-together`). -/
theorem not_together_both {P₁ P₂ : Partition V} {S R : Finset V} (hS : S ∈ (P₁ ⊓ P₂).parts)
    (hR : R ∈ (P₁ ⊓ P₂).parts) (hSR : S ≠ R) (h : Together P₁ S R) : ¬ Together P₂ S R := by
  sorry

open Classical in
/-- **Lemma 13** (`lem:diff_partition`): the difference of quality of two partitions, by the pairs of
communities of their intersection that are together in one of them. -/
theorem lemma13 (G : Graph V) (γ : ℝ) (P₁ P₂ : Partition V) :
    G.quality γ P₂ - G.quality γ P₁ =
      1 / 2 * ∑ x ∈ (P₁ ⊓ P₂).parts ×ˢ (P₁ ⊓ P₂).parts with Together P₂ x.1 x.2 ∧ x.1 ≠ x.2,
        (G.edges x.1 x.2 - γ * (G.setSize x.1 * G.setSize x.2)) -
      1 / 2 * ∑ x ∈ (P₁ ⊓ P₂).parts ×ˢ (P₁ ⊓ P₂).parts with Together P₁ x.1 x.2 ∧ x.1 ≠ x.2,
        (G.edges x.1 x.2 - γ * (G.setSize x.1 * G.setSize x.2)) := by
  sorry

/-- The bound in its general form: when `E(u, v) ≤ w ‖u‖ ‖v‖` for all pairs of distinct nodes, and
`0 ≤ γ ≤ w`. -/
theorem bound_general {w : ℝ} (hγ : 0 ≤ γ) (hw : 0 < w) (hγw : γ ≤ w)
    (hG : ∀ u v, u ≠ v → G.weight s(u, v) ≤ w * (G.size u * G.size v)) {P Pstar : Partition V}
    (hP : UniformlyDense G γ P) (hopt : IsOptimal G γ Pstar) :
    G.quality γ Pstar - G.quality γ P ≤
      (1 - γ / w) * (1 / 2 * ∑ x ∈ P.parts.offDiag, G.edges x.1 x.2) := by
  sorry

/-- **Theorem 14** (`thm:bound_external_edges`): in an unweighted graph, for `0 < γ ≤ 1`, the quality
of an optimal partition exceeds that of a uniformly `γ`-dense partition by at most `1 - γ` times the
number of edges between its communities. The paper does not state the hypothesis `γ ≤ 1`, without
which the bound fails (`bound_fails`). -/
theorem theorem14 (H : SimpleGraph V) [DecidableRel H.Adj] (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {P Pstar : Partition V} (hP : UniformlyDense (unweighted H) γ P)
    (hopt : IsOptimal (unweighted H) γ Pstar) :
    (unweighted H).quality γ Pstar - (unweighted H).quality γ P ≤
      (1 - γ) * (1 / 2 * ∑ x ∈ P.parts.offDiag, (unweighted H).edges x.1 x.2) := by
  sorry

/-- **The bound fails for `γ > 1`** (`bound-fails`): one edge, `γ = 2`, and the partition into single
nodes, which is optimal. -/
theorem bound_fails : ∃ P : Partition (Fin 2), UniformlyDense (unweighted (⊤ : SimpleGraph (Fin 2))) 2 P ∧
    IsOptimal (unweighted (⊤ : SimpleGraph (Fin 2))) 2 P ∧
    ¬ (unweighted (⊤ : SimpleGraph (Fin 2))).quality 2 P -
        (unweighted (⊤ : SimpleGraph (Fin 2))).quality 2 P ≤
      (1 - 2) * (1 / 2 * ∑ x ∈ P.parts.offDiag,
        (unweighted (⊤ : SimpleGraph (Fin 2))).edges x.1 x.2) := by
  sorry

/-- **The bound for weighted graphs** (`eq:bound_weighted`), with an upper bound `w` of the edge
weights, such as their maximum. The sum is over pairs of distinct communities, a condition that the
paper's formula omits. -/
theorem bound_weighted {wt : Sym2 V → ℝ} {hwt : ∀ e, 0 ≤ wt e} {w : ℝ} (hw : ∀ e, wt e ≤ w)
    (hγ : 0 < γ) (hγw : γ ≤ w) {P Pstar : Partition V} (hP : UniformlyDense (cpm wt hwt) γ P)
    (hopt : IsOptimal (cpm wt hwt) γ Pstar) :
    (cpm wt hwt).quality γ Pstar - (cpm wt hwt).quality γ P ≤
      (1 - γ / w) * (1 / 2 * ∑ x ∈ P.parts.offDiag, (cpm wt hwt).edges x.1 x.2) := by
  sorry

/-- The bound for weighted graphs as printed, with the sum over all pairs of communities
(`eq:bound_weighted`). -/
theorem bound_weighted_printed {wt : Sym2 V → ℝ} {hwt : ∀ e, 0 ≤ wt e} {w : ℝ} (hw : ∀ e, wt e ≤ w)
    (hγ : 0 < γ) (hγw : γ ≤ w) {P Pstar : Partition V} (hP : UniformlyDense (cpm wt hwt) γ P)
    (hopt : IsOptimal (cpm wt hwt) γ Pstar) :
    (cpm wt hwt).quality γ Pstar - (cpm wt hwt).quality γ P ≤
      (1 - γ / w) * (1 / 2 * ∑ x ∈ P.parts ×ˢ P.parts, (cpm wt hwt).edges x.1 x.2) := by
  sorry

/-- **The bound for modularity** (`bound-modularity`) of an unweighted graph with `m` edges, for
`0 < γ ≤ 2m`. -/
theorem bound_modularity (H : SimpleGraph V) [DecidableRel H.Adj] (hγ : 0 < γ)
    (hγm : γ ≤ 2 * #H.edgeFinset) {P Pstar : Partition V}
    (hP : UniformlyDense (modularity (unweighted H).weight (unweighted H).weight_nonneg)
      (γ / (2 * #H.edgeFinset)) P)
    (hopt : IsOptimal (modularity (unweighted H).weight (unweighted H).weight_nonneg)
      (γ / (2 * #H.edgeFinset)) Pstar) :
    (modularity (unweighted H).weight (unweighted H).weight_nonneg).quality
        (γ / (2 * #H.edgeFinset)) Pstar -
      (modularity (unweighted H).weight (unweighted H).weight_nonneg).quality
        (γ / (2 * #H.edgeFinset)) P ≤
      (1 - γ / (2 * #H.edgeFinset)) * (1 / 2 * ∑ x ∈ P.parts.offDiag, (unweighted H).edges x.1 x.2) := by
  sorry

/-- **The trivial bound** (`trivial-bound`): no partition of an unweighted graph with `m` edges has a
quality above `(1 - γ) m`. -/
theorem trivial_bound (H : SimpleGraph V) [DecidableRel H.Adj] (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (P : Partition V) : (unweighted H).quality γ P ≤ (1 - γ) * #H.edgeFinset := by
  sorry

/-- **The bound against the trivial one** (`bound-missing-links`): the bound of Theorem 14 is the
trivial bound `(1 - γ) m` less `γ` times the number of missing links inside the communities. -/
theorem bound_missing_links (H : SimpleGraph V) [DecidableRel H.Adj] (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {P Pstar : Partition V} (hP : UniformlyDense (unweighted H) γ P)
    (hopt : IsOptimal (unweighted H) γ Pstar) :
    (unweighted H).quality γ Pstar ≤ (1 - γ) * #H.edgeFinset -
      γ * ∑ C ∈ P.parts, (((#C).choose 2 : ℕ) - (unweighted H).edges C C) := by
  sorry

/-- **The bound for asymptotically stable partitions** (`bound-stable`). -/
theorem bound_asymptoticallyStable (H : SimpleGraph V) [DecidableRel H.Adj] (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {P Pstar : Partition V} (hP : AsymptoticallyStable (unweighted H) γ P)
    (hopt : IsOptimal (unweighted H) γ Pstar) :
    (unweighted H).quality γ Pstar - (unweighted H).quality γ P ≤
      (1 - γ) * (1 / 2 * ∑ x ∈ P.parts.offDiag, (unweighted H).edges x.1 x.2) := by
  sorry

end Leiden

end
