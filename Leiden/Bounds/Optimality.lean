module

public import Leiden.Guarantees.Asymptotic

/-! # Bounds on optimality (Appendix E)

The difference of quality of two partitions in terms of their intersection (Lemma 13,
`lemma13`), and the bound on the quality of an optimal partition that a uniformly `γ`-dense
partition gives (Theorem 14, `theorem14`), with its versions for weighted graphs and for
modularity, and one that holds for every resolution (`bound_gains`); and the least quality of a
uniformly `γ`-dense partition (`isLeast_quality_uniformlyDense`). The intersection `P₁ ⊓ P₂` is
Mathlib's infimum of partitions. -/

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
  rw [Finpartition.parts_inf, mem_erase, mem_image, bot_eq_empty, ne_empty_iff_nonempty]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨⟨C, D⟩, h, rfl⟩
    exact ⟨C, (mem_product.1 h).1, D, (mem_product.1 h).2, rfl⟩
  · rintro ⟨C, hC, D, hD, rfl⟩
    exact ⟨(C, D), mem_product.2 ⟨hC, hD⟩, rfl⟩

/-- **Two distinct communities of the intersection are not together in both partitions**
(`not-together`). -/
theorem not_together_both {P₁ P₂ : Partition V} {S R : Finset V} (hS : S ∈ (P₁ ⊓ P₂).parts)
    (hR : R ∈ (P₁ ⊓ P₂).parts) (hSR : S ≠ R) (h : Together P₁ S R) : ¬ Together P₂ S R := by
  intro h'
  obtain ⟨C, hC, hSC, hRC⟩ := h
  obtain ⟨D, hD, hSD, hRD⟩ := h'
  have key : ∀ A ∈ (P₁ ⊓ P₂).parts, A ⊆ C → A ⊆ D → A = C ∩ D := by
    intro A hA hAC hAD
    obtain ⟨⟨a, ha⟩, C', hC', D', hD', rfl⟩ := mem_parts_inf_iff.1 hA
    rw [P₁.eq_of_mem_parts hC' hC (mem_inter.1 ha).1 (hAC ha),
      P₂.eq_of_mem_parts hD' hD (mem_inter.1 ha).2 (hAD ha)]
  exact hSR ((key S hS hSC hSD).trans (key R hR hRC hRD).symm)

open Classical in
/-- The pairs of distinct communities of a refinement that are together in the partition, by the
community that contains them. -/
private theorem sum_together {R P : Partition V} (f : Finset V × Finset V → ℝ) :
    ∑ x ∈ R.parts ×ˢ R.parts with Together P x.1 x.2 ∧ x.1 ≠ x.2, f x =
      ∑ C ∈ P.parts, ∑ x ∈ (R.parts.filter (· ⊆ C)).offDiag, f x := by
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext ⟨S, T⟩
    rw [mem_filter, mem_product, mem_biUnion]
    simp only [mem_offDiag, mem_filter]
    constructor
    · rintro ⟨⟨hS, hT⟩, ⟨C, hC, hSC, hTC⟩, hST⟩
      exact ⟨C, hC, ⟨hS, hSC⟩, ⟨hT, hTC⟩, hST⟩
    · rintro ⟨C, hC, ⟨hS, hSC⟩, ⟨hT, hTC⟩, hST⟩
      exact ⟨⟨hS, hT⟩, ⟨C, hC, hSC, hTC⟩, hST⟩
  · intro C hC D hD hCD
    rw [Function.onFun, disjoint_left]
    rintro ⟨S, T⟩ hx hx'
    obtain ⟨hS, hSC⟩ := mem_filter.1 (mem_offDiag.1 hx).1
    obtain ⟨-, hSD⟩ := mem_filter.1 (mem_offDiag.1 hx').1
    obtain ⟨s, hs⟩ := R.nonempty_of_mem_parts hS
    exact hCD (P.eq_of_mem_parts hC hD (hSC hs) (hSD hs))

open Classical in
/-- **Lemma 13** (`lem:diff_partition`): the difference of quality of two partitions, by the pairs
of communities of their intersection that are together in one of them. -/
theorem lemma13 (G : Graph V) (γ : ℝ) (P₁ P₂ : Partition V) :
    G.quality γ P₂ - G.quality γ P₁ =
      1 / 2 * ∑ x ∈ (P₁ ⊓ P₂).parts ×ˢ (P₁ ⊓ P₂).parts with Together P₂ x.1 x.2 ∧ x.1 ≠ x.2,
        (G.edges x.1 x.2 - γ * (G.setSize x.1 * G.setSize x.2)) -
      1 / 2 * ∑ x ∈ (P₁ ⊓ P₂).parts ×ˢ (P₁ ⊓ P₂).parts with Together P₁ x.1 x.2 ∧ x.1 ≠ x.2,
        (G.edges x.1 x.2 - γ * (G.setSize x.1 * G.setSize x.2)) := by
  have key : ∀ P : Partition V, P₁ ⊓ P₂ ≤ P → G.quality γ P = G.quality γ (P₁ ⊓ P₂) +
      1 / 2 * ∑ x ∈ (P₁ ⊓ P₂).parts ×ˢ (P₁ ⊓ P₂).parts with Together P x.1 x.2 ∧ x.1 ≠ x.2,
        (G.edges x.1 x.2 - γ * (G.setSize x.1 * G.setSize x.2)) := fun P h => by
    rw [G.quality_eq_of_le γ h, sum_together]
    rfl
  rw [key P₂ inf_le_right, key P₁ inf_le_left]
  ring

private theorem excess_zero (G : Graph V) (S T : Finset V) : G.excess 0 S T = G.edges S T := by
  rw [Graph.excess, zero_mul, sub_zero]

private theorem edges_biUnion_right (G : Graph V) {S : Finset V} {I : Finset (Finset V)}
    (hI : (I : Set (Finset V)).PairwiseDisjoint id) (hS : ∀ A ∈ I, Disjoint S A) :
    G.edges S (I.biUnion id) = ∑ A ∈ I, G.edges S A := by
  simpa only [excess_zero, id] using G.excess_biUnion_right 0 (T := id) hI hS

private theorem edges_biUnion_left (G : Graph V) {S : Finset V} {I : Finset (Finset V)}
    (hI : (I : Set (Finset V)).PairwiseDisjoint id) (hS : ∀ A ∈ I, Disjoint A S) :
    G.edges (I.biUnion id) S = ∑ A ∈ I, G.edges A S := by
  simpa only [excess_zero, id] using G.excess_biUnion_left 0 (T := id) hI hS

omit [Fintype V] in
private theorem biUnion_erase {I : Finset (Finset V)}
    (hI : (I : Set (Finset V)).PairwiseDisjoint id) {A : Finset V} (hA : A ∈ I) :
    (I.erase A).biUnion id = I.biUnion id \ A := by
  ext v
  simp only [mem_biUnion, mem_erase, mem_sdiff, id]
  constructor
  · rintro ⟨B, ⟨hBA, hB⟩, hv⟩
    exact ⟨⟨B, hB, hv⟩, fun h => disjoint_left.1 (hI hB hA hBA) hv h⟩
  · rintro ⟨⟨B, hB, hv⟩, hvA⟩
    exact ⟨B, ⟨fun e => hvA (e ▸ hv), hB⟩, hv⟩

private theorem sum_offDiag {α : Type*} [DecidableEq α] (I : Finset α) (f : α → α → ℝ) :
    ∑ x ∈ I.offDiag, f x.1 x.2 = ∑ a ∈ I, ∑ b ∈ I.erase a, f a b :=
  sum_finset_product' _ _ _ fun x => by
    rw [mem_offDiag, mem_erase]
    tauto

/-- The edges between the communities of a partition: those that leave each community. -/
private theorem sum_edges_offDiag (G : Graph V) (P : Partition V) :
    ∑ x ∈ P.parts.offDiag, G.edges x.1 x.2 = ∑ C ∈ P.parts, G.edges C (univ \ C) := by
  rw [sum_offDiag P.parts G.edges]
  refine sum_congr rfl fun C hC => ?_
  rw [← edges_biUnion_right G (P.disjoint.subset (coe_subset.2 (erase_subset _ _)))
    fun D hD => disjoint_of_ne P hC (mem_erase.1 hD).2 (mem_erase.1 hD).1.symm,
    biUnion_erase P.disjoint hC, P.biUnion_parts]

/-- The communities of a refinement `R` in the community `C` of `P` have in total at most
`E(C, V - C)` edges with communities of `R` that are not together with them in `P`. -/
private theorem sum_edges_le (G : Graph V) {R P : Partition V} (h : R ≤ P) {C : Finset V}
    (hC : C ∈ P.parts) (J : Finset V → Finset (Finset V))
    (hJ : ∀ S ∈ R.parts, ∀ T ∈ J S, T ∈ R.parts ∧ ¬ Together P S T) :
    ∑ S ∈ R.parts with S ⊆ C, ∑ T ∈ J S, G.edges S T ≤ G.edges C (univ \ C) := by
  have hI : ((R.parts.filter (· ⊆ C) : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id :=
    R.disjoint.subset (coe_subset.2 (filter_subset _ _))
  conv_rhs => rw [← biUnion_filter_subset h hC]
  rw [edges_biUnion_left G hI fun S hS => by
    rw [biUnion_filter_subset h hC]
    exact disjoint_sdiff.mono_left (mem_filter.1 hS).2, biUnion_filter_subset h hC]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨hSR, hSC⟩ := mem_filter.1 hS
  have hT : ∀ T ∈ J S, T ⊆ univ \ C := by
    intro T hT v hv
    obtain ⟨hTR, hTS⟩ := hJ S hSR T hT
    refine mem_sdiff.2 ⟨mem_univ v, fun hvC => hTS ⟨C, hC, hSC, ?_⟩⟩
    exact (subset_iff_eq_part h hTR hC hv).2 (part_eq hC hvC)
  rw [← edges_biUnion_right G]
  · exact G.edges_mono_right (biUnion_subset.2 hT)
  · exact fun A hA B hB hAB =>
      R.disjoint (hJ S hSR A hA).1 (hJ S hSR B hB).1 hAB
  · exact fun T hT' => disjoint_sdiff.mono hSC (hT T hT')

/-- In a uniformly `γ`-dense partition, the pairs of communities of a refinement that are together
have in total a nonnegative excess. -/
private theorem sum_excess_nonneg {R P : Partition V} (h : R ≤ P) (hP : UniformlyDense G γ P)
    {C : Finset V} (hC : C ∈ P.parts) :
    0 ≤ ∑ x ∈ (R.parts.filter (· ⊆ C)).offDiag, G.excess γ x.1 x.2 := by
  have hI : ((R.parts.filter (· ⊆ C) : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id :=
    R.disjoint.subset (coe_subset.2 (filter_subset _ _))
  rw [sum_offDiag _ (G.excess γ)]
  refine sum_nonneg fun S hS => ?_
  have h1 := G.excess_biUnion_right γ (S := S) (T := id)
    (hI.subset (coe_subset.2 (erase_subset S _))) fun T hT =>
      hI (mem_coe.2 hS) (mem_coe.2 (mem_erase.1 hT).2) (mem_erase.1 hT).1.symm
  rw [biUnion_erase hI hS, biUnion_filter_subset h hC] at h1
  simp only [id] at h1
  rw [← h1]
  exact sub_nonneg.2 (uniformlyDense_iff.1 hP C hC S (mem_filter.1 hS).2)

/-- Dividing the communities of a uniformly `γ`-dense partition does not increase the quality. -/
theorem UniformlyDense.quality_le_of_le {R P : Partition V} (hP : UniformlyDense G γ P)
    (h : R ≤ P) : G.quality γ R ≤ G.quality γ P := by
  rw [G.quality_eq_of_le γ h]
  exact le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (sum_nonneg fun C hC => sum_excess_nonneg h hP hC))

/-- The partition into single nodes is uniformly `γ`-dense. -/
theorem uniformlyDense_bot : UniformlyDense G γ (⊥ : Partition V) := by
  refine uniformlyDense_iff.2 fun C hC S hS => ?_
  obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.1 hC
  rcases subset_singleton_iff.1 hS with rfl | rfl <;> simp [Graph.setSize]

/-- **The least quality of a uniformly `γ`-dense partition** is that of the partition into single
nodes, for every graph. For an unweighted graph and the Constant Potts Model it is `0`
(`quality_unweighted_bot`). The end of Appendix E asks for an a priori bound on this least
quality. -/
theorem isLeast_quality_uniformlyDense (G : Graph V) (γ : ℝ) :
    IsLeast {q | ∃ P : Partition V, UniformlyDense G γ P ∧ G.quality γ P = q} (G.quality γ ⊥) :=
  ⟨⟨⊥, uniformlyDense_bot, rfl⟩, by
    rintro _ ⟨P, hP, rfl⟩
    exact hP.quality_le_of_le bot_le⟩

/-- For an unweighted graph and the Constant Potts Model, the partition into single nodes has
quality `0`. -/
theorem quality_unweighted_bot (H : SimpleGraph V) [DecidableRel H.Adj] :
    (unweighted H).quality γ ⊥ = 0 := by
  rw [Graph.quality]
  refine sum_eq_zero fun C hC => ?_
  obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.1 hC
  have h : (unweighted H).edges {v} {v} = 0 := by
    refine sum_eq_zero fun e he => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := (mem_filter.1 he).2
    rw [mem_singleton.1 ha, mem_singleton.1 hb]
    simp [unweighted, cpm]
  rw [h]
  simp [Graph.setSize, unweighted, cpm]

/-- The argument of Theorem 14, for any graph `G` and factor `c ≥ 0`, with a graph `G'` on the same
nodes: when `E(u, v) - γ ‖u‖ ‖v‖ ≤ c E'(u, v)` for all pairs of distinct nodes, where `E'` counts
the edges of `G'`, the quality of any partition `Pstar` exceeds that of a uniformly `γ`-dense partition
`P` by at most `c` times the weight of the edges of `G'` between the communities of `P`. The proof
does not use that `Pstar` is optimal. -/
theorem bound_of_le {G' : Graph V} {c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ u v, u ≠ v → G.weight s(u, v) - γ * (G.size u * G.size v) ≤ c * G'.weight s(u, v))
    {P Pstar : Partition V} (hP : UniformlyDense G γ P) :
    G.quality γ Pstar - G.quality γ P ≤
      c * (1 / 2 * ∑ x ∈ P.parts.offDiag, G'.edges x.1 x.2) := by
  classical
  have hle : P ⊓ Pstar ≤ P := inf_le_left
  -- `E(S, R) - γ ‖S‖ ‖R‖ ≤ c E'(S, R)`
  have hSR : ∀ S R, Disjoint S R →
      G.edges S R - γ * (G.setSize S * G.setSize R) ≤ c * G'.edges S R := by
    intro S R hd
    have h1 := G.excess_eq_sum γ hd
    rw [Graph.excess] at h1
    rw [h1, G'.edges_eq_sum hd, mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [mul_sum]
    exact sum_le_sum fun v hv => hG u v fun e => disjoint_left.1 hd hu (e ▸ hv)
  -- the pairs together in `Pstar`
  have hstar : ∑ x ∈ (P ⊓ Pstar).parts ×ˢ (P ⊓ Pstar).parts with Together Pstar x.1 x.2 ∧ x.1 ≠ x.2,
      (G.edges x.1 x.2 - γ * (G.setSize x.1 * G.setSize x.2)) ≤
      c * ∑ x ∈ P.parts.offDiag, G'.edges x.1 x.2 := by
    refine (sum_le_sum fun x hx => hSR x.1 x.2 ?_).trans ?_
    · obtain ⟨h1, -, h2⟩ := mem_filter.1 hx
      exact disjoint_of_ne _ (mem_product.1 h1).1 (mem_product.1 h1).2 h2
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [sum_filter, sum_product, ← sum_parts_of_le hle, sum_edges_offDiag]
    refine sum_le_sum fun C hC => ?_
    refine le_of_eq_of_le (sum_congr rfl fun S _ => (sum_filter _ _).symm)
      (sum_edges_le G' hle hC _ fun S hS T hT => ?_)
    obtain ⟨hT, h1, h2⟩ := mem_filter.1 hT
    exact ⟨hT, fun h => not_together_both hS hT h2 h h1⟩
  -- the pairs together in `P`
  have hdense : 0 ≤ ∑ x ∈ (P ⊓ Pstar).parts ×ˢ (P ⊓ Pstar).parts with
      Together P x.1 x.2 ∧ x.1 ≠ x.2,
      (G.edges x.1 x.2 - γ * (G.setSize x.1 * G.setSize x.2)) := by
    have := sum_together (R := P ⊓ Pstar) (P := P) fun x =>
      G.edges x.1 x.2 - γ * (G.setSize x.1 * G.setSize x.2)
    exact this ▸ sum_nonneg fun C hC => sum_excess_nonneg hle hP hC
  have h13 := lemma13 G γ P Pstar
  linarith

/-- The bound in its general form: when `E(u, v) ≤ w ‖u‖ ‖v‖` for all pairs of distinct nodes, and
`0 ≤ γ ≤ w`, the quality of any partition `Pstar` exceeds that of a uniformly `γ`-dense partition
`P` by at most `1 - γ / w` times the weight of the edges between the communities of `P`. -/
theorem bound_general {w : ℝ} (hγ : 0 ≤ γ) (hw : 0 < w) (hγw : γ ≤ w)
    (hG : ∀ u v, u ≠ v → G.weight s(u, v) ≤ w * (G.size u * G.size v)) {P Pstar : Partition V}
    (hP : UniformlyDense G γ P) :
    G.quality γ Pstar - G.quality γ P ≤
      (1 - γ / w) * (1 / 2 * ∑ x ∈ P.parts.offDiag, G.edges x.1 x.2) := by
  refine bound_of_le (sub_nonneg.2 ((div_le_one hw).2 hγw)) (fun u v h => ?_) hP
  have h2 := mul_le_mul_of_nonneg_left (hG u v h) (div_nonneg hγ hw.le)
  rw [← mul_assoc, div_mul_cancel₀ _ hw.ne'] at h2
  linarith

/-- The graph of the gains of the pairs of nodes, `max(0, E(u, v) - γ ‖u‖ ‖v‖)`. -/
def Graph.gains (G : Graph V) (γ : ℝ) : Graph V where
  weight := Sym2.lift ⟨fun u v => max 0 (G.weight s(u, v) - γ * (G.size u * G.size v)),
    fun u v => by dsimp only; rw [Sym2.eq_swap, mul_comm (G.size u)]⟩
  size _ := 1
  weight_nonneg e := by induction e with | _ u v => exact le_max_left _ _
  size_nonneg _ := zero_le_one
  size_pos_of_edge _ _ _ _ := one_pos

/-- **A bound for every resolution**: the quality of any partition exceeds that of a uniformly
`γ`-dense partition `P` by at most the sum of `max(0, E(u, v) - γ ‖u‖ ‖v‖)` over the pairs of nodes
in different communities of `P`. For an unweighted graph and `γ ≤ 1` this is the bound of
Theorem 14; for a weighted graph it is at most that of `bound_weighted`. It holds for every `γ`, by
the argument of Theorem 14. -/
theorem bound_gains {P : Partition V} (hP : UniformlyDense G γ P) (Q : Partition V) :
    G.quality γ Q - G.quality γ P ≤
      1 / 2 * ∑ x ∈ P.parts.offDiag, ∑ u ∈ x.1, ∑ v ∈ x.2,
        max 0 (G.weight s(u, v) - γ * (G.size u * G.size v)) := by
  have h := bound_of_le (G' := G.gains γ) (Pstar := Q) zero_le_one
    (fun u v _ => by rw [one_mul]; exact le_max_right _ _) hP
  rw [one_mul] at h
  refine h.trans_eq (congrArg _ (sum_congr rfl fun x hx => ?_))
  obtain ⟨hC, hD, hCD⟩ := mem_offDiag.1 hx
  rw [Graph.edges_eq_sum _ (disjoint_of_ne _ hC hD hCD)]
  rfl

omit [Fintype V] [DecidableEq V] in
private theorem weight_unweighted_le (H : SimpleGraph V) [DecidableRel H.Adj] (e : Sym2 V) :
    (unweighted H).weight e ≤ 1 := by
  change (if e ∈ H.edgeSet then (1 : ℝ) else 0) ≤ 1
  split_ifs <;> norm_num

/-- **Theorem 14** (`thm:bound_external_edges`): in an unweighted graph, for `0 < γ ≤ 1`, the
quality of an optimal partition exceeds that of a uniformly `γ`-dense partition by at most `1 - γ`
times the number of edges between its communities. The paper does not state the hypothesis `γ ≤ 1`,
without which the bound fails (`bound_fails`). -/
theorem theorem14 (H : SimpleGraph V) [DecidableRel H.Adj] (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {P Pstar : Partition V} (hP : UniformlyDense (unweighted H) γ P)
    (_hopt : IsOptimal (unweighted H) γ Pstar) :
    (unweighted H).quality γ Pstar - (unweighted H).quality γ P ≤
      (1 - γ) * (1 / 2 * ∑ x ∈ P.parts.offDiag, (unweighted H).edges x.1 x.2) := by
  have := bound_general (Pstar := Pstar) hγ.le one_pos hγ1 (fun u v _ => by
    simpa [unweighted, cpm] using weight_unweighted_le H s(u, v)) hP
  rwa [div_one] at this

/-- **The bound fails for `γ > 1`** (`bound-fails`): one edge, `γ = 2`, and the partition into
single nodes, which is optimal. -/
theorem bound_fails : ∃ P : Partition (Fin 2),
    UniformlyDense (unweighted (⊤ : SimpleGraph (Fin 2))) 2 P ∧
    IsOptimal (unweighted (⊤ : SimpleGraph (Fin 2))) 2 P ∧
    ¬ (unweighted (⊤ : SimpleGraph (Fin 2))).quality 2 P -
        (unweighted (⊤ : SimpleGraph (Fin 2))).quality 2 P ≤
      (1 - 2) * (1 / 2 * ∑ x ∈ P.parts.offDiag,
        (unweighted (⊤ : SimpleGraph (Fin 2))).edges x.1 x.2) := by
  set G := unweighted (⊤ : SimpleGraph (Fin 2)) with hGdef
  have hsize : ∀ v, G.size v = 1 := fun _ => rfl
  have hopt : IsOptimal G 2 (⊥ : Partition (Fin 2)) := by
    intro Q
    rw [G.quality_eq_of_le 2 (bot_le : ⊥ ≤ Q)]
    have : ∑ C ∈ Q.parts, ∑ x ∈ ((⊥ : Partition (Fin 2)).parts.filter (· ⊆ C)).offDiag,
        G.excess 2 x.1 x.2 ≤ 0 := by
      refine sum_nonpos fun C _ => sum_nonpos ?_
      rintro ⟨A, B⟩ hx
      obtain ⟨hA, hB, hAB⟩ := mem_offDiag.1 hx
      obtain ⟨a, -, rfl⟩ := Finpartition.mem_bot_iff.1 (mem_filter.1 hA).1
      obtain ⟨b, -, rfl⟩ := Finpartition.mem_bot_iff.1 (mem_filter.1 hB).1
      have h1 := weight_unweighted_le (⊤ : SimpleGraph (Fin 2)) s(a, b)
      rw [Graph.excess, G.edges_singleton_singleton fun e =>
          hAB (congrArg (fun x => ({x} : Finset (Fin 2))) e), G.setSize_singleton,
        G.setSize_singleton, hsize, hsize]
      linarith
    linarith
  refine ⟨⊥, hopt.subsetOptimal.uniformlyDense, hopt, ?_⟩
  have h01 : G.edges {0} {1} = 1 := by
    rw [G.edges_singleton_singleton (by decide)]
    simp [hGdef, unweighted, cpm]
  have hpos : 0 < ∑ x ∈ (⊥ : Partition (Fin 2)).parts.offDiag, G.edges x.1 x.2 := by
    refine sum_pos' (fun x _ => G.edges_nonneg _ _) ⟨({0}, {1}), ?_, by rw [h01]; exact one_pos⟩
    exact mem_offDiag.2 ⟨Finpartition.mem_bot_iff.2 ⟨0, mem_univ _, rfl⟩,
      Finpartition.mem_bot_iff.2 ⟨1, mem_univ _, rfl⟩, by decide⟩
  rw [sub_self, not_le]
  linarith

/-- **The bound for weighted graphs** (`eq:bound_weighted`), with an upper bound `w` of the edge
weights, such as their maximum. The sum is over pairs of distinct communities, a condition that the
paper's formula omits. -/
theorem bound_weighted {wt : Sym2 V → ℝ} {hwt : ∀ e, 0 ≤ wt e} {w : ℝ} (hw : ∀ e, wt e ≤ w)
    (hγ : 0 < γ) (hγw : γ ≤ w) {P Pstar : Partition V} (hP : UniformlyDense (cpm wt hwt) γ P)
    (_hopt : IsOptimal (cpm wt hwt) γ Pstar) :
    (cpm wt hwt).quality γ Pstar - (cpm wt hwt).quality γ P ≤
      (1 - γ / w) * (1 / 2 * ∑ x ∈ P.parts.offDiag, (cpm wt hwt).edges x.1 x.2) := by
  exact bound_general hγ.le (hγ.trans_le hγw) hγw (fun u v _ => by
    simpa [cpm] using hw s(u, v)) hP

/-- The bound for weighted graphs as printed, with the sum over all pairs of communities
(`eq:bound_weighted`). -/
theorem bound_weighted_printed {wt : Sym2 V → ℝ} {hwt : ∀ e, 0 ≤ wt e} {w : ℝ} (hw : ∀ e, wt e ≤ w)
    (hγ : 0 < γ) (hγw : γ ≤ w) {P Pstar : Partition V} (hP : UniformlyDense (cpm wt hwt) γ P)
    (hopt : IsOptimal (cpm wt hwt) γ Pstar) :
    (cpm wt hwt).quality γ Pstar - (cpm wt hwt).quality γ P ≤
      (1 - γ / w) * (1 / 2 * ∑ x ∈ P.parts ×ˢ P.parts, (cpm wt hwt).edges x.1 x.2) := by
  refine (bound_weighted hw hγ hγw hP hopt).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (sub_nonneg.2 ((div_le_one (hγ.trans_le hγw)).2 hγw)))
  exact sum_le_sum_of_subset_of_nonneg
    (fun x hx => mem_product.2 ⟨(mem_offDiag.1 hx).1, (mem_offDiag.1 hx).2.1⟩)
    fun x _ _ => Graph.edges_nonneg _ _ _

/-- **The bound for modularity** (`bound-modularity`) of an unweighted graph with `m` edges, for
`0 < γ ≤ 2m`. -/
theorem bound_modularity (H : SimpleGraph V) [DecidableRel H.Adj] (hγ : 0 < γ)
    (hγm : γ ≤ 2 * #H.edgeFinset) {P Pstar : Partition V}
    (hP : UniformlyDense (modularity (unweighted H).weight (unweighted H).weight_nonneg)
      (γ / (2 * #H.edgeFinset)) P)
    (_hopt : IsOptimal (modularity (unweighted H).weight (unweighted H).weight_nonneg)
      (γ / (2 * #H.edgeFinset)) Pstar) :
    (modularity (unweighted H).weight (unweighted H).weight_nonneg).quality
        (γ / (2 * #H.edgeFinset)) Pstar -
      (modularity (unweighted H).weight (unweighted H).weight_nonneg).quality
        (γ / (2 * #H.edgeFinset)) P ≤
      (1 - γ / (2 * #H.edgeFinset)) *
        (1 / 2 * ∑ x ∈ P.parts.offDiag, (unweighted H).edges x.1 x.2) := by
  have hm : (0 : ℝ) < 2 * #H.edgeFinset := hγ.trans_le hγm
  have hG : ∀ u v, u ≠ v →
      (modularity (unweighted H).weight (unweighted H).weight_nonneg).weight s(u, v) ≤
        1 * ((modularity (unweighted H).weight (unweighted H).weight_nonneg).size u *
          (modularity (unweighted H).weight (unweighted H).weight_nonneg).size v) := by
    intro u v _
    have hdeg : ∀ a b, (unweighted H).weight s(a, b) ≤
        (modularity (unweighted H).weight (unweighted H).weight_nonneg).size a := fun a b =>
      (single_le_sum (f := fun x => (unweighted H).weight s(a, x))
        (fun x _ => (unweighted H).weight_nonneg _) (mem_univ b)).trans
        (le_add_of_nonneg_right ((unweighted H).weight_nonneg _))
    have h1 := hdeg u v
    have h2 := hdeg v u
    rw [Sym2.eq_swap] at h2
    change (unweighted H).weight s(u, v) ≤ _
    have h3 : (unweighted H).weight s(u, v) = 0 ∨ (unweighted H).weight s(u, v) = 1 := by
      change (if s(u, v) ∈ H.edgeSet then (1 : ℝ) else 0) = 0 ∨
        (if s(u, v) ∈ H.edgeSet then (1 : ℝ) else 0) = 1
      split_ifs <;> simp
    rw [one_mul]
    rcases h3 with h | h
    · rw [h]
      exact mul_nonneg (Graph.size_nonneg _ _) (Graph.size_nonneg _ _)
    · rw [h] at h1 h2 ⊢
      exact one_le_mul_of_one_le_of_one_le h1 h2
  have := bound_general (Pstar := Pstar) (div_nonneg hγ.le hm.le) one_pos
    ((div_le_one hm).2 hγm) hG hP
  rw [div_one] at this
  exact this

/-- `m = ∑_C E(C, C) + 1/2 ∑_{C ≠ D} E(C, D)` for an unweighted graph. -/
private theorem card_edgeFinset_eq (H : SimpleGraph V) [DecidableRel H.Adj] (P : Partition V) :
    (#H.edgeFinset : ℝ) = ∑ C ∈ P.parts, (unweighted H).edges C C +
      1 / 2 * ∑ x ∈ P.parts.offDiag, (unweighted H).edges x.1 x.2 := by
  have h1 : (unweighted H).edges univ univ = #H.edgeFinset := by
    rw [Graph.edges, filter_true_of_mem]
    · change ∑ e : Sym2 V, (if e ∈ H.edgeSet then (1 : ℝ) else 0) = _
      rw [sum_boole]
      congr 2
      ext e
      simp
    · rintro ⟨u, v⟩ -
      exact ⟨u, mem_univ u, v, mem_univ v, rfl⟩
  have h2 := (unweighted H).setQuality_biUnion 0 P.disjoint
  rw [P.biUnion_parts] at h2
  simp only [Graph.setQuality, zero_mul, sub_zero, excess_zero] at h2
  rw [← h1, h2]

/-- An unweighted graph has at most `n_C (n_C - 1) / 2` edges in a set of `n_C` nodes. -/
private theorem edges_self_le (H : SimpleGraph V) [DecidableRel H.Adj] (C : Finset V) :
    (unweighted H).edges C C ≤ ((#C).choose 2 : ℕ) := by
  have h1 := two_mul_edges_self (unweighted H) C
  have h2 : ∀ v ∈ C, (∑ u ∈ C, (unweighted H).weight s(v, u)) + (unweighted H).weight s(v, v) ≤
      #C - 1 := by
    intro v hv
    have h3 : (unweighted H).weight s(v, v) = 0 := by simp [unweighted, cpm]
    rw [h3, add_zero, ← add_sum_erase _ _ hv, h3, zero_add]
    refine (sum_le_sum fun u _ => weight_unweighted_le H s(v, u)).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hv,
      Nat.cast_pred (card_pos.2 ⟨v, hv⟩)]
  have h3 := sum_le_sum h2
  rw [← h1, sum_const, nsmul_eq_mul] at h3
  rw [Nat.cast_choose_two]
  linarith

/-- **The trivial bound** (`trivial-bound`): no partition of an unweighted graph with `m` edges has
a quality above `(1 - γ) m`. -/
theorem trivial_bound (H : SimpleGraph V) [DecidableRel H.Adj] (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (P : Partition V) : (unweighted H).quality γ P ≤ (1 - γ) * #H.edgeFinset := by
  have h1 : (unweighted H).quality γ P ≤ (1 - γ) * ∑ C ∈ P.parts, (unweighted H).edges C C := by
    rw [unweighted, quality_cpm, mul_sum]
    refine sum_le_sum fun C _ => ?_
    have := mul_le_mul_of_nonneg_left (edges_self_le H C) hγ.le
    rw [unweighted] at this
    linarith
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hγ1))
  rw [card_edgeFinset_eq H P]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (sum_nonneg fun x _ => Graph.edges_nonneg _ _ _))

/-- **The bound against the trivial one** (`bound-missing-links`): for every partition, its quality
plus the difference that Theorem 14 allows is the trivial bound `(1 - γ) m` less `γ` times the
number of missing links inside the communities. -/
theorem bound_eq_missing_links (H : SimpleGraph V) [DecidableRel H.Adj] (γ : ℝ) (P : Partition V) :
    (unweighted H).quality γ P +
        (1 - γ) * (1 / 2 * ∑ x ∈ P.parts.offDiag, (unweighted H).edges x.1 x.2) =
      (1 - γ) * #H.edgeFinset -
        γ * ∑ C ∈ P.parts, (((#C).choose 2 : ℕ) - (unweighted H).edges C C) := by
  have h2 : (unweighted H).quality γ P = ∑ C ∈ P.parts, (unweighted H).edges C C -
      γ * ∑ C ∈ P.parts, (((#C).choose 2 : ℕ) : ℝ) := by
    rw [unweighted, quality_cpm, sum_sub_distrib, mul_sum]
  rw [sum_sub_distrib, card_edgeFinset_eq H P, h2]
  ring

/-- The bound of Theorem 14 in terms of the missing links (`bound-missing-links`). -/
theorem bound_missing_links (H : SimpleGraph V) [DecidableRel H.Adj] (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {P Pstar : Partition V} (hP : UniformlyDense (unweighted H) γ P)
    (hopt : IsOptimal (unweighted H) γ Pstar) :
    (unweighted H).quality γ Pstar ≤ (1 - γ) * #H.edgeFinset -
      γ * ∑ C ∈ P.parts, (((#C).choose 2 : ℕ) - (unweighted H).edges C C) := by
  rw [← bound_eq_missing_links]
  exact sub_le_iff_le_add'.1 (theorem14 H hγ hγ1 hP hopt)

/-- **The bound for asymptotically stable partitions** (`bound-stable`). -/
theorem bound_asymptoticallyStable (H : SimpleGraph V) [DecidableRel H.Adj] (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) {P Pstar : Partition V} (hP : AsymptoticallyStable (unweighted H) γ P)
    (hopt : IsOptimal (unweighted H) γ Pstar) :
    (unweighted H).quality γ Pstar - (unweighted H).quality γ P ≤
      (1 - γ) * (1 / 2 * ∑ x ∈ P.parts.offDiag, (unweighted H).edges x.1 x.2) := by
  exact theorem14 H hγ hγ1 (corollary12 hP) hopt

end Leiden

end
