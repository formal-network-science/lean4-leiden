module

public import Leiden.Defs
public import Mathlib.Data.Finset.Sym
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Edges between sets of nodes, and the sizes of sets

`G.edges C D` is the paper's `E(C, D)` and `G.setSize C` its `‖C‖`. For disjoint sets the first is a
sum over pairs of nodes (`edges_eq_sum`), and both are additive. `G.excess γ S T` is
`E(S, T) - γ ‖S‖ ‖T‖`, the quality gained by merging the disjoint sets `S` and `T`
(`setQuality_union`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] (G : Graph V) (γ : ℝ)

theorem exists_mem_sym2_eq {V : Type*} {A B : Finset V} {a b : V} :
    (∃ u ∈ A, ∃ v ∈ B, s(u, v) = s(a, b)) ↔ (a ∈ A ∧ b ∈ B) ∨ (b ∈ A ∧ a ∈ B) := by
  constructor
  · rintro ⟨u, hu, v, hv, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨a, h1, b, h2, rfl⟩
    · exact ⟨b, h1, a, h2, Sym2.eq_swap⟩

namespace Graph

theorem edges_nonneg (C D : Finset V) : 0 ≤ G.edges C D :=
  sum_nonneg fun e _ => G.weight_nonneg e

theorem edges_comm (C D : Finset V) : G.edges C D = G.edges D C := by
  unfold edges
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨u, hu, v, hv, rfl⟩ <;> exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

/-- The edges between two disjoint sets, as a sum over the pairs of their nodes. -/
theorem edges_eq_sum {C D : Finset V} (h : Disjoint C D) :
    G.edges C D = ∑ u ∈ C, ∑ v ∈ D, G.weight s(u, v) := by
  rw [← sum_product', edges]
  symm
  refine sum_nbij (fun p => s(p.1, p.2)) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨u, v⟩ hp
    simp only [mem_product] at hp
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨u, hp.1, v, hp.2, rfl⟩
  · rintro ⟨u, v⟩ hp ⟨u', v'⟩ hp' he
    simp only [coe_product, Set.mem_prod, mem_coe] at hp hp'
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · simp only at h1 h2
      exact absurd (h1 ▸ hp.1) (disjoint_right.1 h hp'.2)
  · intro e he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
    obtain ⟨u, hu, v, hv, rfl⟩ := he
    exact ⟨(u, v), by simp [hu, hv], rfl⟩

@[simp] theorem edges_empty_left (D : Finset V) : G.edges ∅ D = 0 := by simp [edges]

@[simp] theorem edges_empty_right (C : Finset V) : G.edges C ∅ = 0 := by simp [edges]

theorem edges_union_left {S T D : Finset V} (hST : Disjoint S T) (hD : Disjoint (S ∪ T) D) :
    G.edges (S ∪ T) D = G.edges S D + G.edges T D := by
  rw [disjoint_union_left] at hD
  rw [edges_eq_sum G (disjoint_union_left.2 hD), edges_eq_sum G hD.1, edges_eq_sum G hD.2,
    sum_union hST]

theorem edges_union_right {S T D : Finset V} (hST : Disjoint S T) (hD : Disjoint D (S ∪ T)) :
    G.edges D (S ∪ T) = G.edges D S + G.edges D T := by
  rw [edges_comm, edges_union_left G hST hD.symm, edges_comm G S, edges_comm G T]

/-- The edges inside the union of two disjoint sets: those inside each, and those between them. -/
theorem edges_union_self {S T : Finset V} (h : Disjoint S T) :
    G.edges (S ∪ T) (S ∪ T) = G.edges S S + G.edges T T + G.edges S T := by
  have key : ∀ e : Sym2 V, (if ∃ u ∈ S ∪ T, ∃ v ∈ S ∪ T, s(u, v) = e then G.weight e else 0) =
      (if ∃ u ∈ S, ∃ v ∈ S, s(u, v) = e then G.weight e else 0) +
      (if ∃ u ∈ T, ∃ v ∈ T, s(u, v) = e then G.weight e else 0) +
      (if ∃ u ∈ S, ∃ v ∈ T, s(u, v) = e then G.weight e else 0) := by
    intro e
    induction e with | _ a b
    have hd : ∀ x, x ∈ S → x ∉ T := fun x hx => disjoint_left.1 h hx
    simp only [exists_mem_sym2_eq]
    simp only [mem_union]
    by_cases haS : a ∈ S <;> by_cases haT : a ∈ T <;> by_cases hbS : b ∈ S <;>
      by_cases hbT : b ∈ T <;> simp_all
  simp only [edges, sum_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun e _ => key e

theorem edges_singleton_self (v : V) : G.edges {v} {v} = G.weight s(v, v) := by
  simp [edges, sum_filter]

theorem edges_singleton_singleton {u v : V} (h : u ≠ v) : G.edges {u} {v} = G.weight s(u, v) := by
  rw [edges_eq_sum G (by simpa using h)]
  simp

theorem edges_singleton_left {v : V} {D : Finset V} (h : v ∉ D) :
    G.edges {v} D = ∑ u ∈ D, G.weight s(v, u) := by
  rw [edges_eq_sum G (by simpa using h)]
  simp

theorem edges_mono_right {C D D' : Finset V} (h : D ⊆ D') : G.edges C D ≤ G.edges C D' := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => G.weight_nonneg e
  intro e
  simp only [mem_filter, mem_univ, true_and]
  rintro ⟨u, hu, v, hv, he⟩
  exact ⟨u, hu, v, h hv, he⟩

omit [Fintype V] [DecidableEq V] in
@[simp] theorem setSize_empty : G.setSize ∅ = 0 := by simp [setSize]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem setSize_singleton (v : V) : G.setSize {v} = G.size v := by simp [setSize]

omit [Fintype V] [DecidableEq V] in
theorem setSize_nonneg (C : Finset V) : 0 ≤ G.setSize C := sum_nonneg fun v _ => G.size_nonneg v

omit [Fintype V] in
theorem setSize_union {S T : Finset V} (h : Disjoint S T) :
    G.setSize (S ∪ T) = G.setSize S + G.setSize T := sum_union h

omit [Fintype V] in
theorem setSize_sdiff {S C : Finset V} (h : S ⊆ C) :
    G.setSize (C \ S) = G.setSize C - G.setSize S := by
  rw [eq_sub_iff_add_eq', ← setSize_union G disjoint_sdiff, union_sdiff_of_subset h]

/-- `E(S, T) - γ ‖S‖ ‖T‖`. -/
def excess (S T : Finset V) : ℝ := G.edges S T - γ * (G.setSize S * G.setSize T)

theorem excess_comm (S T : Finset V) : G.excess γ S T = G.excess γ T S := by
  rw [excess, excess, edges_comm, mul_comm (G.setSize S)]

@[simp] theorem excess_empty_left (T : Finset V) : G.excess γ ∅ T = 0 := by simp [excess]

@[simp] theorem excess_empty_right (S : Finset V) : G.excess γ S ∅ = 0 := by simp [excess]

theorem excess_union_left {S T D : Finset V} (hST : Disjoint S T) (hD : Disjoint (S ∪ T) D) :
    G.excess γ (S ∪ T) D = G.excess γ S D + G.excess γ T D := by
  rw [excess, excess, excess, edges_union_left G hST hD, setSize_union G hST]
  ring

theorem excess_union_right {S T D : Finset V} (hST : Disjoint S T) (hD : Disjoint D (S ∪ T)) :
    G.excess γ D (S ∪ T) = G.excess γ D S + G.excess γ D T := by
  rw [excess_comm, excess_union_left G γ hST hD.symm, excess_comm G γ S, excess_comm G γ T]

theorem excess_eq_sum {S T : Finset V} (h : Disjoint S T) :
    G.excess γ S T = ∑ u ∈ S, ∑ v ∈ T, (G.weight s(u, v) - γ * (G.size u * G.size v)) := by
  rw [excess, edges_eq_sum G h, setSize, setSize, sum_mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by rw [mul_sum, ← sum_sub_distrib]

/-- The excess of a disjoint union of sets. -/
theorem excess_biUnion_right {ι : Type*} [DecidableEq ι] {S : Finset V} {I : Finset ι}
    {T : ι → Finset V} (hT : (I : Set ι).PairwiseDisjoint T) (hS : ∀ i ∈ I, Disjoint S (T i)) :
    G.excess γ S (I.biUnion T) = ∑ i ∈ I, G.excess γ S (T i) := by
  have h : Disjoint S (I.biUnion T) := (disjoint_biUnion_right _ _ _).2 hS
  rw [excess_eq_sum G γ h, sum_comm, sum_biUnion hT]
  refine sum_congr rfl fun i hi => ?_
  rw [excess_eq_sum G γ (hS i hi), sum_comm]

theorem excess_biUnion_left {ι : Type*} [DecidableEq ι] {S : Finset V} {I : Finset ι}
    {T : ι → Finset V} (hT : (I : Set ι).PairwiseDisjoint T) (hS : ∀ i ∈ I, Disjoint (T i) S) :
    G.excess γ (I.biUnion T) S = ∑ i ∈ I, G.excess γ (T i) S := by
  rw [excess_comm, excess_biUnion_right G γ hT fun i hi => (hS i hi).symm]
  exact sum_congr rfl fun i _ => excess_comm G γ _ _

/-- The contribution `E(C, C) - γ ‖C‖ (‖C‖ - 1) / 2` of a community to the quality. -/
def setQuality (C : Finset V) : ℝ := G.edges C C - γ * (G.setSize C * (G.setSize C - 1) / 2)

theorem quality_eq_sum (P : Partition V) : G.quality γ P = ∑ C ∈ P.parts, G.setQuality γ C := rfl

@[simp] theorem setQuality_empty : G.setQuality γ ∅ = 0 := by simp [setQuality]

theorem setQuality_union {S T : Finset V} (h : Disjoint S T) :
    G.setQuality γ (S ∪ T) = G.setQuality γ S + G.setQuality γ T + G.excess γ S T := by
  rw [setQuality, setQuality, setQuality, excess, edges_union_self G h, setSize_union G h]
  ring

theorem setQuality_sdiff {S C : Finset V} (h : S ⊆ C) :
    G.setQuality γ C = G.setQuality γ S + G.setQuality γ (C \ S) + G.excess γ S (C \ S) := by
  rw [← setQuality_union G γ disjoint_sdiff, union_sdiff_of_subset h]

/-- `S` is well connected within `C` when its excess with the rest of `C` is nonnegative. -/
theorem wellConnected_iff {S C : Finset V} (h : S ⊆ C) :
    G.WellConnected γ C S ↔ 0 ≤ G.excess γ S (C \ S) := by
  rw [WellConnected, excess, setSize_sdiff G h, sub_nonneg]

end Graph

end Leiden

end
