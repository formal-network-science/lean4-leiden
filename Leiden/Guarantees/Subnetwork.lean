module

public import Leiden.Guarantees.EachIteration
public import Leiden.Notation.Induce
public import Leiden.Reachability.IntegerGains

/-! # Splitting a community with the Leiden algorithm (Section IV.A)

When the Leiden algorithm runs on the subnetwork of a community and finds subcommunities, splitting
the community does not decrease the quality (`split_community`), and it may leave it unchanged
(`split_tie`). In the subnetwork (`Graph.induce`) the nodes keep the sizes that they have in the
whole network, so that the two quality functions agree, as the paper's footnote asks. -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- Merging all the communities of a `γ`-separated partition does not increase the quality. -/
theorem Separated.setQuality_univ_le {P : Partition V} (h : Separated G γ P) :
    G.setQuality γ univ ≤ ∑ C ∈ P.parts, G.setQuality γ C := by
  -- merging communities one at a time never increases the quality
  have key : ∀ I ⊆ P.parts, G.setQuality γ (I.biUnion id) ≤ ∑ C ∈ I, G.setQuality γ C := by
    intro I
    induction I using Finset.induction_on with
    | empty => simp
    | insert C I hC ih =>
      intro hI
      obtain ⟨hCP, hIP⟩ := insert_subset_iff.1 hI
      have hne : ∀ D ∈ I, C ≠ D := fun D hD e => hC (e ▸ hD)
      have hdisj : ∀ D ∈ I, Disjoint C (id D) := fun D hD =>
        disjoint_of_ne P hCP (hIP hD) (hne D hD)
      rw [biUnion_insert, id, G.setQuality_union γ ((disjoint_biUnion_right _ _ _).2 hdisj),
        G.excess_biUnion_right γ (P.disjoint.subset (coe_subset.2 hIP)) hdisj, sum_insert hC]
      have h2 : ∑ D ∈ I, G.excess γ C (id D) ≤ 0 := sum_nonpos fun D hD => by
        rw [id, ← G.delta_part γ hCP (hIP hD) (hne D hD).symm]
        exact h C hCP D (hIP hD)
      linarith [ih hIP]
  have h2 := key _ Subset.rfl
  rwa [P.biUnion_parts] at h2

/-- A `γ`-separated partition is at least as good as the one into a single community. -/
theorem Separated.quality_le {P P₁ : Partition V} (h : Separated G γ P) (h₁ : #P₁.parts = 1) :
    G.quality γ P₁ ≤ G.quality γ P := by
  obtain ⟨C, hC⟩ := card_eq_one.1 h₁
  have hU : C = univ := by
    have := P₁.biUnion_parts
    rwa [hC, singleton_biUnion] at this
  rw [G.quality_eq_sum γ P₁, G.quality_eq_sum γ P, hC, sum_singleton, hU]
  exact h.setQuality_univ_le

/-- The partition obtained from `P` by splitting its community `C` into the communities of `Q`. -/
def splitCommunity (P : Partition V) (C : Finset V) (Q : Partition C) : Partition V :=
  partitionBy fun v => if h : v ∈ C then lift (Q.part ⟨v, h⟩) else P.part v

theorem parts_splitCommunity {P : Partition V} {C : Finset V} (hC : C ∈ P.parts)
    (Q : Partition C) : (splitCommunity P C Q).parts = P.parts.erase C ∪ Q.parts.image lift := by
  set f : V → Finset V := fun v => if h : v ∈ C then lift (Q.part ⟨v, h⟩) else P.part v
  have hin : ∀ {v} (h : v ∈ C), f v = lift (Q.part ⟨v, h⟩) := fun h => dite_eq_left h
  have hout : ∀ {v}, v ∉ C → f v = P.part v := fun h => dite_eq_right h
  -- `f v` is the community of `v`
  have key : ∀ v, ({u | f u = f v} : Finset V) = f v := by
    intro v
    ext u
    rw [mem_filter_univ]
    by_cases hv : v ∈ C <;> by_cases hu : u ∈ C
    · rw [hin hv, hin hu, map_inj]
      constructor
      · exact fun h => mem_map.2 ⟨⟨u, hu⟩, h ▸ mem_part_self' Q _, rfl⟩
      · intro h
        obtain ⟨w, hw, rfl⟩ := mem_map.1 h
        exact mem_part_iff.1 hw
    · rw [hin hv, hout hu]
      refine iff_of_false (fun h => hu ?_) fun h => hu ?_
      · obtain ⟨w, -, hw⟩ := mem_map.1 (h ▸ mem_part_self' P u)
        exact hw ▸ w.2
      · obtain ⟨w, -, hw⟩ := mem_map.1 h
        exact hw ▸ w.2
    · rw [hout hv, hin hu]
      refine iff_of_false (fun h => hv ?_) fun h => hv ?_
      · obtain ⟨w, -, hw⟩ := mem_map.1 (h ▸ mem_part_self' P v)
        exact hw ▸ w.2
      · exact part_eq hC hu ▸ mem_part_iff.1 h ▸ mem_part_self' P v
    · rw [hout hv, hout hu, mem_part_iff]
  ext A
  rw [show splitCommunity P C Q = partitionBy f from rfl, mem_parts_partitionBy, mem_union,
    mem_erase, mem_image]
  simp only [key]
  constructor
  · rintro ⟨v, rfl⟩
    by_cases hv : v ∈ C
    · exact Or.inr ⟨_, part_mem' Q ⟨v, hv⟩, (hin hv).symm⟩
    · rw [hout hv]
      exact Or.inl ⟨fun h => hv (h ▸ mem_part_self' P v), part_mem' P v⟩
  · rintro (⟨hA, hAP⟩ | ⟨B, hB, rfl⟩)
    · obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hAP
      have hvC : v ∉ C := fun h => hA (P.eq_of_mem_parts hAP hC hv h)
      exact ⟨v, by rw [hout hvC, part_eq hAP hv]⟩
    · obtain ⟨v, hv⟩ := Q.nonempty_of_mem_parts hB
      exact ⟨v, by rw [hin v.2, part_eq hB hv]⟩

/-- **Splitting a community into the subcommunities that the Leiden algorithm finds does not
decrease the quality** (`split-gain`): `Q` is the output of an iteration on the subnetwork of the
community `C` of `P`, from any partition. -/
theorem split_community (hγ : 0 < γ) {P : Partition V} {C : Finset V} (hC : C ∈ P.parts)
    {Q₀ Q : Partition C} (h : LeidenIteration γ (G.induce C) Q₀ Q) :
    G.quality γ P ≤ G.quality γ (splitCommunity P C Q) := by
  have h1 := (theorem4 hγ h).setQuality_univ_le
  simp only [Graph.setQuality_induce] at h1
  have h2 : lift (univ : Finset C) = C := by rw [lift, univ_eq_attach, attach_map_val]
  have h3 : Disjoint (P.parts.erase C) (Q.parts.image lift) := by
    rw [disjoint_left]
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hA'
    obtain ⟨v, hv⟩ := Q.nonempty_of_mem_parts hB
    exact (mem_erase.1 hA).1 (P.eq_of_mem_parts (mem_erase.1 hA).2 hC (mem_map_of_mem _ hv) v.2)
  rw [h2] at h1
  rw [G.quality_eq_sum γ P, G.quality_eq_sum γ, parts_splitCommunity hC, sum_union h3,
    sum_image fun A _ B _ e => map_injective _ e, ← sum_erase_add _ _ hC]
  linarith

/-- **The split may leave the quality unchanged** (`split-tie`): for two nodes joined by an edge and
`γ = 1`, the Leiden algorithm returns two communities, as good as one. The paper speaks of
modularity; the example is for the Constant Potts Model. -/
theorem split_tie [DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj] :
    LeidenIteration 1 (unweighted (⊤ : SimpleGraph (Fin 2))) ⊥ ⊥ ∧
      ∀ P : Partition (Fin 2), (unweighted (⊤ : SimpleGraph (Fin 2))).quality 1 P =
        (unweighted (⊤ : SimpleGraph (Fin 2))).quality 1 ⊥ := by
  have hg : (unweighted (⊤ : SimpleGraph (Fin 2))).HasIntGains 1 1 fun _ _ => 0 :=
    ⟨one_pos, fun u v h => by simp [unweighted, cpm, h]⟩
  have hq : ∀ P : Partition (Fin 2), (unweighted (⊤ : SimpleGraph (Fin 2))).quality 1 P =
      (unweighted (⊤ : SimpleGraph (Fin 2))).quality 1 ⊥ := fun P => by
    have h := Graph.HasIntGains.quality (g := fun _ _ => 0) hg P
    simp only [Finpartition.Search.blockSum, ite_self, sum_const_zero, Int.cast_zero, one_mul] at h
    exact sub_eq_zero.1 h
  have hn : NodeOptimal (unweighted (⊤ : SimpleGraph (Fin 2))) 1 ⊥ := fun v D _ => by
    rw [Graph.delta, hq, sub_self]
  obtain ⟨P, hP⟩ := exists_moveNodesFast (unweighted (⊤ : SimpleGraph (Fin 2))) 1 ⊥
  have hP' := hn.eq_of_moveNodesFast hP
  subst hP'
  exact ⟨.done hP (by rw [Finpartition.card_bot, card_univ]), hq⟩

end Leiden

end
