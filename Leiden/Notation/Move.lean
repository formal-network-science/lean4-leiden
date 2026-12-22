module

public import Leiden.Notation.Edges

/-! # Moving a set of nodes

The communities of `move P S D` (`mem_parts_move`), and the change `ΔH_P(S ↦ D)` of the quality when
a part `S` of a community `C` moves to another community or to the empty community `D`: `[E(S, D) -
γ ‖S‖ ‖D‖] - [E(S, C - S) - γ ‖S‖ ‖C - S‖]` (`Graph.delta_eq`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem Partition.ext_parts {P Q : Partition V} (h : ∀ A, A ∈ P.parts ↔ A ∈ Q.parts) : P = Q :=
  Finpartition.ext (Finset.ext h)

theorem mem_part_iff {P : Partition V} {u v : V} : u ∈ P.part v ↔ P.part u = P.part v :=
  P.mem_part_iff_part_eq_part (mem_univ u) (mem_univ v)

theorem part_mem' (P : Partition V) (v : V) : P.part v ∈ P.parts := P.part_mem.2 (mem_univ v)

theorem mem_part_self' (P : Partition V) (v : V) : v ∈ P.part v := P.mem_part_self.2 (mem_univ v)

theorem part_eq {P : Partition V} {C : Finset V} {v : V} (hC : C ∈ P.parts) (h : v ∈ C) :
    P.part v = C := P.part_eq_of_mem hC h

theorem disjoint_of_ne (P : Partition V) {C D : Finset V} (hC : C ∈ P.parts) (hD : D ∈ P.parts)
    (h : C ≠ D) : Disjoint C D := P.disjoint hC hD h

/-- Two partitions are equal when each community of the first is a community of the second. -/
theorem eq_of_parts_subset {P Q : Partition V} (h : P.parts ⊆ Q.parts) : P = Q := by
  refine Partition.ext_parts fun A => ⟨fun hA => h hA, fun hA => ?_⟩
  obtain ⟨v, hv⟩ := Q.nonempty_of_mem_parts hA
  obtain ⟨B, hB, hvB⟩ := P.exists_mem (mem_univ v)
  exact Q.eq_of_mem_parts hA (h hB) hv hvB ▸ hB

theorem mem_parts_move {P : Partition V} {S D : Finset V} (h : (S ∪ D).Nonempty) {A : Finset V} :
    A ∈ (move P S D).parts ↔
      A = S ∪ D ∨ ∃ B ∈ P.parts, ¬ B ⊆ S ∪ D ∧ B \ (S ∪ D) = A := by
  rw [move, dite_eq_right h.ne_empty]
  simp only [Finpartition.extend, mem_insert, Finpartition.mem_avoid]

theorem move_empty_empty (P : Partition V) : move P ∅ ∅ = P := by simp [move]

/-- Moving a part of a community to this community changes nothing. -/
theorem move_self {P : Partition V} {C S : Finset V} (hC : C ∈ P.parts) (hS : S ⊆ C) :
    move P S C = P := by
  have hSC : S ∪ C = C := union_eq_right.2 hS
  refine eq_of_parts_subset fun A hA => ?_
  rw [mem_parts_move (by rw [hSC]; exact P.nonempty_of_mem_parts hC), hSC] at hA
  rcases hA with rfl | ⟨B, hB, hBC, rfl⟩
  · exact hC
  · rwa [sdiff_eq_self_of_disjoint (disjoint_of_ne P hB hC fun e => hBC e.subset)]

theorem move_empty_left {P : Partition V} {D : Finset V} (hD : D ∈ insert ∅ P.parts) :
    move P ∅ D = P := by
  rcases mem_insert.1 hD with rfl | hD
  · exact move_empty_empty P
  · exact move_self hD (empty_subset _)

/-- The communities after moving a nonempty part `S` of `C` to another community `D`, or to `∅`. -/
theorem parts_move {P : Partition V} {C S D : Finset V} (hC : C ∈ P.parts) (hS : S ⊆ C)
    (hS' : S.Nonempty) (hD : D ∈ insert ∅ P.parts) (hDC : D ≠ C) :
    (move P S D).parts =
      insert (S ∪ D) (((P.parts.erase C).erase D) ∪ ({C \ S} : Finset (Finset V)).erase ∅) := by
  have hdisj : ∀ B ∈ P.parts, B ≠ D → Disjoint B D := fun B hB h => by
    rcases mem_insert.1 hD with rfl | hD
    · exact disjoint_empty_right _
    · exact disjoint_of_ne P hB hD h
  ext A
  rw [mem_parts_move (hS'.mono subset_union_left)]
  simp only [mem_insert, mem_union, mem_erase, mem_singleton]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨B, hB, hBS, rfl⟩
    by_cases hBC : B = C
    · subst hBC
      right
      have h1 : B \ (S ∪ D) = B \ S := by
        rw [← sdiff_sdiff_left, sdiff_eq_self_of_disjoint]
        exact (hdisj B hB hDC.symm).mono_left sdiff_subset
      refine ⟨fun h => hBS (sdiff_eq_empty_iff_subset.1 h), h1⟩
    · left
      have hBD : B ≠ D := fun h => hBS (h ▸ subset_union_right)
      rw [sdiff_eq_self_of_disjoint (disjoint_union_right.2
        ⟨(disjoint_of_ne P hB hC hBC).mono_right hS, hdisj B hB hBD⟩)]
      exact ⟨hBD, hBC, hB⟩
  · rintro (⟨hAD, hAC, hA⟩ | ⟨hne, rfl⟩)
    · have h1 : Disjoint A (S ∪ D) := disjoint_union_right.2
        ⟨(disjoint_of_ne P hA hC hAC).mono_right hS, hdisj A hA hAD⟩
      refine ⟨A, hA, fun h => ?_, sdiff_eq_self_of_disjoint h1⟩
      exact (P.nonempty_of_mem_parts hA).ne_empty (disjoint_self_iff_empty A |>.1 (h1.mono_right h))
    · have h1 : C \ (S ∪ D) = C \ S := by
        rw [← sdiff_sdiff_left, sdiff_eq_self_of_disjoint]
        exact (hdisj C hC hDC.symm).mono_left sdiff_subset
      exact ⟨C, hC, fun h => hne (h1 ▸ sdiff_eq_empty_iff_subset.2 h), h1⟩

/-- The sum over the communities after a move, for a function that vanishes on `∅`. -/
theorem sum_parts_move (f : Finset V → ℝ) (hf : f ∅ = 0) {P : Partition V} {C S D : Finset V}
    (hC : C ∈ P.parts) (hS : S ⊆ C) (hD : D ∈ insert ∅ P.parts) (hDC : D ≠ C) :
    ∑ A ∈ (move P S D).parts, f A + f C + f D = ∑ A ∈ P.parts, f A + f (S ∪ D) + f (C \ S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS'
  · rw [move_empty_left hD, empty_union, sdiff_empty]
    ring
  have hdisjD : ∀ B ∈ P.parts, B ≠ D → Disjoint B D := fun B hB h => by
    rcases mem_insert.1 hD with rfl | hD
    · exact disjoint_empty_right _
    · exact disjoint_of_ne P hB hD h
  obtain ⟨s, hs⟩ := hS'
  have h1 : S ∪ D ∉ ((P.parts.erase C).erase D) ∪ ({C \ S} : Finset (Finset V)).erase ∅ := by
    simp only [mem_union, mem_erase, mem_singleton, not_or, not_and]
    refine ⟨fun _ h2 h3 => h2 (P.eq_of_mem_parts h3 hC (mem_union_left _ hs) (hS hs)),
      fun _ h => ?_⟩
    have := h ▸ mem_union_left D hs
    exact (mem_sdiff.1 this).2 hs
  have h2 : Disjoint ((P.parts.erase C).erase D) (({C \ S} : Finset (Finset V)).erase ∅) := by
    rw [disjoint_left]
    simp only [mem_erase, mem_singleton]
    rintro A ⟨_, hAC, hA⟩ ⟨hne, rfl⟩
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hne
    exact hAC (P.eq_of_mem_parts hA hC hx (mem_sdiff.1 hx).1)
  have h3 : ∑ A ∈ (({C \ S} : Finset (Finset V)).erase ∅), f A = f (C \ S) := by
    by_cases h : C \ S = ∅
    · simp [h, hf]
    · rw [erase_eq_of_notMem (by simpa using Ne.symm h), sum_singleton]
  have h4 : ∑ A ∈ (P.parts.erase C).erase D, f A + f D = ∑ A ∈ P.parts.erase C, f A := by
    rcases mem_insert.1 hD with rfl | hD
    · rw [erase_eq_of_notMem (fun h => P.empty_notMem_parts (mem_of_mem_erase h)), hf, add_zero]
    · exact sum_erase_add _ _ (mem_erase.2 ⟨hDC, hD⟩)
  have h5 := sum_erase_add _ f hC
  rw [parts_move hC hS ⟨s, hs⟩ hD hDC, sum_insert h1, sum_union h2, h3]
  linarith

/-- The number of communities after the move of a node: one less when the node was alone and joins
another one, and otherwise at least as many. -/
theorem card_parts_move {P : Partition V} {v : V} {D : Finset V} (hD : D ∈ insert ∅ P.parts)
    (hDv : D ≠ P.part v) : #(move P {v} D).parts + (if D = ∅ then 0 else 1) =
      #P.parts + if P.part v = {v} then 0 else 1 := by
  have hv := singleton_subset_iff.2 (mem_part_self' P v)
  have hcard : ∀ R : Partition V, ∑ A ∈ R.parts, (if A = ∅ then 0 else 1 : ℝ) = #R.parts :=
    fun R => by
      rw [sum_congr rfl fun A hA => ite_eq_right (R.ne_empty hA), sum_const, nsmul_eq_mul, mul_one]
  have h := sum_parts_move (fun A => if A = ∅ then 0 else 1) (ite_eq_left rfl) (part_mem' P v) hv hD
    hDv
  have h1 : P.part v \ {v} = ∅ ↔ P.part v = {v} := by
    rw [sdiff_eq_empty_iff_subset]
    exact ⟨fun h => subset_antisymm h hv, fun h => h.subset⟩
  simp only [hcard, h1, ite_eq_right (P.ne_empty (part_mem' P v)),
    ite_eq_right ((singleton_nonempty v).mono (subset_union_left (s₂ := D))).ne_empty] at h
  have h2 : ((#(move P {v} D).parts + (if D = ∅ then 0 else 1) : ℕ) : ℝ) =
      ((#P.parts + if P.part v = {v} then 0 else 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h2

namespace Graph

variable (G : Graph V) (γ : ℝ)

theorem delta_self {P : Partition V} {C S : Finset V} (hC : C ∈ P.parts) (hS : S ⊆ C) :
    G.delta γ P S C = 0 := by rw [delta, move_self hC hS, sub_self]

theorem delta_empty_left {P : Partition V} {D : Finset V} (hD : D ∈ insert ∅ P.parts) :
    G.delta γ P ∅ D = 0 := by rw [delta, move_empty_left hD, sub_self]

/-- `ΔH_P(S ↦ D)` for a part `S` of the community `C` and another community, or the empty one, `D`.
-/
theorem delta_eq {P : Partition V} {C S D : Finset V} (hC : C ∈ P.parts) (hS : S ⊆ C)
    (hD : D ∈ insert ∅ P.parts) (hDC : D ≠ C) :
    G.delta γ P S D = G.excess γ S D - G.excess γ S (C \ S) := by
  have hSD : Disjoint S D := by
    rcases mem_insert.1 hD with rfl | hD
    · exact disjoint_empty_right _
    · exact (disjoint_of_ne P hC hD hDC.symm).mono_left hS
  have h := sum_parts_move (G.setQuality γ) (G.setQuality_empty γ) hC hS hD hDC
  rw [setQuality_union G γ hSD, setQuality_sdiff G γ hS] at h
  rw [delta, quality_eq_sum, quality_eq_sum]
  linarith

theorem delta_empty {P : Partition V} {C S : Finset V} (hC : C ∈ P.parts) (hS : S ⊆ C) :
    G.delta γ P S ∅ = - G.excess γ S (C \ S) := by
  rw [delta_eq G γ hC hS (mem_insert_self _ _) (P.ne_empty hC).symm, excess_empty_right, zero_sub]

/-- Merging two communities: the paper's `ΔH(C ↦ D) = ΔH(D ↦ C)`. -/
theorem delta_part {P : Partition V} {C D : Finset V} (hC : C ∈ P.parts) (hD : D ∈ P.parts)
    (hDC : D ≠ C) : G.delta γ P C D = G.excess γ C D := by
  rw [delta_eq G γ hC Subset.rfl (mem_insert_of_mem hD) hDC,
    sdiff_eq_empty_iff_subset.2 Subset.rfl, excess_empty_right, sub_zero]

theorem delta_part_comm {P : Partition V} {C D : Finset V} (hC : C ∈ P.parts) (hD : D ∈ P.parts) :
    G.delta γ P C D = G.delta γ P D C := by
  rcases eq_or_ne D C with rfl | h
  · rfl
  · rw [delta_part G γ hC hD h, delta_part G γ hD hC h.symm, excess_comm]

end Graph

end Leiden

end
