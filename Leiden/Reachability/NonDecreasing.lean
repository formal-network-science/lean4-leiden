module

public import Leiden.Guarantees.MoveNodesFast

/-! # Non-decreasing move sequences (Appendix C.1)

From the partition into single nodes, any partition can be reached by a move sequence
(`exists_moveSequence`), and an optimal one by a non-decreasing move sequence of length `n - |P*|`
(Theorem 1, `theorem1`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- The partitions `Q` that the proof of Theorem 1 goes through on the way to `P`: the set `T` grows
inside the community `C` of `P`, whose other nodes are single, and each other community of `P` is
either complete or still made of single nodes. -/
private def Growing (P Q : Partition V) (C T : Finset V) : Prop :=
  C ∈ P.parts ∧ T ⊆ C ∧ T ∈ Q.parts ∧ (∀ v ∈ C \ T, {v} ∈ Q.parts) ∧
    ∀ D ∈ P.parts, D ≠ C → D ∈ Q.parts ∨ ∀ v ∈ D, {v} ∈ Q.parts

private theorem Growing.le {P Q : Partition V} {C T : Finset V} (h : Growing P Q C T) : Q ≤ P := by
  obtain ⟨hC, hTC, hT, hCT, hD⟩ := h
  intro A hA
  obtain ⟨a, ha⟩ := Q.nonempty_of_mem_parts hA
  refine ⟨P.part a, part_mem' P a, ?_⟩
  have hsingle : {a} ∈ Q.parts → A ⊆ P.part a := fun h => by
    rw [Q.eq_of_mem_parts hA h ha (mem_singleton_self a)]
    exact singleton_subset_iff.2 (mem_part_self' P a)
  by_cases haC : P.part a = C
  · by_cases haT : a ∈ T
    · rw [Q.eq_of_mem_parts hA hT ha haT, haC]
      exact hTC
    · exact hsingle (hCT a (mem_sdiff.2 ⟨haC ▸ mem_part_self' P a, haT⟩))
  · rcases hD _ (part_mem' P a) haC with h | h
    · exact (Q.eq_of_mem_parts hA h ha (mem_part_self' P a)).subset
    · exact hsingle (h a (mem_part_self' P a))

/-- As long as `P` is not reached, there is a community of `P` in which a set can grow. -/
private theorem Growing.exists_ne {P Q : Partition V} {C T : Finset V} (h : Growing P Q C T)
    (hPQ : Q ≠ P) : ∃ C T, Growing P Q C T ∧ T ≠ C := by
  by_cases hTC : T = C
  · subst hTC
    obtain ⟨D, hD, hDQ⟩ := not_subset.1 fun hsub : P.parts ⊆ Q.parts =>
      hPQ (eq_of_parts_subset hsub).symm
    have hsingle : ∀ v ∈ D, {v} ∈ Q.parts :=
      (h.2.2.2.2 D hD fun e => hDQ (e ▸ h.2.2.1)).resolve_left hDQ
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hD
    refine ⟨D, {v}, ⟨hD, singleton_subset_iff.2 hv, hsingle v hv,
      fun u hu => hsingle u (mem_sdiff.1 hu).1, fun B hB _ => ?_⟩,
      fun e => hDQ (e ▸ hsingle v hv)⟩
    rcases eq_or_ne B T with rfl | hBT
    · exact Or.inl h.2.2.1
    · exact h.2.2.2.2 B hB hBT
  · exact ⟨C, T, h, hTC⟩

/-- A node of `C` joins the growing set `T`: the set grows by it, and there is one community
less. -/
private theorem Growing.move {P Q : Partition V} {C T : Finset V} (h : Growing P Q C T) {v : V}
    (hv : v ∈ C \ T) :
    Growing P (move Q {v} T) C ({v} ∪ T) ∧ #(Leiden.move Q {v} T).parts + 1 = #Q.parts := by
  obtain ⟨hC, hTC, hT, hCT, hD⟩ := h
  obtain ⟨hvC, hvT⟩ := mem_sdiff.1 hv
  have hvQ := hCT v hv
  have hsub : {v} ∪ T ⊆ C := union_subset (singleton_subset_iff.2 hvC) hTC
  have hne : ({v} ∪ T).Nonempty := (singleton_nonempty v).mono subset_union_left
  have hkeep : ∀ A ∈ Q.parts, Disjoint A ({v} ∪ T) → A ∈ (Leiden.move Q {v} T).parts :=
    fun A hA hd => (mem_parts_move hne).2 (Or.inr ⟨A, hA, fun h =>
      Q.ne_empty hA (disjoint_self_iff_empty A |>.1 (hd.mono_right h)),
      sdiff_eq_self_of_disjoint hd⟩)
  refine ⟨⟨hC, hsub, (mem_parts_move hne).2 (Or.inl rfl), fun u hu => ?_, fun D hDP hDC => ?_⟩, ?_⟩
  · obtain ⟨huC, hu'⟩ := mem_sdiff.1 hu
    exact hkeep _ (hCT u (mem_sdiff.2 ⟨huC, fun h => hu' (mem_union_right _ h)⟩))
      (disjoint_singleton_left.2 hu')
  · have hd : Disjoint D ({v} ∪ T) := (disjoint_of_ne P hDP hC hDC).mono_right hsub
    exact (hD D hDP hDC).imp (fun h => hkeep D h hd) fun h u hu =>
      hkeep _ (h u hu) (hd.mono_left (singleton_subset_iff.2 hu))
  · have hcard : ∀ R : Partition V, ∑ A ∈ R.parts, (if A = ∅ then 0 else 1 : ℝ) = #R.parts :=
      fun R => by
        rw [sum_congr rfl fun A hA => ite_eq_right (R.ne_empty hA), sum_const, nsmul_eq_mul,
          mul_one]
    have h := sum_parts_move (fun A => if A = ∅ then 0 else 1) (ite_eq_left rfl) hvQ Subset.rfl
      (mem_insert_of_mem hT) fun e => hvT (e ▸ mem_singleton_self v)
    simp only [hcard, ite_eq_right (Q.ne_empty hvQ), ite_eq_right (Q.ne_empty hT),
      ite_eq_right hne.ne_empty, sdiff_eq_empty_iff_subset.2 (Subset.refl ({v} : Finset V)),
      ite_true] at h
    have h' : (#(Leiden.move Q {v} T).parts : ℝ) + 1 = #Q.parts := by linarith
    exact_mod_cast h'

/-- From a partition on the way to `P`, the partition `P` is reached in as many moves as there are
communities to lose, each move adding to the growing set a node that `r` allows. -/
private theorem Growing.exists_sequence {P : Partition V} {r : Partition V → V → Finset V → Prop}
    (hr : ∀ Q C T, Growing P Q C T → T ≠ C → ∃ v ∈ C \ T, r Q v T) (k : ℕ) :
    ∀ Q C T, Growing P Q C T → #Q.parts = k + #P.parts →
      ∃ X : ℕ → Partition V, X 0 = Q ∧ X k = P ∧ ∀ t < k, ∃ v, ∃ D ∈ (X t).parts,
        r (X t) v D ∧ X (t + 1) = Leiden.move (X t) {v} D := by
  induction k with
  | zero =>
    intro Q C T h hk
    have hQ : Q = P := by
      by_contra hne
      obtain ⟨C, T, h, hTC⟩ := h.exists_ne hne
      obtain ⟨v, hv, -⟩ := hr Q C T h hTC
      obtain ⟨h', hc⟩ := h.move hv
      have := Finpartition.card_mono h'.le
      lia
    exact ⟨fun _ => Q, rfl, hQ, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | succ k ih =>
    intro Q C T h hk
    obtain ⟨C, T, h, hTC⟩ := h.exists_ne fun e => by rw [e] at hk; lia
    obtain ⟨v, hv, hrv⟩ := hr Q C T h hTC
    obtain ⟨h', hc⟩ := h.move hv
    obtain ⟨X, hX0, hXk, hX⟩ := ih _ C _ h' (by lia)
    refine ⟨fun t => Nat.casesOn t Q X, rfl, hXk, fun t ht => ?_⟩
    cases t with
    | zero => exact ⟨v, T, h.2.2.1, hrv, hX0⟩
    | succ t => exact hX t (by lia)

/-- The sequence of the proof of Theorem 1 from the partition into single nodes. -/
private theorem exists_sequence_bot {P : Partition V} {r : Partition V → V → Finset V → Prop}
    (hr : ∀ Q C T, Growing P Q C T → T ≠ C → ∃ v ∈ C \ T, r Q v T) :
    ∃ X : ℕ → Partition V, X 0 = ⊥ ∧ X (Fintype.card V - #P.parts) = P ∧
      ∀ t < Fintype.card V - #P.parts, ∃ v, ∃ D ∈ (X t).parts,
        r (X t) v D ∧ X (t + 1) = move (X t) {v} D := by
  have hbot : #(⊥ : Partition V).parts = Fintype.card V := by rw [Finpartition.card_bot, card_univ]
  by_cases hP : P = ⊥
  · subst hP
    rw [hbot, Nat.sub_self]
    exact ⟨fun _ => ⊥, rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  · obtain ⟨C, hC, -⟩ := not_subset.1 fun hsub => hP (eq_of_parts_subset hsub)
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hC
    have hsingle : ∀ u : V, {u} ∈ (⊥ : Partition V).parts := fun u =>
      Finpartition.mem_bot_iff.2 ⟨u, mem_univ u, rfl⟩
    have h : Growing P ⊥ C {v} := ⟨hC, singleton_subset_iff.2 hv, hsingle v,
      fun u _ => hsingle u, fun D _ _ => Or.inr fun u _ => hsingle u⟩
    have := Finpartition.card_mono h.le
    exact Growing.exists_sequence hr _ ⊥ C {v} h (by lia)

/-- **Every partition can be reached** (`reach-any`) from the partition into single nodes when all
moves are allowed. -/
theorem exists_moveSequence (P : Partition V) :
    ∃ (X : ℕ → Partition V) (τ : ℕ), X 0 = ⊥ ∧ X τ = P ∧ IsMoveSequence X τ := by
  obtain ⟨X, h0, h1, h⟩ := exists_sequence_bot (P := P) (r := fun _ _ _ => True)
    fun Q C T h hTC => by
      obtain ⟨v, hvC, hvT⟩ := not_subset.1 fun hsub => hTC (Subset.antisymm h.2.1 hsub)
      exact ⟨v, mem_sdiff.2 ⟨hvC, hvT⟩, trivial⟩
  refine ⟨X, _, h0, h1, fun t ht => ?_⟩
  obtain ⟨v, D, hD, -, hX⟩ := h t ht
  exact ⟨v, D, mem_insert_of_mem hD, hX⟩

/-- **Theorem 1** (`thm:optimal_seq`): for an optimal partition `P*` there is a non-decreasing move
sequence of `n - |P*|` moves from the partition into single nodes to `P*`. -/
theorem theorem1 {Pstar : Partition V} (h : IsOptimal G γ Pstar) :
    ∃ X : ℕ → Partition V, X 0 = ⊥ ∧ X (Fintype.card V - #Pstar.parts) = Pstar ∧
      IsMoveSequence X (Fintype.card V - #Pstar.parts) ∧
      ∀ t < Fintype.card V - #Pstar.parts, G.quality γ (X t) ≤ G.quality γ (X (t + 1)) := by
  obtain ⟨X, h0, h1, hX⟩ := exists_sequence_bot (P := Pstar)
    (r := fun Q v D => G.quality γ Q ≤ G.quality γ (move Q {v} D)) fun Q C T hQ hTC => by
      obtain ⟨v, hv, hvT⟩ := exists_excess_nonneg (G := G) (γ := γ) (S := C)
        (fun R hR => by
          simpa [G.delta_empty γ hQ.1 hR] using h.subsetOptimal.uniformlyDense C hQ.1 R hR)
        hQ.2.1 hTC
      refine ⟨v, hv, sub_nonneg.1 ?_⟩
      rwa [← G.delta_part γ (hQ.2.2.2.1 v hv) hQ.2.2.1
        fun e => (mem_sdiff.1 hv).2 (e ▸ mem_singleton_self v)] at hvT
  refine ⟨X, h0, h1, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨v, D, hD, -, hXt⟩ := hX t ht
    exact ⟨v, D, mem_insert_of_mem hD, hXt⟩
  · obtain ⟨v, D, -, hq, hXt⟩ := hX t ht
    exact hXt ▸ hq

end Leiden

end
