module

public import Leiden.Guarantees.Properties
public import Leiden.Reachability.IntegerGains
public import Leiden.Reachability.NonDecreasing

/-! # Greedy move sequences (Appendix C.2)

A greedy move sequence is non-decreasing (`IsGreedySequence.quality_le`), but for some graphs none
reaches the optimal partition: in the graph of Fig. C.1, nodes 0 and 1 are always joined to each
other (`greedy_example`). A smaller example does the same for modularity (`greedy_modularity`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

/-- **A greedy move sequence is non-decreasing** (`greedy-non-decreasing`). -/
theorem IsGreedySequence.quality_le {X : ℕ → Partition V} {τ : ℕ} (h : IsGreedySequence G γ X τ) :
    ∀ t < τ, G.quality γ (X t) ≤ G.quality γ (X (t + 1)) := by
  intro t ht
  obtain ⟨v, C, hC, hX⟩ := h t ht
  have h1 := (mem_filter.1 hC).2 _ (mem_insert_of_mem (part_mem' (X t) v))
  rw [G.delta_self γ (part_mem' (X t) v) (singleton_subset_iff.2 (mem_part_self' (X t) v)),
    Graph.delta, sub_nonneg] at h1
  exact hX ▸ h1

/-- A greedy move sequence is a move sequence. -/
theorem IsGreedySequence.isMoveSequence {X : ℕ → Partition V} {τ : ℕ}
    (h : IsGreedySequence G γ X τ) : IsMoveSequence X τ := fun t ht => by
  obtain ⟨v, C, hC, hX⟩ := h t ht
  exact ⟨v, C, (mem_filter.1 hC).1, hX⟩

section Dominated

variable {N : ℝ} {g : V → V → ℤ} {β : Type*} [DecidableEq β] {f : V → β}

/-- If the benefit of joining `v` and some node `u` of its group in the partition `partitionBy f` is
larger than the benefit of joining `v` and any part of another group, and `v` loses nothing with the
other nodes of its own group, then `v` joins a part of its own group when all communities are inside
the groups. -/
private theorem subset_of_mem_bestCommunities (hg : G.HasIntGains γ N g) {v u : V} (huv : u ≠ v)
    (hu : f u = f v) (h0 : ∀ x, x ≠ v → f x = f v → 0 ≤ g v x)
    (hlt : ∀ w, f w ≠ f v → ∑ x with f x = f w, max (g v x) 0 < g v u) {P : Partition V}
    (hP : P ≤ partitionBy f) {C : Finset V} (hC : C ∈ bestCommunities G γ P v) :
    C ⊆ (partitionBy f).part v := by
  have hP' : ∀ {x y : V}, y ∈ P.part x → f y = f x := fun {x y} hy =>
    (mem_part_partitionBy f).1 (subset_part_of_le hP (part_mem' P x) (mem_part_self' P x) hy)
  by_contra hn
  obtain ⟨w, hwC, hw⟩ := not_subset.1 hn
  rw [mem_part_partitionBy] at hw
  obtain ⟨hC1, hC2⟩ := mem_filter.1 hC
  have hCw : C = P.part w := by
    rcases mem_insert.1 hC1 with rfl | hC1
    exacts [absurd hwC (notMem_empty w), (part_eq hC1 hwC).symm]
  have hvC : v ∉ C := fun h => hw (hP' (hCw ▸ h)).symm
  have h1 := hC2 _ (mem_insert_of_mem (part_mem' P u))
  rw [G.delta_singleton γ (mem_insert_of_mem (part_mem' P u)), G.delta_singleton γ hC1,
    sub_le_sub_iff_right, erase_eq_of_notMem hvC, ← mul_le_mul_iff_right₀ hg.1,
    hg.excess (by simp), hg.excess (by simpa using hvC), Int.cast_le, sum_singleton,
    sum_singleton] at h1
  -- the community of `u` has at least the benefit of `u`
  have h2 : g v u ≤ ∑ x ∈ (P.part u).erase v, g v x :=
    single_le_sum (f := fun x => g v x)
      (fun x hx => h0 x (ne_of_mem_erase hx) ((hP' (mem_of_mem_erase hx)).trans hu))
      (mem_erase.2 ⟨huv, mem_part_self' P u⟩)
  -- a part of the group of `w` has at most the benefits of its nodes
  have h3 : ∑ x ∈ C, g v x ≤ ∑ x with f x = f w, max (g v x) 0 :=
    (sum_le_sum fun x _ => le_max_left (g v x) 0).trans
      (sum_le_sum_of_subset_of_nonneg
        (fun x hx => by rw [mem_filter_univ]; exact hP' (hCw ▸ hx))
        fun x _ _ => le_max_right (g v x) 0)
  exact ((h2.trans h1).trans h3).not_gt (hlt w hw)

/-- In a greedy move sequence from single nodes, all communities remain inside the groups of
`partitionBy f`, when each node `v` has a node `u` in its group with a benefit larger than that of
any part of another group. -/
private theorem IsGreedySequence.le_partitionBy (hg : G.HasIntGains γ N g)
    (H : ∀ v, ∃ u, u ≠ v ∧ f u = f v ∧ (∀ x, x ≠ v → f x = f v → 0 ≤ g v x) ∧
      ∀ w, f w ≠ f v → ∑ x with f x = f w, max (g v x) 0 < g v u)
    {X : ℕ → Partition V} {τ : ℕ} (h0 : X 0 = ⊥) (h : IsGreedySequence G γ X τ) :
    X τ ≤ partitionBy f := by
  suffices ∀ t ≤ τ, X t ≤ partitionBy f from this τ le_rfl
  intro t
  induction t with
  | zero => exact fun _ => h0 ▸ bot_le
  | succ t ih =>
    intro ht
    obtain ⟨v, C, hC, hX⟩ := h t ht
    obtain ⟨u, huv, hu, hx, hlt⟩ := H v
    have hP := ih (Nat.le_of_succ_le ht)
    have hCv := subset_of_mem_bestCommunities hg huv hu hx hlt hP hC
    rw [hX]
    intro A hA
    rcases (mem_parts_move ⟨v, mem_union_left _ (mem_singleton_self v)⟩).1 hA with
      rfl | ⟨B, hB, -, rfl⟩
    · exact ⟨_, part_mem' (partitionBy f) v,
        union_subset (singleton_subset_iff.2 (mem_part_self' _ v)) hCv⟩
    · obtain ⟨D, hD, hBD⟩ := hP hB
      exact ⟨D, hD, sdiff_subset.trans hBD⟩

/-- A node optimal partition with its communities inside the groups of `partitionBy f` is
`partitionBy f`, when any two nodes of a group have the same positive benefit. -/
private theorem eq_partitionBy_of_nodeOptimal (hg : G.HasIntGains γ N g) {c : ℤ} (hc : 0 < c)
    (H : ∀ u v, u ≠ v → f u = f v → g u v = c) {P : Partition V} (hP : P ≤ partitionBy f)
    (h : NodeOptimal G γ P) : P = partitionBy f := by
  have hP' : ∀ {x y : V}, y ∈ P.part x → f y = f x := fun {x y} hy =>
    (mem_part_partitionBy f).1 (subset_part_of_le hP (part_mem' P x) (mem_part_self' P x) hy)
  -- a node of the community of `u` does not move to that of `v`: it has more nodes of its own
  have key : ∀ u v, f u = f v → P.part u ≠ P.part v → #(P.part v) < #(P.part u) := by
    intro u v huv hne
    have hu : u ∉ P.part v := fun h => hne (mem_part_iff.1 h)
    have h1 := h u _ (mem_insert_of_mem (part_mem' P v))
    rw [G.delta_singleton γ (mem_insert_of_mem (part_mem' P v)), sub_nonpos,
      erase_eq_of_notMem hu, ← mul_le_mul_iff_right₀ hg.1, hg.excess (by simpa using hu),
      hg.excess (by simp), Int.cast_le, sum_singleton, sum_singleton,
      sum_congr rfl fun x hx => H u x (fun e => hu (e ▸ hx)) (huv.trans (hP' hx).symm),
      sum_congr rfl fun x hx => H u x (ne_of_mem_erase hx).symm (hP' (mem_of_mem_erase hx)).symm,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_le_mul_iff_left₀ hc, Nat.cast_le,
      card_erase_of_mem (mem_part_self' P u)] at h1
    have := card_pos.2 ⟨u, mem_part_self' P u⟩
    omega
  refine partition_ext fun u v => ?_
  rw [part_partitionBy_eq_iff]
  constructor
  · exact fun h => hP' (mem_part_iff.2 h)
  · intro huv
    by_contra hne
    exact (key u v huv hne).asymm (key v u huv.symm (Ne.symm hne))

end Dominated

/-! ### The graph of Fig. C.1 -/

/-- The numbers `2 (w(u, v) - 1)` for the graph of Fig. C.1. -/
private def greedyGain : ℕ → ℕ → ℤ := Finpartition.Search.entry
  [[], [4], [1, -2], [1, -2, 4], [1, -2, 4, 4], [-2, 1, -2, -2, -2], [-2, 1, -2, -2, -2, 4],
    [-2, 1, -2, -2, -2, 4, 4]]

/-- Twice the weights of Fig. C.1. -/
private def greedyWeight₂ (e : Sym2 (Fin 8)) : ℤ :=
  if e.IsDiag then 0
  else if e = s(0, 1) ∨ (∀ v ∈ e, 2 ≤ v ∧ v ≤ 4) ∨ ∀ v ∈ e, 5 ≤ v then 6
  else if (∀ v ∈ e, v = 0 ∨ 2 ≤ v ∧ v ≤ 4) ∨ ∀ v ∈ e, v = 1 ∨ 5 ≤ v then 3 else 0

private theorem greedyGraph_hasIntGains :
    greedyGraph.HasIntGains 1 2 fun u v : Fin 8 => greedyGain u v := by
  have h : ∀ u v : Fin 8, u ≠ v → greedyWeight₂ s(u, v) - 2 = greedyGain u v := by decide +kernel
  refine ⟨two_pos, fun u v huv => ?_⟩
  have h2 : 2 * greedyWeight s(u, v) = (greedyWeight₂ s(u, v) : ℝ) := by
    unfold greedyWeight greedyWeight₂
    split_ifs <;> norm_num
  simp only [← h u v huv, Int.cast_sub, ← h2, greedyGraph, cpm]
  push_cast
  ring

private theorem greedyGraph_quality_bot : greedyGraph.quality 1 ⊥ = 0 := by
  rw [Graph.quality_eq_sum]
  refine sum_eq_zero fun C hC => ?_
  obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.1 hC
  rw [Graph.setQuality, Graph.edges_singleton_self, Graph.setSize_singleton]
  simp [greedyGraph, cpm, greedyWeight]

theorem quality_greedyPartition : greedyGraph.quality 1 greedyPartition = 14 := by
  have h := greedyGraph_hasIntGains.quality greedyPartition
  rw [greedyPartition, Finpartition.Search.blockSum_eq_pairSum greedyGain
    (c := fun i => [0, 0, 1, 1, 1, 2, 2, 2].getD i 0) (fun u v => by
      rw [part_partitionBy_eq_iff]; revert u v; decide), greedyGraph_quality_bot,
    show Finpartition.Search.pairSum greedyGain _ 8 = 28 by decide +kernel] at h
  push_cast at h
  exact (by linarith : greedyGraph.quality 1 (partitionBy ![0, 0, 1, 1, 1, 2, 2, 2]) = 14)

theorem quality_greedyOptimum : greedyGraph.quality 1 greedyOptimum = 15 := by
  have h := greedyGraph_hasIntGains.quality greedyOptimum
  rw [greedyOptimum, Finpartition.Search.blockSum_eq_pairSum greedyGain
    (c := fun i => [0, 1, 0, 0, 0, 1, 1, 1].getD i 0) (fun u v => by
      rw [part_partitionBy_eq_iff]; revert u v; decide), greedyGraph_quality_bot,
    show Finpartition.Search.pairSum greedyGain _ 8 = 30 by decide +kernel] at h
  push_cast at h
  exact (by linarith : greedyGraph.quality 1 (partitionBy ![0, 1, 0, 0, 0, 1, 1, 1]) = 15)

/-- The partition of Fig. C.1(b) is the only optimal one. -/
theorem isOptimal_iff_greedyOptimum {P : Partition (Fin 8)} :
    IsOptimal greedyGraph 1 P ↔ P = greedyOptimum :=
  greedyGraph_hasIntGains.isOptimal_iff (c := fun i => [0, 1, 0, 0, 0, 1, 1, 1].getD i 0)
    (by decide) (by decide +kernel)

/-- In a greedy move sequence from single nodes, nodes 0 and 1 are only joined to each other, and
the nodes of each triangle to those of the same triangle: joining nodes 0 and 1 has a benefit of
`3 - 1 = 2`, and joining one of them and a triangle at most `3 (3/2) - 3 = 3/2`. -/
theorem IsGreedySequence.le_greedyPartition {X : ℕ → Partition (Fin 8)} {τ : ℕ} (h0 : X 0 = ⊥)
    (h : IsGreedySequence greedyGraph 1 X τ) : X τ ≤ greedyPartition :=
  h.le_partitionBy greedyGraph_hasIntGains (by decide +kernel) h0

/-- In a greedy move sequence from single nodes, nodes 0 and 1 are only ever joined to each other.
-/
theorem greedy_part {X : ℕ → Partition (Fin 8)} {τ : ℕ} (h0 : X 0 = ⊥)
    (h : IsGreedySequence greedyGraph 1 X τ) :
    (X τ).part 0 ⊆ {0, 1} ∧ (X τ).part 1 ⊆ {0, 1} := by
  have hle := h.le_greedyPartition h0
  have key : ∀ v : Fin 8, (X τ).part v ⊆ greedyPartition.part v := fun v =>
    subset_part_of_le hle (part_mem' _ v) (mem_part_self' _ v)
  have h1 : greedyPartition.part 0 = {0, 1} := by
    rw [greedyPartition, part_partitionBy]; decide
  have h2 : greedyPartition.part 1 = {0, 1} := by
    rw [greedyPartition, part_partitionBy]; decide
  exact ⟨h1 ▸ key 0, h2 ▸ key 1⟩

/-- **An optimal partition that no greedy move sequence reaches** (`greedy-unreachable`): from
single nodes, a greedy move sequence that cannot be continued with a gain ends in the partition of
Fig. C.1(a), of quality 14, and none reaches the optimal partition of Fig. C.1(b), of quality 15. -/
theorem greedy_example : IsOptimal greedyGraph 1 greedyOptimum ∧
    ∀ (X : ℕ → Partition (Fin 8)) (τ : ℕ), X 0 = ⊥ → IsGreedySequence greedyGraph 1 X τ →
      X τ ≠ greedyOptimum ∧ (NodeOptimal greedyGraph 1 (X τ) → X τ = greedyPartition) := by
  refine ⟨isOptimal_iff_greedyOptimum.2 rfl, fun X τ h0 h => ⟨fun he => ?_, fun hn => ?_⟩⟩
  · have h2 := (greedy_part h0 h).1 (show (2 : Fin 8) ∈ (X τ).part 0 by
      rw [he, greedyOptimum, mem_part_partitionBy]; decide)
    revert h2
    decide
  · exact eq_partitionBy_of_nodeOptimal greedyGraph_hasIntGains (c := 4) (by norm_num)
      (by decide +kernel) (h.le_greedyPartition h0) hn

/-- **A subset optimal partition need not be optimal** (`subset-optimal-not-optimal`): the partition
of Fig. C.1(a). -/
theorem subsetOptimal_not_isOptimal :
    SubsetOptimal greedyGraph 1 greedyPartition ∧ ¬ IsOptimal greedyGraph 1 greedyPartition := by
  constructor
  · exact greedyGraph_hasIntGains.subsetOptimal (by decide +kernel)
  · rw [isOptimal_iff_greedyOptimum]
    intro h
    have h2 : (1 : Fin 8) ∈ greedyOptimum.part 0 := by
      rw [← h, greedyPartition, mem_part_partitionBy]; decide
    rw [greedyOptimum, mem_part_partitionBy] at h2
    revert h2
    decide

/-- **A non-decreasing move sequence need not be greedy** (`non-decreasing-not-greedy`): Theorem 1
gives one that reaches the optimal partition of Fig. C.1(b), which no greedy one reaches. -/
theorem exists_nonDecreasing_not_greedy : ∃ (X : ℕ → Partition (Fin 8)) (τ : ℕ),
    IsMoveSequence X τ ∧
      (∀ t < τ, greedyGraph.quality 1 (X t) ≤ greedyGraph.quality 1 (X (t + 1))) ∧
      ¬ IsGreedySequence greedyGraph 1 X τ := by
  obtain ⟨X, h0, hτ, hX, hle⟩ := theorem1 greedy_example.1
  exact ⟨X, _, hX, hle, fun h => (greedy_example.2 X _ h0 h).1 hτ⟩

/-! ### Modularity -/

/-- The edge weights of the example for modularity: all pairs of nodes but 0 and 1 are joined. -/
private def greedyModularityWeight (e : Sym2 (Fin 4)) : ℕ :=
  if e ∈ ({s(0, 2), s(0, 3), s(1, 3)} : Finset (Sym2 (Fin 4))) then 4
  else if e = s(2, 3) then 3 else if e = s(1, 2) then 2 else 0

/-- The numbers `34 (w(u, v) - ‖u‖ ‖v‖ / 34)`, for the degrees 8, 6, 9 and 11. -/
private def greedyModularityGain : ℕ → ℕ → ℤ := Finpartition.Search.entry
  [[], [-48], [64, 14], [48, 70, 3]]

/-- **An optimal partition for modularity that no greedy move sequence reaches**
(`greedy-modularity`), with the usual resolution `γ = 1`. -/
theorem greedy_modularity : ∃ (w : Sym2 (Fin 4) → ℝ) (hw : ∀ e, 0 ≤ w e), 0 < totalWeight w ∧
    ∃ Pstar, IsOptimal (modularity w hw) (1 / (2 * totalWeight w)) Pstar ∧
      ∀ (X : ℕ → Partition (Fin 4)) (τ : ℕ), X 0 = ⊥ →
        IsGreedySequence (modularity w hw) (1 / (2 * totalWeight w)) X τ →
        ¬ IsOptimal (modularity w hw) (1 / (2 * totalWeight w)) (X τ) := by
  have hw : ∀ e, (0 : ℝ) ≤ greedyModularityWeight e := fun e => Nat.cast_nonneg _
  have hm : totalWeight (fun e => (greedyModularityWeight e : ℝ)) = 17 := by
    rw [totalWeight, ← Nat.cast_sum, show ∑ e, greedyModularityWeight e = 17 by decide +kernel]
    norm_num
  have hs : ∀ v, (modularity _ hw).size v = (![8, 6, 9, 11] v : ℕ) := fun v => by
    have h : ∀ v, (∑ u, greedyModularityWeight s(v, u)) + greedyModularityWeight s(v, v) =
        ![8, 6, 9, 11] v := by decide +kernel
    rw [← h, modularity]
    push_cast
    rfl
  have hg : (modularity _ hw).HasIntGains
      (1 / (2 * totalWeight fun e => (greedyModularityWeight e : ℝ))) 34
      fun u v : Fin 4 => greedyModularityGain u v := by
    have h : ∀ u v : Fin 4, u ≠ v → 34 * (greedyModularityWeight s(u, v) : ℤ) -
        (![8, 6, 9, 11] u : ℕ) * (![8, 6, 9, 11] v : ℕ) = greedyModularityGain u v := by
      decide +kernel
    refine ⟨by norm_num, fun u v huv => ?_⟩
    rw [hm, hs, hs]
    simp only [← h u v huv, modularity]
    push_cast
    ring
  have hopt : ∀ P, IsOptimal (modularity _ hw) _ P ↔ P = partitionBy fun _ : Fin 4 => 0 :=
    fun P => hg.isOptimal_iff (c := fun _ => 0) (by decide) (by decide +kernel)
  refine ⟨_, hw, by rw [hm]; norm_num, _, (hopt _).2 rfl, fun X τ h0 h he => ?_⟩
  -- nodes 0 and 1 are only joined to node 2 and to node 3
  have hle := h.le_partitionBy (f := ![0, 1, 0, 1]) hg (by decide +kernel) h0
  rw [(hopt _).1 he] at hle
  have h2 : (1 : Fin 4) ∈ (partitionBy ![0, 1, 0, 1]).part 0 :=
    subset_part_of_le hle (part_mem' _ 0) (mem_part_self' _ 0) ((mem_part_partitionBy _).2 rfl)
  rw [mem_part_partitionBy] at h2
  revert h2
  decide

end Leiden

end
