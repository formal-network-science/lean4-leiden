module

public import Leiden.Notation.Aggregate
public import Leiden.Basic.Combinatorics.FinpartitionSearch
public import Mathlib.Algebra.Order.Field.Basic

/-! # Qualities and gains in integers

The quality of a partition is that of the partition into single nodes plus the sum of
`w(u, v) - γ ‖u‖ ‖v‖` over the pairs of nodes that are together (`Graph.quality_eq_bot_add`). When
these numbers are integers after a multiplication by `N` (`Graph.HasIntGains`), qualities, excesses
and gains of a concrete graph are integer sums, and the optimal partition of a graph on `Fin n` is
found by going through all partitions (`isOptimal_iff_of_search`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

section Partitions

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The communities of `partitionBy f` are as many as the values of `f`. -/
theorem card_parts_partitionBy {β : Type*} [DecidableEq β] (f : V → β) :
    #(partitionBy f).parts = #(univ.image f) := by
  symm
  refine card_bij (fun b _ => ({u | f u = b} : Finset V)) ?_ ?_ ?_
  · intro b hb
    obtain ⟨v, -, rfl⟩ := mem_image.1 hb
    exact (mem_parts_partitionBy f).2 ⟨v, rfl⟩
  · intro b hb b' _ h
    obtain ⟨v, -, rfl⟩ := mem_image.1 hb
    exact (mem_filter.1 (h ▸ mem_filter.2 ⟨mem_univ v, rfl⟩ : v ∈ ({u | f u = b'} : Finset V))).2
  · intro A hA
    obtain ⟨v, rfl⟩ := (mem_parts_partitionBy f).1 hA
    exact ⟨f v, mem_image_of_mem f (mem_univ v), rfl⟩

/-- The partition into single nodes is given by any injective function. -/
theorem partitionBy_eq_bot {β : Type*} [DecidableEq β] {f : V → β} (hf : Function.Injective f) :
    partitionBy f = ⊥ := by
  refine eq_of_parts_subset fun A hA => ?_
  obtain ⟨v, rfl⟩ := (mem_parts_partitionBy f).1 hA
  refine Finpartition.mem_bot_iff.2 ⟨v, mem_univ v, ?_⟩
  ext u
  simp [hf.eq_iff]

/-- The partition into one community is given by a constant function. -/
theorem parts_partitionBy_const [Nonempty V] {β : Type*} [DecidableEq β] {f : V → β}
    (hf : ∀ u v, f u = f v) : (partitionBy f).parts = {univ} := by
  ext A
  rw [mem_parts_partitionBy, mem_singleton]
  have h : ∀ v, ({u | f u = f v} : Finset V) = univ := fun v => filter_true_of_mem fun u _ => hf u v
  simp only [h, exists_const]

/-- Moving the node `v` to the community of `u` changes the label of `v` to that of `u`. -/
theorem move_partitionBy {β : Type*} [DecidableEq β] (f : V → β) (v u : V) :
    move (partitionBy f) {v} ((partitionBy f).part u) =
      partitionBy (Function.update f v (f u)) := by
  refine eq_of_parts_subset fun A hA => ?_
  have hU : ({v} : Finset V) ∪ (partitionBy f).part u =
      ({x | Function.update f v (f u) x = f u} : Finset V) := by
    ext x
    rw [mem_union, mem_singleton, mem_part_partitionBy, mem_filter_univ]
    rcases eq_or_ne x v with rfl | h
    · simp
    · simp [h]
  rw [mem_parts_move ⟨v, mem_union_left _ (mem_singleton_self v)⟩, hU] at hA
  rw [mem_parts_partitionBy]
  rcases hA with rfl | ⟨B, hB, hn, rfl⟩
  · exact ⟨v, by rw [Function.update_self]⟩
  · obtain ⟨x, hx, hx'⟩ := not_subset.1 hn
    rw [mem_filter_univ] at hx'
    obtain ⟨y, rfl⟩ := (mem_parts_partitionBy f).1 hB
    rw [mem_filter_univ] at hx
    refine ⟨x, ?_⟩
    have hxv : x ≠ v := by rintro rfl; simp at hx'
    rw [Function.update_of_ne hxv] at hx' ⊢
    ext z
    simp only [mem_sdiff, mem_filter_univ]
    rcases eq_or_ne z v with rfl | h
    · simp [Ne.symm hx']
    · rw [Function.update_of_ne h, ← hx]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hx'⟩⟩

end Partitions

namespace Graph

/-- The numbers `w(u, v) - γ ‖u‖ ‖v‖` of the pairs of distinct nodes, multiplied by `N`, are the
integers `g u v`. -/
def HasIntGains {V : Type u} (G : Graph V) (γ N : ℝ) (g : V → V → ℤ) : Prop :=
  0 < N ∧ ∀ u v, u ≠ v → N * (G.weight s(u, v) - γ * (G.size u * G.size v)) = g u v

section Gains

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ N : ℝ} {g : V → V → ℤ}

theorem HasIntGains.excess (hg : G.HasIntGains γ N g) {S T : Finset V} (h : Disjoint S T) :
    N * G.excess γ S T = ((∑ u ∈ S, ∑ v ∈ T, g u v : ℤ) : ℝ) := by
  rw [excess_eq_sum G γ h, mul_sum]
  push_cast
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v hv => hg.2 u v fun e => disjoint_left.1 h hu (e ▸ hv)

theorem HasIntGains.excess_nonneg_iff (hg : G.HasIntGains γ N g) {S T : Finset V}
    (h : Disjoint S T) : 0 ≤ G.excess γ S T ↔ 0 ≤ ∑ u ∈ S, ∑ v ∈ T, g u v := by
  rw [← mul_nonneg_iff_of_pos_left hg.1, hg.excess h, Int.cast_nonneg_iff]

/-- The gain of a node that joins a community `D`, or stays in its own community `D`: the difference
of its excesses with the other nodes of `D` and with those of its own community. -/
theorem delta_singleton (G : Graph V) (γ : ℝ) {P : Partition V} {v : V} {D : Finset V}
    (hD : D ∈ insert ∅ P.parts) :
    G.delta γ P {v} D = G.excess γ {v} (D.erase v) - G.excess γ {v} ((P.part v).erase v) := by
  have hv := mem_part_self' P v
  rcases eq_or_ne D (P.part v) with rfl | h
  · rw [delta_self G γ (part_mem' P v) (singleton_subset_iff.2 hv), sub_self]
  · have hvD : v ∉ D := fun h' => by
      rcases mem_insert.1 hD with rfl | hD
      · exact absurd h' (notMem_empty v)
      · exact h (part_eq hD h').symm
    rw [delta_eq G γ (part_mem' P v) (singleton_subset_iff.2 hv) hD h, erase_eq_of_notMem hvD,
      sdiff_singleton_eq_erase]

/-- The sum of `g v x` over the other nodes `x` with the label `r`. -/
def labelGain {β : Type*} [DecidableEq β] (g : V → V → ℤ) (f : V → β) (v : V) (r : β) : ℤ :=
  ∑ x with x ≠ v ∧ f x = r, g v x

variable {β : Type*} [DecidableEq β] {f : V → β}

theorem HasIntGains.excess_erase (hg : G.HasIntGains γ N g) (v u : V) :
    N * G.excess γ {v} (((partitionBy f).part u).erase v) = (labelGain g f v (f u) : ℝ) := by
  rw [hg.excess (by simp), sum_singleton, labelGain]
  congr 2
  ext x
  rw [mem_erase, mem_part_partitionBy, mem_filter_univ]

/-- The gain of a node `v` that joins the community of `u`. -/
theorem HasIntGains.delta (hg : G.HasIntGains γ N g) (v u : V) :
    N * G.delta γ (partitionBy f) {v} ((partitionBy f).part u) =
      ((labelGain g f v (f u) - labelGain g f v (f v) : ℤ) : ℝ) := by
  rw [delta_singleton G γ (mem_insert_of_mem (part_mem' _ u)), mul_sub, hg.excess_erase,
    hg.excess_erase, Int.cast_sub]

/-- The gain of a node `v` that leaves its community. -/
theorem HasIntGains.delta_empty (hg : G.HasIntGains γ N g) (v : V) :
    N * G.delta γ (partitionBy f) {v} ∅ = ((- labelGain g f v (f v) : ℤ) : ℝ) := by
  rw [delta_singleton G γ (mem_insert_self _ _), erase_empty, excess_empty_right, zero_sub,
    mul_neg, hg.excess_erase, Int.cast_neg]

theorem HasIntGains.delta_pos_iff (hg : G.HasIntGains γ N g) {v u : V} :
    0 < G.delta γ (partitionBy f) {v} ((partitionBy f).part u) ↔
      labelGain g f v (f v) < labelGain g f v (f u) := by
  rw [← mul_pos_iff_of_pos_left hg.1, hg.delta, Int.cast_pos, sub_pos]

theorem HasIntGains.delta_nonneg_iff (hg : G.HasIntGains γ N g) {v u : V} :
    0 ≤ G.delta γ (partitionBy f) {v} ((partitionBy f).part u) ↔
      labelGain g f v (f v) ≤ labelGain g f v (f u) := by
  rw [← mul_nonneg_iff_of_pos_left hg.1, hg.delta, Int.cast_nonneg_iff, sub_nonneg]

/-- The community of `u` is a best community for `v`. -/
theorem HasIntGains.part_mem_bestCommunities (hg : G.HasIntGains γ N g) {v u : V}
    (h0 : 0 ≤ labelGain g f v (f u)) (h : ∀ x, labelGain g f v (f x) ≤ labelGain g f v (f u)) :
    (partitionBy f).part u ∈ bestCommunities G γ (partitionBy f) v := by
  rw [bestCommunities, mem_filter]
  have hu : (partitionBy f).part u ∈ insert ∅ (partitionBy f).parts :=
    mem_insert_of_mem (part_mem' (partitionBy f) u)
  refine ⟨hu, fun D hD => ?_⟩
  rw [← mul_le_mul_iff_right₀ hg.1, hg.delta]
  rcases mem_insert.1 hD with rfl | hD
  · rw [hg.delta_empty, Int.cast_le]
    linarith
  · obtain ⟨x, hx⟩ := (partitionBy f).nonempty_of_mem_parts hD
    rw [← part_eq hD hx, hg.delta, Int.cast_le]
    exact sub_le_sub_right (h x) _

/-- Node optimality, checked on the pairs of nodes. -/
theorem HasIntGains.nodeOptimal (hg : G.HasIntGains γ N g) (h : ∀ v, 0 ≤ labelGain g f v (f v) ∧
    ∀ u, labelGain g f v (f u) ≤ labelGain g f v (f v)) : NodeOptimal G γ (partitionBy f) := by
  intro v D hD
  rcases mem_insert.1 hD with rfl | hD
  · rw [← not_lt, ← mul_pos_iff_of_pos_left hg.1, hg.delta_empty, Int.cast_pos]
    exact not_lt.2 (neg_nonpos.2 (h v).1)
  · obtain ⟨u, hu⟩ := (partitionBy f).nonempty_of_mem_parts hD
    rw [← part_eq hD hu, ← not_lt, hg.delta_pos_iff]
    exact not_lt.2 ((h v).2 u)

/-- Subset optimality, checked on the parts of each community. -/
theorem HasIntGains.subsetOptimal (hg : G.HasIntGains γ N g)
    (h : ∀ r ∈ univ.image f, ∀ S ∈ ({x | f x = r} : Finset V).powerset,
      0 ≤ ∑ x ∈ S, ∑ y ∈ ({x | f x = r} : Finset V) \ S, g x y ∧
        ∀ r' ∈ univ.image f, r' ≠ r → ∑ x ∈ S, ∑ y with f y = r', g x y ≤
          ∑ x ∈ S, ∑ y ∈ ({x | f x = r} : Finset V) \ S, g x y) :
    SubsetOptimal G γ (partitionBy f) := by
  intro C hC S hS D hD
  rcases eq_or_ne D C with rfl | hDC
  · rw [delta_self G γ hC hS]
  rw [delta_eq G γ hC hS hD hDC, sub_nonpos, ← mul_le_mul_iff_right₀ hg.1,
    hg.excess disjoint_sdiff]
  obtain ⟨v, rfl⟩ := (mem_parts_partitionBy f).1 hC
  obtain ⟨h0, h1⟩ := h _ (mem_image_of_mem f (mem_univ v)) S (mem_powerset.2 hS)
  rcases mem_insert.1 hD with rfl | hD'
  · rw [excess_empty_right, mul_zero]
    exact Int.cast_nonneg h0
  · obtain ⟨w, rfl⟩ := (mem_parts_partitionBy f).1 hD'
    have hw : f w ≠ f v := fun h => hDC (by rw [h])
    rw [hg.excess ((disjoint_of_ne _ hC hD' hDC.symm).mono_left hS)]
    exact Int.cast_le.2 (h1 _ (mem_image_of_mem f (mem_univ w)) hw)

end Gains

section Search

open Finpartition.Search

variable {n : ℕ} (G : Graph (Fin n)) (γ : ℝ)

theorem setQuality_eq_sum (C : Finset (Fin n)) : G.setQuality γ C = ∑ v ∈ C, G.setQuality γ {v} +
    ∑ v ∈ C, ∑ u ∈ C, if u < v then G.weight s(u, v) - γ * (G.size u * G.size v) else 0 := by
  induction C using Finset.induction_on_max with
  | empty => simp
  | insert a C ha ih =>
    have haC : a ∉ C := fun h => (ha a h).false
    rw [insert_eq, setQuality_union G γ (disjoint_singleton_left.2 haC), ih, ← insert_eq,
      sum_insert haC, sum_insert haC, sum_insert haC, ite_eq_right (lt_irrefl a),
      excess_comm, excess_eq_sum G γ (disjoint_singleton_right.2 haC)]
    have h1 : ∑ v ∈ C, ∑ u ∈ insert a C,
        (if u < v then G.weight s(u, v) - γ * (G.size u * G.size v) else 0) =
        ∑ v ∈ C, ∑ u ∈ C, if u < v then G.weight s(u, v) - γ * (G.size u * G.size v) else 0 :=
      sum_congr rfl fun v hv => by rw [sum_insert haC, ite_eq_right (ha v hv).asymm, zero_add]
    have h2 : ∑ u ∈ C, (if u < a then G.weight s(u, a) - γ * (G.size u * G.size a) else 0) =
        ∑ u ∈ C, ∑ v ∈ {a}, (G.weight s(u, v) - γ * (G.size u * G.size v)) :=
      sum_congr rfl fun u hu => by rw [ite_eq_left (ha u hu), sum_singleton]
    rw [h1, h2]
    ring

/-- The quality is that of the partition into single nodes plus the sum of `w(u, v) - γ ‖u‖ ‖v‖`
over the pairs of nodes that are together. -/
theorem quality_eq_bot_add (P : Partition (Fin n)) : G.quality γ P = G.quality γ ⊥ +
    ∑ v, ∑ u, if u < v ∧ P.part u = P.part v then G.weight s(u, v) - γ * (G.size u * G.size v)
      else 0 := by
  have key : ∀ Q : Partition (Fin n), G.quality γ Q = ∑ v, G.setQuality γ {v} +
      ∑ v, ∑ u, if u < v ∧ Q.part u = Q.part v then
        G.weight s(u, v) - γ * (G.size u * G.size v) else 0 := fun Q => by
    have hsum : ∀ F : Fin n → ℝ, ∑ C ∈ Q.parts, ∑ v ∈ C, F v = ∑ v, F v := fun F => by
      conv_rhs => rw [← Q.biUnion_parts]
      exact (sum_biUnion Q.disjoint).symm
    rw [quality_eq_sum, sum_congr rfl fun C _ => G.setQuality_eq_sum γ C, sum_add_distrib, hsum,
      ← hsum fun v => ∑ u, _]
    congr 1
    refine sum_congr rfl fun C hC => sum_congr rfl fun v hv => ?_
    have hu : ∀ u, u ∈ C ↔ Q.part u = Q.part v := fun u => by rw [← mem_part_iff, part_eq hC hv]
    rw [← sum_subset (subset_univ C) fun u _ h => ite_eq_right fun h' => h ((hu u).2 h'.2)]
    exact sum_congr rfl fun u h => by simp only [(hu u).1 h, and_true]
  rw [key P, key ⊥]
  have h0 : ∀ v u : Fin n, ¬ (u < v ∧ (⊥ : Partition (Fin n)).part u =
      (⊥ : Partition (Fin n)).part v) := fun v u h => by
    have h' := mem_part_iff.2 h.2
    obtain ⟨w, -, hw⟩ := Finpartition.mem_bot_iff.1 (part_mem' (⊥ : Partition (Fin n)) v)
    have hv := mem_part_self' (⊥ : Partition (Fin n)) v
    rw [← hw, mem_singleton] at h' hv
    exact h.1.ne (h'.trans hv.symm)
  simp only [h0, ite_false, sum_const_zero, add_zero]

variable {G γ} {N : ℝ} {g : ℕ → ℕ → ℤ}

theorem HasIntGains.quality (hg : G.HasIntGains γ N fun u v => g u v) (P : Partition (Fin n)) :
    N * (G.quality γ P - G.quality γ ⊥) = (blockSum g P : ℝ) := by
  rw [quality_eq_bot_add G γ P, add_sub_cancel_left, blockSum, mul_sum]
  push_cast
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  split_ifs with h
  · exact hg.2 u v h.1.ne
  · exact mul_zero N

theorem HasIntGains.quality_le_iff (hg : G.HasIntGains γ N fun u v => g u v)
    {P Q : Partition (Fin n)} : G.quality γ P ≤ G.quality γ Q ↔ blockSum g P ≤ blockSum g Q := by
  rw [← Int.cast_le (R := ℝ), ← hg.quality, ← hg.quality, mul_le_mul_iff_right₀ hg.1,
    sub_le_sub_iff_right]

/-- **The optimal partition of a small graph**: `partitionBy f` is the only optimal partition when
every other partition that `search` goes through has a smaller pair sum. The labels `c` number the
communities in the order of their first nodes. -/
theorem HasIntGains.isOptimal_iff (hg : G.HasIntGains γ N fun u v => g u v) {β : Type*}
    [DecidableEq β] {f : Fin n → β} {c : ℕ → ℕ} (hc : ∀ u v : Fin n, c u = c v ↔ f u = f v)
    (h : search (fun l t => decide (t < pairSum g c n) || l == labels c n) (rows g 0 n) 0 [] 0 =
      true) {P : Partition (Fin n)} : IsOptimal G γ P ↔ P = partitionBy f := by
  have hB : blockSum g (partitionBy f) = pairSum g c n := blockSum_eq_pairSum g fun u v => by
    rw [hc, part_partitionBy_eq_iff]
  have key : ∀ Q : Partition (Fin n),
      Q = partitionBy f ∨ blockSum g Q < blockSum g (partitionBy f) := fun Q => by
    obtain ⟨c', hc', hp⟩ := exists_of_search h Q
    rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    rcases hp with hp | hp
    · exact Or.inr (hB ▸ hp)
    · refine Or.inl (partition_ext fun u v => ?_)
      rw [← hc' u v, eq_of_labels_eq hp u u.2, eq_of_labels_eq hp v v.2, hc,
        part_partitionBy_eq_iff]
  constructor
  · intro hP
    exact (key P).resolve_right fun h => h.not_ge (hg.quality_le_iff.1 (hP _))
  · rintro rfl Q
    refine hg.quality_le_iff.2 ?_
    rcases key Q with rfl | h
    exacts [le_rfl, h.le]

end Search

end Graph

end Leiden

end
