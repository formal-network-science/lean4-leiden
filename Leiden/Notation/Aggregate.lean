module

public import Leiden.Notation.Move

/-! # Aggregate graphs

`flat 𝒞` is the set of the nodes of the communities in `𝒞`, the paper's `flat`. Edges, sizes and
changes of the quality in the aggregate graph are those of the flattened sets in the base graph
(`Graph.edges_aggregate`, `Graph.setSize_aggregate`, `Graph.delta_aggregate`), and so is the quality
of a partition (`Graph.quality_flatten`), which gives the property `H(G, P) = H(G', P')` that the
paper asks of a quality function (`Graph.quality_aggregate_bot`). -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem mem_part_iff {P : Partition V} {u v : V} : u ∈ P.part v ↔ P.part u = P.part v :=
  P.mem_part_iff_part_eq_part (mem_univ u) (mem_univ v)

theorem part_mem' (P : Partition V) (v : V) : P.part v ∈ P.parts := P.part_mem.2 (mem_univ v)

theorem mem_part_self' (P : Partition V) (v : V) : v ∈ P.part v := P.mem_part_self.2 (mem_univ v)

theorem part_eq {P : Partition V} {C : Finset V} {v : V} (hC : C ∈ P.parts) (h : v ∈ C) :
    P.part v = C := P.part_eq_of_mem hC h

/-- Two partitions are equal when the same nodes are together in both. -/
theorem partition_ext {P Q : Partition V}
    (h : ∀ u v, P.part u = P.part v ↔ Q.part u = Q.part v) : P = Q := by
  refine eq_of_parts_subset fun A hA => ?_
  obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hA
  have : A = Q.part v := by
    ext u
    rw [← part_eq hA hv, mem_part_iff, mem_part_iff, h]
  exact this ▸ part_mem' Q v

section PartitionBy

variable {β : Type*} [DecidableEq β] (f : V → β)

theorem mem_part_partitionBy {u v : V} : u ∈ (partitionBy f).part v ↔ f u = f v := by
  let : DecidableRel (Setoid.ker f) := fun u v => decEq (f u) (f v)
  rw [partitionBy, Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

theorem part_partitionBy (v : V) : (partitionBy f).part v = ({u | f u = f v} : Finset V) := by
  ext u
  simp [mem_part_partitionBy]

theorem part_partitionBy_eq_iff {u v : V} :
    (partitionBy f).part u = (partitionBy f).part v ↔ f u = f v := by
  rw [← mem_part_iff, mem_part_partitionBy]

theorem mem_parts_partitionBy {A : Finset V} :
    A ∈ (partitionBy f).parts ↔ ∃ v, A = ({u | f u = f v} : Finset V) := by
  constructor
  · intro hA
    obtain ⟨v, hv⟩ := (partitionBy f).nonempty_of_mem_parts hA
    exact ⟨v, by rw [← part_partitionBy, part_eq hA hv]⟩
  · rintro ⟨v, rfl⟩
    exact part_partitionBy f v ▸ part_mem' _ v

theorem partitionBy_part (P : Partition V) : partitionBy P.part = P :=
  partition_ext fun _ _ => part_partitionBy_eq_iff _

end PartitionBy

section Flat

variable {R : Partition V}

/-- The nodes of the communities of `𝒞`. -/
def flat (𝒞 : Finset R.parts) : Finset V := 𝒞.biUnion Subtype.val

theorem mem_flat {𝒞 : Finset R.parts} {v : V} : v ∈ flat 𝒞 ↔ community R v ∈ 𝒞 := by
  simp only [flat, mem_biUnion]
  constructor
  · rintro ⟨A, hA, hv⟩
    rwa [show community R v = A from Subtype.ext (part_eq A.2 hv)]
  · exact fun h => ⟨_, h, mem_part_self' R v⟩

theorem community_eq_iff {v : V} {A : R.parts} : community R v = A ↔ v ∈ A.1 :=
  ⟨fun h => h ▸ mem_part_self' R v, fun h => Subtype.ext (part_eq A.2 h)⟩

theorem community_surjective (R : Partition V) : Function.Surjective (community R) := fun A => by
  obtain ⟨v, hv⟩ := R.nonempty_of_mem_parts A.2
  exact ⟨v, community_eq_iff.2 hv⟩

@[simp] theorem flat_empty : flat (∅ : Finset R.parts) = ∅ := by simp [flat]

@[simp] theorem flat_singleton (A : R.parts) : flat {A} = A.1 := by simp [flat]

theorem flat_union (𝒞 𝒟 : Finset R.parts) : flat (𝒞 ∪ 𝒟) = flat 𝒞 ∪ flat 𝒟 := by
  ext v; simp [mem_flat]

theorem flat_sdiff (𝒞 𝒟 : Finset R.parts) : flat (𝒞 \ 𝒟) = flat 𝒞 \ flat 𝒟 := by
  ext v; simp [mem_flat]

theorem flat_subset_iff {𝒞 𝒟 : Finset R.parts} : flat 𝒞 ⊆ flat 𝒟 ↔ 𝒞 ⊆ 𝒟 := by
  constructor
  · intro h A hA
    obtain ⟨v, rfl⟩ := community_surjective R A
    exact mem_flat.1 (h (mem_flat.2 hA))
  · exact fun h v hv => mem_flat.2 (h (mem_flat.1 hv))

theorem flat_injective : Function.Injective (flat (R := R)) := fun _ _ h =>
  Subset.antisymm (flat_subset_iff.1 h.subset) (flat_subset_iff.1 h.symm.subset)

theorem disjoint_flat {𝒞 𝒟 : Finset R.parts} : Disjoint (flat 𝒞) (flat 𝒟) ↔ Disjoint 𝒞 𝒟 := by
  constructor
  · intro h
    rw [disjoint_left] at h ⊢
    intro A hA hA'
    obtain ⟨v, rfl⟩ := community_surjective R A
    exact h (mem_flat.2 hA) (mem_flat.2 hA')
  · intro h
    rw [disjoint_left] at h ⊢
    exact fun v hv hv' => h (mem_flat.1 hv) (mem_flat.1 hv')

theorem flat_nonempty {𝒞 : Finset R.parts} : (flat 𝒞).Nonempty ↔ 𝒞.Nonempty := by
  rw [← ne_empty_iff_nonempty, ← ne_empty_iff_nonempty, ne_eq, ne_eq, ← flat_injective.eq_iff,
    flat_empty]

end Flat

section Flatten

variable {R : Partition V}

theorem part_flatten (Q : Partition R.parts) (v : V) :
    (flatten R Q).part v = flat (Q.part (community R v)) := by
  ext u
  rw [flatten, mem_part_partitionBy, mem_flat, mem_part_iff]

theorem mem_parts_flatten {Q : Partition R.parts} {A : Finset V} :
    A ∈ (flatten R Q).parts ↔ ∃ 𝒞 ∈ Q.parts, flat 𝒞 = A := by
  constructor
  · intro hA
    obtain ⟨v, hv⟩ := (flatten R Q).nonempty_of_mem_parts hA
    exact ⟨_, part_mem' Q (community R v), by rw [← part_flatten, part_eq hA hv]⟩
  · rintro ⟨𝒞, h𝒞, rfl⟩
    obtain ⟨A, hA⟩ := Q.nonempty_of_mem_parts h𝒞
    obtain ⟨v, rfl⟩ := community_surjective R A
    exact part_eq h𝒞 hA ▸ part_flatten Q v ▸ part_mem' _ v

/-- `flat*(Q) = {flat(𝒞) | 𝒞 ∈ Q}`. -/
theorem parts_flatten (Q : Partition R.parts) : (flatten R Q).parts = Q.parts.image flat := by
  ext A
  rw [mem_parts_flatten, mem_image]

theorem flat_mem_insert_empty {Q : Partition R.parts} {𝒟 : Finset R.parts} :
    flat 𝒟 ∈ insert ∅ (flatten R Q).parts ↔ 𝒟 ∈ insert ∅ Q.parts := by
  rw [mem_insert, mem_insert, mem_parts_flatten, ← flat_empty, flat_injective.eq_iff]
  exact or_congr Iff.rfl ⟨fun ⟨𝒞, h, h'⟩ => flat_injective h' ▸ h, fun h => ⟨𝒟, h, rfl⟩⟩

theorem flatten_injective : Function.Injective (flatten R) := fun P Q h => by
  refine eq_of_parts_subset fun 𝒞 h𝒞 => ?_
  obtain ⟨𝒟, h𝒟, he⟩ := mem_parts_flatten.1 (h ▸ mem_parts_flatten.2 ⟨𝒞, h𝒞, rfl⟩)
  exact flat_injective he ▸ h𝒟

theorem card_parts_flatten (Q : Partition R.parts) : #(flatten R Q).parts = #Q.parts := by
  rw [parts_flatten, card_image_of_injective _ flat_injective]

/-- The singleton partition of the aggregate graph is the partition itself. -/
@[simp] theorem flatten_bot (R : Partition V) : flatten R ⊥ = R := by
  refine eq_of_parts_subset fun A hA => ?_
  obtain ⟨𝒞, h𝒞, rfl⟩ := mem_parts_flatten.1 hA
  obtain ⟨B, -, rfl⟩ := Finpartition.mem_bot_iff.1 h𝒞
  rw [flat_singleton]
  exact B.2

/-- Moving sets of nodes of the aggregate graph moves the flattened sets of the base graph. -/
theorem flatten_move (Q : Partition R.parts) (𝒮 𝒟 : Finset R.parts) :
    flatten R (move Q 𝒮 𝒟) = move (flatten R Q) (flat 𝒮) (flat 𝒟) := by
  rcases (𝒮 ∪ 𝒟).eq_empty_or_nonempty with h | h
  · obtain ⟨rfl, rfl⟩ := union_eq_empty.1 h
    simp [move_empty_empty]
  refine Partition.ext_parts fun A => ?_
  rw [mem_parts_move (by rw [← flat_union]; exact flat_nonempty.2 h), mem_parts_flatten,
    ← flat_union]
  constructor
  · rintro ⟨𝒞, h𝒞, rfl⟩
    rcases (mem_parts_move h).1 h𝒞 with rfl | ⟨ℬ, hℬ, hn, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨flat ℬ, mem_parts_flatten.2 ⟨ℬ, hℬ, rfl⟩, fun h => hn (flat_subset_iff.1 h),
        (flat_sdiff _ _).symm⟩
  · rintro (rfl | ⟨B, hB, hn, rfl⟩)
    · exact ⟨_, (mem_parts_move h).2 (Or.inl rfl), rfl⟩
    · obtain ⟨ℬ, hℬ, rfl⟩ := mem_parts_flatten.1 hB
      exact ⟨ℬ \ (𝒮 ∪ 𝒟), (mem_parts_move h).2 (Or.inr ⟨ℬ, hℬ, fun h => hn (flat_subset_iff.2 h),
        rfl⟩), flat_sdiff _ _⟩

end Flatten

section Maintain

variable {R P : Partition V}

/-- In a refinement `R` of `P`, a community of `R` is inside the community of `P` of its nodes. -/
theorem subset_part_of_le (h : R ≤ P) {A : Finset V} (hA : A ∈ R.parts) {v : V} (hv : v ∈ A) :
    A ⊆ P.part v := by
  obtain ⟨C, hC, hAC⟩ := h hA
  exact part_eq hC (hAC hv) ▸ hAC

theorem subset_iff_eq_part (h : R ≤ P) {A C : Finset V} (hA : A ∈ R.parts) (hC : C ∈ P.parts) {v : V}
    (hv : v ∈ A) : A ⊆ C ↔ P.part v = C :=
  ⟨fun h' => part_eq hC (h' hv), fun h' => h' ▸ subset_part_of_le h hA hv⟩

/-- Flattening the partition `maintain R P` gives back `P`. -/
theorem flatten_maintain (h : R ≤ P) : flatten R (maintain R P) = P := by
  refine partition_ext fun u v => ?_
  rw [part_flatten, part_flatten, flat_injective.eq_iff, maintain, part_partitionBy_eq_iff]
  have key : ∀ w, P.parts.filter (fun C => (community R w).1 ⊆ C) = {P.part w} := fun w => by
    ext C
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hC, h'⟩
      exact ((subset_iff_eq_part h (part_mem' R w) hC (mem_part_self' R w)).1 h').symm
    · rintro rfl
      exact ⟨part_mem' P w, subset_part_of_le h (part_mem' R w) (mem_part_self' R w)⟩
  rw [key, key, singleton_inj]

/-- `maintain R P = {{A ∈ R | A ⊆ C} | C ∈ P}`, the partition of line 9 of the pseudo-code of the
Leiden algorithm. -/
theorem parts_maintain (h : R ≤ P) :
    (maintain R P).parts = P.parts.image fun C => ({A | A.1 ⊆ C} : Finset R.parts) := by
  ext 𝒞
  rw [mem_image]
  have key : ∀ C ∈ P.parts, flat ({A | A.1 ⊆ C} : Finset R.parts) = C := fun C hC => by
    ext v
    rw [mem_flat, mem_filter_univ]
    refine (subset_iff_eq_part h (part_mem' R v) hC (mem_part_self' R v)).trans ?_
    exact ⟨fun h' => h' ▸ mem_part_self' P v, part_eq hC⟩
  constructor
  · intro h𝒞
    have h' : flat 𝒞 ∈ P.parts := by
      rw [← flatten_maintain h]
      exact mem_parts_flatten.2 ⟨𝒞, h𝒞, rfl⟩
    exact ⟨flat 𝒞, h', flat_injective (key _ h')⟩
  · rintro ⟨C, hC, rfl⟩
    rw [← flatten_maintain h] at hC
    obtain ⟨𝒞, h𝒞, rfl⟩ := mem_parts_flatten.1 hC
    rw [flatten_maintain h] at hC
    rwa [flat_injective (key _ hC)]

end Maintain

namespace Graph

variable (G : Graph V) (γ : ℝ) (R : Partition V)

theorem edges_aggregate (𝒞 𝒟 : Finset R.parts) :
    (G.aggregate R).edges 𝒞 𝒟 = G.edges (flat 𝒞) (flat 𝒟) := by
  rw [edges, edges]
  simp only [aggregate]
  rw [← sum_fiberwise_of_maps_to (s := ({e | ∃ u ∈ flat 𝒞, ∃ v ∈ flat 𝒟, s(u, v) = e} :
    Finset (Sym2 V))) (g := Sym2.map (community R))
    (t := ({e' | ∃ A ∈ 𝒞, ∃ B ∈ 𝒟, s(A, B) = e'} : Finset (Sym2 R.parts)))]
  · refine sum_congr rfl fun e' he' => ?_
    rw [filter_filter]
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, iff_and_self]
    rintro rfl
    induction e with | _ a b
    rw [mem_filter_univ, Sym2.map_mk, exists_mem_sym2_eq] at he'
    rw [exists_mem_sym2_eq]
    simpa only [mem_flat] using he'
  · intro e
    simp only [mem_filter, mem_univ, true_and]
    rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨_, mem_flat.1 hu, _, mem_flat.1 hv, rfl⟩

theorem setSize_aggregate (𝒞 : Finset R.parts) :
    (G.aggregate R).setSize 𝒞 = G.setSize (flat 𝒞) := by
  rw [setSize, setSize, flat, sum_biUnion]
  · rfl
  · exact fun A _ B _ h => disjoint_of_ne R A.2 B.2 fun e => h (Subtype.ext e)

theorem excess_aggregate (𝒞 𝒟 : Finset R.parts) :
    (G.aggregate R).excess γ 𝒞 𝒟 = G.excess γ (flat 𝒞) (flat 𝒟) := by
  rw [excess, excess, edges_aggregate, setSize_aggregate, setSize_aggregate]

theorem setQuality_aggregate (𝒞 : Finset R.parts) :
    (G.aggregate R).setQuality γ 𝒞 = G.setQuality γ (flat 𝒞) := by
  rw [setQuality, setQuality, edges_aggregate, setSize_aggregate]

/-- The quality of a partition of the aggregate graph is that of the flattened partition. -/
theorem quality_flatten (Q : Partition R.parts) :
    G.quality γ (flatten R Q) = (G.aggregate R).quality γ Q := by
  rw [quality_eq_sum, quality_eq_sum, parts_flatten, sum_image flat_injective.injOn]
  exact sum_congr rfl fun 𝒞 _ => (setQuality_aggregate G γ R 𝒞).symm

/-- **The property `H(G, P) = H(G', P')`** (`quality-aggregate`), which Appendix A asks of a quality
function: a partition has the same quality in the graph as the partition into single nodes has in the
aggregate graph. -/
theorem quality_aggregate_bot : (G.aggregate R).quality γ ⊥ = G.quality γ R := by
  rw [← quality_flatten, flatten_bot]

theorem delta_aggregate (Q : Partition R.parts) (𝒮 𝒟 : Finset R.parts) :
    (G.aggregate R).delta γ Q 𝒮 𝒟 = G.delta γ (flatten R Q) (flat 𝒮) (flat 𝒟) := by
  rw [delta, delta, ← flatten_move, quality_flatten, quality_flatten]

end Graph

end Leiden

end
