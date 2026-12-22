module

public import Leiden.Guarantees.Asymptotic
public import Leiden.Louvain.Checker
public import Leiden.Louvain.Guarantees
public import Leiden.Reachability.IntegerGains

/-! # The guarantees that fail

Small unweighted graphs that separate the properties of Appendix D from one another, and the
guarantees of one phase or iteration of the Leiden algorithm from the later ones. -/

@[expose] public section

open Finset

universe u

noncomputable section

namespace Leiden

/-- The path 0, 1, 2. -/
abbrev path3 : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}

/-- The path 3, 0, 2, 1. -/
abbrev path4 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 3), s(0, 2), s(1, 2)}

/-- The triangle 0, 2, 3 with the edge from 0 to 1. -/
abbrev paw : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(2, 3)}

section UnweightedGraphs

variable {n : ℕ} {E : Set (Sym2 (Fin n))} [DecidableRel (SimpleGraph.fromEdgeSet E).Adj]
  {F : Finset (Sym2 (Fin n))}

private theorem weight_fromEdgeSet (hF : ∀ e, e ∈ E ↔ e ∈ F) {u v : Fin n} (h : u ≠ v) :
    (unweighted (SimpleGraph.fromEdgeSet E)).weight s(u, v) = if s(u, v) ∈ F then 1 else 0 := by
  simp [unweighted, cpm, h, hF]

/-- The gains of an unweighted graph, multiplied by `N`: `a = N (1 - γ)` for the edges, and
`b = - N γ` for the other pairs of nodes. -/
private theorem hasIntGains_fromEdgeSet (hF : ∀ e, e ∈ E ↔ e ∈ F) {γ N : ℝ} {a b : ℤ} (hN : 0 < N)
    (ha : N * (1 - γ) = a) (hb : -(N * γ) = b) :
    (unweighted (SimpleGraph.fromEdgeSet E)).HasIntGains γ N
      fun u v => if s(u, v) ∈ F then a else b := by
  refine ⟨hN, fun u v h => ?_⟩
  rw [weight_fromEdgeSet hF h]
  simp only [unweighted, cpm]
  split_ifs
  · rw [← ha]; ring
  · rw [← hb]; ring

end UnweightedGraphs

section Runs

variable {n : ℕ} {G : Graph (Fin n)} {γ N : ℝ} {g : Fin n → Fin n → ℤ}

/-- Two nodes `u` and `w` that are a community are subpartition `γ`-dense when their gain is
nonnegative. -/
private theorem subpartitionDenseSet_pair (hg : G.HasIntGains γ N g) {P : Partition (Fin n)}
    {u w : Fin n} (huw : u ≠ w) (hP : {u} ∪ {w} ∈ P.parts) (h : 0 ≤ g u w) (h' : 0 ≤ g w u) :
    SubpartitionDenseSet G γ P ({u} ∪ {w}) := by
  have h1 : 0 ≤ G.excess γ {u} {w} := by
    rw [hg.excess_nonneg_iff (disjoint_singleton.2 huw)]; simpa using h
  have h2 : 0 ≤ G.excess γ {w} {u} := by
    rw [hg.excess_nonneg_iff (disjoint_singleton.2 huw.symm)]; simpa using h'
  have h3 : ({u} ∪ {w} : Finset (Fin n)) \ {u} = {w} := by
    rw [union_sdiff_left, sdiff_eq_self_of_disjoint (disjoint_singleton.2 huw.symm)]
  have h4 : ({u} ∪ {w} : Finset (Fin n)) \ {w} = {u} := by
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint (disjoint_singleton.2 huw)]
  refine .union (.single u ?_) (.single w ?_) (disjoint_singleton.2 huw) (sub_nonneg.1 h1) ?_
  · rw [G.delta_empty γ hP subset_union_left, h3]
    exact neg_nonpos.2 h1
  · rw [G.delta_empty γ hP subset_union_right, h4]
    exact neg_nonpos.2 h2
  · rw [G.delta_empty γ hP Subset.rfl, sdiff_self, bot_eq_empty, G.excess_empty_right, neg_zero]

/-- An evaluation of `v` by `MoveNodesFast` that leaves `v` in its community. -/
private theorem fastStep_stay (hg : G.HasIntGains γ N g) {f : Fin n → ℕ} {v : Fin n}
    {Q : List (Fin n)} (h : 0 ≤ Graph.labelGain g f v (f v) ∧
      ∀ x, Graph.labelGain g f v (f x) ≤ Graph.labelGain g f v (f v)) :
    FastStep G γ (partitionBy f, v :: Q) (partitionBy f, Q) :=
  .stay (hg.part_mem_bestCommunities h.1 h.2) (by rw [hg.delta_pos_iff]; exact lt_irrefl _)

/-- An evaluation of `v` by `MoveNodesFast` that moves `v` to the community of `u`, when no
neighbour of `v` has to be visited again. -/
private theorem fastStep_move (hg : G.HasIntGains γ N g) {f f' : Fin n → ℕ} {v : Fin n}
    {Q : List (Fin n)} (u : Fin n) (h : 0 ≤ Graph.labelGain g f v (f u) ∧
      (∀ x, Graph.labelGain g f v (f x) ≤ Graph.labelGain g f v (f u)) ∧
      Graph.labelGain g f v (f v) < Graph.labelGain g f v (f u) ∧ f' = Function.update f v (f u))
    (hQ : ∀ x, x ≠ v → 0 < G.weight s(x, v) → f x = f u ∨ x ∈ Q) :
    FastStep G γ (partitionBy f, v :: Q) (partitionBy f', Q) := by
  obtain ⟨h0, h1, h2, rfl⟩ := h
  have hN : [] ∈ orders (toVisit G v ((partitionBy f).part u) Q) := by
    refine mem_orders.2 ⟨List.nodup_nil, fun x => iff_of_false List.not_mem_nil fun hx => ?_⟩
    obtain ⟨-, hw, hx, hxQ⟩ := mem_filter.1 hx
    rw [mem_insert, mem_part_partitionBy, not_or] at hx
    exact (hQ x hx.1 hw).elim hx.2 hxQ
  have := FastStep.move (hg.part_mem_bestCommunities h0 h1) (hg.delta_pos_iff.2 h2) hN
  rwa [List.append_nil, move_partitionBy] at this

/-- The visit of `v` by `MergeNodesSubset(G, P, S)` that merges `v` with the community of `u`. -/
private theorem mergeStep_part (hg : G.HasIntGains γ N g) {S : Finset (Fin n)}
    {f f' : Fin n → ℕ} {v : Fin n} (u : Fin n) (h : (∀ x, f x = f v → x = v) ∧
      (∀ x, f x = f u → x ∈ S) ∧ Graph.labelGain g f v (f v) ≤ Graph.labelGain g f v (f u) ∧
      0 ≤ ∑ x with f x = f u, ∑ y ∈ S \ ({x | f x = f u} : Finset (Fin n)), g x y ∧
      f' = Function.update f v (f u)) :
    MergeStep G γ S v (partitionBy f) (partitionBy f') := by
  obtain ⟨h0, hS, h1, h2, rfl⟩ := h
  refine Or.inl ⟨?_, (partitionBy f).part u, ?_, hg.delta_nonneg_iff.2 h1,
    (move_partitionBy f v u).symm⟩
  · have : (partitionBy f).part v = {v} := by
      ext x
      rw [mem_part_partitionBy, mem_singleton]
      exact ⟨h0 x, fun h => h ▸ rfl⟩
    exact this ▸ part_mem' _ v
  · have hS' : (partitionBy f).part u ⊆ S := fun x hx => hS x ((mem_part_partitionBy f).1 hx)
    classical
    rw [targets, mem_filter]
    refine ⟨part_mem' _ u, hS', ?_⟩
    rw [G.wellConnected_iff γ hS', part_partitionBy, hg.excess_nonneg_iff disjoint_sdiff]
    exact h2

/-- The order `l` visits the well connected nodes of `S`, when all its nodes are. -/
private theorem mem_orders_candidates (hg : G.HasIntGains γ N g) {S : Finset (Fin n)}
    {l : List (Fin n)} (hl : l.Nodup) (h : ∀ v, v ∈ l ↔ v ∈ S)
    (h' : ∀ v ∈ S, 0 ≤ ∑ y ∈ S \ {v}, g v y) : l ∈ orders (candidates G γ S) := by
  refine mem_orders.2 ⟨hl, fun v => (h v).trans ?_⟩
  classical
  refine ⟨fun hv => mem_filter.2 ⟨hv, ?_⟩, fun hv => (mem_filter.1 hv).1⟩
  rw [G.wellConnected_iff γ (singleton_subset_iff.2 hv), hg.excess_nonneg_iff disjoint_sdiff,
    sum_singleton]
  exact h' v hv

/-- Two communities have a nonpositive excess when the sums of the gains between them are. -/
private theorem separated_partitionBy (hg : G.HasIntGains γ N g) {f : Fin n → ℕ}
    (h : ∀ u v, f u ≠ f v → ∑ x with f x = f u, ∑ y with f y = f v, g x y ≤ 0) :
    Separated G γ (partitionBy f) := by
  refine separated_iff.2 fun C hC D hD hCD => ?_
  obtain ⟨u, rfl⟩ := (mem_parts_partitionBy _).1 hC
  obtain ⟨v, rfl⟩ := (mem_parts_partitionBy _).1 hD
  have huv : f u ≠ f v := fun e => hCD (by rw [e])
  have h1 := hg.excess (S := ({x | f x = f u} : Finset (Fin n)))
    (T := ({x | f x = f v} : Finset (Fin n))) (disjoint_filter.2 fun x _ h h' => huv (h ▸ h'))
  have h2 : N * G.excess γ ({x | f x = f u} : Finset (Fin n)) ({x | f x = f v} : Finset (Fin n)) ≤
      0 := by
    rw [h1]
    exact_mod_cast h u v huv
  exact nonpos_of_mul_nonpos_right h2 hg.1

/-- When the refinement keeps the communities that the local moving phase found, and no two of them
should be merged, the iteration returns them. -/
private theorem iteration_of_refine {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V}
    {P P₁ : Partition V} (h : MoveNodesFast G γ P P₁) (hdone : #P₁.parts ≠ Fintype.card V)
    (hR : RefinePartition G γ P₁ P₁) (hs : Separated G γ P₁) : LeidenIteration γ G P P₁ := by
  have hm : maintain P₁ P₁ = ⊥ := flatten_injective (by rw [flatten_maintain le_rfl, flatten_bot])
  obtain ⟨Q, hQ⟩ := exists_moveNodesFast (G.aggregate P₁) γ ⊥
  obtain rfl := hs.aggregate_bot.2.eq_of_moveNodesFast hQ
  have h1 := LeidenIteration.aggregate h hdone hR (Q := ⊥)
    (by rw [hm]; exact .done hQ card_parts_bot)
  rwa [flatten_bot] at h1

end Runs

/-- **A connected community need not be `γ`-connected** (`connected-not-gamma`): the path of three
nodes for `γ = 3/5`. -/
theorem connected_not_connectedSet [DecidableRel path3.Adj] :
    IsConnected (unweighted path3) univ ∧ ¬ ConnectedSet (unweighted path3) (3 / 5) univ := by
  have hF : ∀ e, e ∈ ({s(0, 1), s(1, 2)} : Set (Sym2 (Fin 3))) ↔
      e ∈ ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) := by simp
  constructor
  · -- the path is `γ`-connected for `γ = 1/2`
    have hg := hasIntGains_fromEdgeSet hF (γ := 1 / 2) (N := 2) (a := 1) (b := -1) two_pos
      (by norm_num) (by norm_num)
    have h1 : ConnectedSet (unweighted path3) (1 / 2) ({0} ∪ {1}) :=
      .union (.single 0) (.single 1) (by decide)
        (sub_nonneg.1 ((hg.excess_nonneg_iff (by decide)).2 (by decide)))
    have h2 : ConnectedSet (unweighted path3) (1 / 2) ({0} ∪ {1} ∪ {2}) :=
      .union h1 (.single 2) (by decide)
        (sub_nonneg.1 ((hg.excess_nonneg_iff (by decide)).2 (by decide)))
    rw [show ({0} ∪ {1} ∪ {2} : Finset (Fin 3)) = univ by decide] at h2
    exact h2.isConnected (fun _ => one_pos) (by norm_num)
  · -- the `γ`-connected sets are the single nodes and the two edges
    have hg := hasIntGains_fromEdgeSet hF (γ := 3 / 5) (N := 5) (a := 2) (b := -3) (by norm_num)
      (by norm_num) (by norm_num)
    have key : ∀ S, ConnectedSet (unweighted path3) (3 / 5) S →
        S ∈ ({{0}, {1}, {2}, {0, 1}, {1, 2}} : Finset (Finset (Fin 3))) := by
      intro S hS
      induction hS with
      | single v => revert v; decide
      | @union R T hR' hT' hRT h hR hT =>
        have h' := (hg.excess_nonneg_iff hRT).1 (sub_nonneg.2 h)
        clear h hR' hT'
        revert hR hT hRT h'
        revert R T
        decide +kernel
    exact fun h => absurd (key _ h) (by decide)

/-- **Subpartition `γ`-density does not imply node optimality** (`subpartition-not-node`): in the
partition `{0, 1}, {2, 3}` of the triangle 0, 2, 3 with the edge from 0 to 1, node 0 should move,
for `γ = 1/2`. -/
theorem subpartitionDense_not_nodeOptimal [DecidableRel paw.Adj] : ∃ P : Partition (Fin 4),
    (∀ C ∈ P.parts, SubpartitionDenseSet (unweighted paw) (1 / 2) P C) ∧
      ¬ NodeOptimal (unweighted paw) (1 / 2) P := by
  have hg := hasIntGains_fromEdgeSet
    (E := ({s(0, 1), s(0, 2), s(0, 3), s(2, 3)} : Set (Sym2 (Fin 4))))
    (F := {s(0, 1), s(0, 2), s(0, 3), s(2, 3)}) (by simp) (γ := 1 / 2) (N := 2) (a := 1) (b := -1)
    two_pos (by norm_num) (by norm_num)
  refine ⟨partitionBy ![0, 0, 1, 1], fun C hC => ?_, fun h => ?_⟩
  · obtain ⟨v, hv⟩ := (mem_parts_partitionBy _).1 hC
    have hC' : C = {0} ∪ {1} ∨ C = {2} ∪ {3} := by
      rw [hv]; clear hv; revert v; decide
    rcases hC' with rfl | rfl
    · exact subpartitionDenseSet_pair hg (by decide) hC (by decide) (by decide)
    · exact subpartitionDenseSet_pair hg (by decide) hC (by decide) (by decide)
  · have h1 := h 0 _ (mem_insert_of_mem (part_mem' _ 2))
    rw [← not_lt, hg.delta_pos_iff] at h1
    exact h1 (by decide)

private theorem path4_hasIntGains [DecidableRel path4.Adj] :
    (unweighted path4).HasIntGains (1 / 3) 3 fun u v =>
      if s(u, v) ∈ ({s(0, 3), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 4))) then 2 else -1 :=
  hasIntGains_fromEdgeSet (by simp) (by norm_num) (by norm_num) (by norm_num)

/-- From single nodes, `MoveNodesFast` may return the partition `{0, 2, 3}, {1}` of the path 3, 0,
2, 1, for `γ = 1/3`. -/
private theorem path4_moveNodesFast [DecidableRel path4.Adj] :
    MoveNodesFast (unweighted path4) (1 / 3) ⊥ (partitionBy ![2, 1, 2, 2]) := by
  have hg := path4_hasIntGains
  have hw : ∀ x v : Fin 4, x ≠ v → 0 < (unweighted path4).weight s(x, v) →
      s(x, v) ∈ ({s(0, 3), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 4))) := fun x v hxv h => by
    rw [weight_fromEdgeSet (F := {s(0, 3), s(0, 2), s(1, 2)}) (by simp) hxv] at h
    by_contra hn
    rw [ite_eq_right hn] at h
    exact h.false
  refine ⟨[0, 2, 3, 1], mem_orders.2 (by decide), ?_⟩
  rw [← partitionBy_eq_bot (f := ![0, 1, 2, 3]) (by decide)]
  -- node 0 joins node 2, node 2 stays, node 3 joins nodes 0 and 2, node 1 stays
  have h0 : FastStep (unweighted path4) (1 / 3) (partitionBy ![0, 1, 2, 3], [0, 2, 3, 1])
      (partitionBy ![2, 1, 2, 3], [2, 3, 1]) :=
    fastStep_move hg 2 (by decide) fun x hx h => by
      have h' := hw x _ hx h
      clear h
      revert x
      decide
  have h2 : FastStep (unweighted path4) (1 / 3) (partitionBy ![2, 1, 2, 3], [2, 3, 1])
      (partitionBy ![2, 1, 2, 3], [3, 1]) := fastStep_stay hg (by decide)
  have h3 : FastStep (unweighted path4) (1 / 3) (partitionBy ![2, 1, 2, 3], [3, 1])
      (partitionBy ![2, 1, 2, 2], [1]) :=
    fastStep_move hg 2 (by decide) fun x hx h => by
      have h' := hw x _ hx h
      clear h
      revert x
      decide
  have h1 : FastStep (unweighted path4) (1 / 3) (partitionBy ![2, 1, 2, 2], [1])
      (partitionBy ![2, 1, 2, 2], []) := fastStep_stay hg (by decide)
  exact .head h0 (.head h2 (.head h3 (.single h1)))

/-- In the partition `{0, 2, 3}, {1}` of the path 3, 0, 2, 1, node 2 should move, for `γ = 1/3`. -/
private theorem path4_not_nodeOptimal [DecidableRel path4.Adj] :
    ¬ NodeOptimal (unweighted path4) (1 / 3) (partitionBy ![2, 1, 2, 2]) := fun h => by
  have h1 := h 2 _ (mem_insert_of_mem (part_mem' _ 1))
  rw [← not_lt, path4_hasIntGains.delta_pos_iff] at h1
  exact h1 (by decide)

/-- **`MoveNodesFast` need not return a node optimal partition** (`fast-not-optimal`), even from
single nodes: the path 3, 0, 2, 1 for `γ = 1/3`. -/
theorem moveNodesFast_not_nodeOptimal [DecidableRel path4.Adj] : ∃ P : Partition (Fin 4),
    MoveNodesFast (unweighted path4) (1 / 3) ⊥ P ∧ ¬ NodeOptimal (unweighted path4) (1 / 3) P :=
  ⟨_, path4_moveNodesFast, path4_not_nodeOptimal⟩

/-- **An iteration of the Leiden algorithm need not return a node optimal partition**
(`iteration-not-optimal`), even from single nodes: the path 3, 0, 2, 1 for `γ = 1/3`. -/
theorem leidenIteration_not_nodeOptimal [DecidableRel path4.Adj] : ∃ P : Partition (Fin 4),
    LeidenIteration (1 / 3) (unweighted path4) ⊥ P ∧
      ¬ NodeOptimal (unweighted path4) (1 / 3) P := by
  have hg := path4_hasIntGains
  have hP : (partitionBy ![2, 1, 2, 2] : Partition (Fin 4)).parts = {{0, 2, 3}, {1}} := by
    ext A
    rw [mem_parts_partitionBy, mem_insert, mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      revert v
      decide
    · rintro (rfl | rfl)
      exacts [⟨0, by decide⟩, ⟨1, by decide⟩]
  refine ⟨_, iteration_of_refine path4_moveNodesFast (by rw [hP]; decide) ?_
    (separated_partitionBy hg (by decide)), path4_not_nodeOptimal⟩
  -- the refinement merges node 0 with node 2, and then node 3 with them
  have h0 : MergeStep (unweighted path4) (1 / 3) {0, 2, 3} 0 (partitionBy ![0, 1, 2, 3])
      (partitionBy ![2, 1, 2, 3]) := mergeStep_part hg 2 (by decide)
  have h3 : MergeStep (unweighted path4) (1 / 3) {0, 2, 3} 3 (partitionBy ![2, 1, 2, 3])
      (partitionBy ![2, 1, 2, 2]) := mergeStep_part hg 2 (by decide)
  have h1 : MergeStep (unweighted path4) (1 / 3) {1} 1 (partitionBy ![2, 1, 2, 2])
      (partitionBy ![2, 1, 2, 2]) := mergeStep_part hg 1 (by decide)
  refine ⟨[{0, 2, 3}, {1}], mem_orders.2 ⟨by decide, by simp [hP]⟩, _,
    ⟨[0, 3, 2], mem_orders_candidates hg (by decide) (by decide) (by decide), ?_⟩, _,
    ⟨[1], mem_orders_candidates hg (by decide) (by decide) (by decide), _, h1, rfl⟩, rfl⟩
  rw [← partitionBy_eq_bot (f := ![0, 1, 2, 3]) (by decide)]
  refine ⟨_, h0, _, h3, _, Or.inr ⟨?_, rfl⟩, rfl⟩
  rw [hP]
  decide

section Path

variable [DecidableRel path4.Adj]

/-- The gains of the path 3, 0, 2, 1 for `γ = 3/10`, multiplied by `10`. -/
private theorem path4_hasIntGains' : (unweighted path4).HasIntGains (3 / 10) 10 fun u v =>
    if s(u, v) ∈ ({s(0, 3), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 4))) then 7 else -3 :=
  hasIntGains_fromEdgeSet (by simp) (by norm_num) (by norm_num) (by norm_num)

omit [DecidableRel path4.Adj] in
private theorem parts_path4 : (partitionBy ![2, 2, 2, 2] : Partition (Fin 4)).parts = {univ} :=
  parts_partitionBy_const (by decide)

/-- When the local moving phase returns one community, so may the iteration: the refinement can
merge node 0 with node 2, then node 3, then node 1. -/
private theorem path4_iteration {P : Partition (Fin 4)}
    (h : MoveNodesFast (unweighted path4) (3 / 10) P (partitionBy ![2, 2, 2, 2])) :
    LeidenIteration (3 / 10) (unweighted path4) P (partitionBy ![2, 2, 2, 2]) := by
  have hg := path4_hasIntGains'
  refine iteration_of_refine h (by rw [parts_path4]; decide) ?_
    (separated_partitionBy hg (by decide))
  refine ⟨[univ], mem_orders.2 ⟨List.nodup_singleton _, by simp [parts_path4]⟩, _,
    ⟨[0, 3, 1, 2], mem_orders_candidates hg (by decide) (by decide) (by decide), ?_⟩, rfl⟩
  rw [← partitionBy_eq_bot (f := ![0, 1, 2, 3]) (by decide)]
  have h0 : MergeStep (unweighted path4) (3 / 10) univ 0 (partitionBy ![0, 1, 2, 3])
      (partitionBy ![2, 1, 2, 3]) := mergeStep_part hg 2 (by decide)
  have h3 : MergeStep (unweighted path4) (3 / 10) univ 3 (partitionBy ![2, 1, 2, 3])
      (partitionBy ![2, 1, 2, 2]) := mergeStep_part hg 2 (by decide)
  have h1 : MergeStep (unweighted path4) (3 / 10) univ 1 (partitionBy ![2, 1, 2, 2])
      (partitionBy ![2, 2, 2, 2]) := mergeStep_part hg 2 (by decide)
  refine ⟨_, h0, _, h3, _, h1, _, Or.inr ⟨?_, rfl⟩, rfl⟩
  rw [parts_path4]
  decide

/-- An iteration may keep the partition of the path into one community. -/
private theorem path4_stable : LeidenIteration (3 / 10) (unweighted path4)
    (partitionBy ![2, 2, 2, 2]) (partitionBy ![2, 2, 2, 2]) := by
  -- the partition is node optimal, so the local moving phase keeps it
  have hn : NodeOptimal (unweighted path4) (3 / 10) (partitionBy ![2, 2, 2, 2]) :=
    path4_hasIntGains'.nodeOptimal (by decide)
  obtain ⟨P₁, h₁⟩ := exists_moveNodesFast (unweighted path4) (3 / 10) (partitionBy ![2, 2, 2, 2])
  obtain rfl := hn.eq_of_moveNodesFast h₁
  exact path4_iteration h₁

/-- The partition of the path into one community is not subset optimal: `{0, 3}` should be split
off. -/
private theorem path4_delta : 0 < (unweighted path4).delta (3 / 10)
    (partitionBy ![2, 2, 2, 2]) {0, 3} ∅ := by
  rw [Graph.delta_empty _ _ (parts_path4 ▸ mem_singleton_self _) (subset_univ _), neg_pos,
    ← not_le, path4_hasIntGains'.excess_nonneg_iff disjoint_sdiff]
  decide

/-- **After a stable iteration, the Leiden algorithm may still improve the partition**
(`stable-improvable`): on the path 3, 0, 2, 1 for `γ = 3/10`, an iteration may keep the partition
into one community, and may also improve it. -/
theorem stable_improvable : ∃ P P' : Partition (Fin 4), #P.parts = 1 ∧
    LeidenIteration (3 / 10) (unweighted path4) P P ∧
      LeidenIteration (3 / 10) (unweighted path4) P P' ∧ P' ≠ P := by
  obtain ⟨P', hP', hne⟩ := exists_leidenIteration_ne (G := unweighted path4) (γ := 3 / 10)
    (P := partitionBy ![2, 2, 2, 2]) fun h => path4_delta.not_ge
      (h univ (parts_path4 ▸ mem_singleton_self _) {0, 3} (subset_univ _) ∅ (mem_insert_self _ _))
  exact ⟨_, P', by rw [parts_path4, card_singleton], path4_stable, hP', hne⟩

/-- **When the Leiden algorithm finds no subcommunities, splitting may still increase the quality**
(`split-missed`): on the path 3, 0, 2, 1 for `γ = 3/10`, it may return one community from single
nodes, in a first iteration and in a stable second one, although another partition is better. The
paper says it for modularity; the example is for the Constant Potts Model. -/
theorem split_missed : ∃ P Q : Partition (Fin 4), #P.parts = 1 ∧
    LeidenIteration (3 / 10) (unweighted path4) ⊥ P ∧
      LeidenIteration (3 / 10) (unweighted path4) P P ∧
        (unweighted path4).quality (3 / 10) P < (unweighted path4).quality (3 / 10) Q := by
  have hg := path4_hasIntGains'
  have hw : ∀ x v : Fin 4, x ≠ v → 0 < (unweighted path4).weight s(x, v) →
      s(x, v) ∈ ({s(0, 3), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 4))) := fun x v hxv h => by
    rw [weight_fromEdgeSet (F := {s(0, 3), s(0, 2), s(1, 2)}) (by simp) hxv] at h
    by_contra hn
    rw [ite_eq_right hn] at h
    exact h.false
  refine ⟨partitionBy ![2, 2, 2, 2], _, by rw [parts_path4, card_singleton],
    path4_iteration ⟨[0, 1, 3, 2], mem_orders.2 (by decide), ?_⟩, path4_stable,
    sub_pos.1 path4_delta⟩
  rw [← partitionBy_eq_bot (f := ![0, 1, 2, 3]) (by decide)]
  -- node 0 joins node 2, then nodes 1 and 3 join them, and node 2 stays
  have h0 : FastStep (unweighted path4) (3 / 10) (partitionBy ![0, 1, 2, 3], [0, 1, 3, 2])
      (partitionBy ![2, 1, 2, 3], [1, 3, 2]) :=
    fastStep_move hg 2 (by decide) fun x hx h => by
      have h' := hw x _ hx h
      clear h
      revert x
      decide
  have h1 : FastStep (unweighted path4) (3 / 10) (partitionBy ![2, 1, 2, 3], [1, 3, 2])
      (partitionBy ![2, 2, 2, 3], [3, 2]) :=
    fastStep_move hg 2 (by decide) fun x hx h => by
      have h' := hw x _ hx h
      clear h
      revert x
      decide
  have h3 : FastStep (unweighted path4) (3 / 10) (partitionBy ![2, 2, 2, 3], [3, 2])
      (partitionBy ![2, 2, 2, 2], [2]) :=
    fastStep_move hg 2 (by decide) fun x hx h => by
      have h' := hw x _ hx h
      clear h
      revert x
      decide
  have h2 : FastStep (unweighted path4) (3 / 10) (partitionBy ![2, 2, 2, 2], [2])
      (partitionBy ![2, 2, 2, 2], []) := fastStep_stay hg (by decide)
  exact .head h0 (.head h1 (.head h3 (.single h2)))

end Path

/-- The weights of one edge between nodes 0 and 1, next to the isolated node 2. -/
private def isolatedWeight (e : Sym2 (Fin 3)) : ℕ := if e = s(0, 1) then 1 else 0

/-- **For modularity, the Leiden algorithm may return a disconnected community when there is an
isolated node** (`isolated-disconnected`): the size of the node is its degree `0`, and an iteration
may keep it with two nodes joined by an edge, with the usual resolution `γ = 1`. -/
theorem leiden_disconnected_isolated : ∃ (w : Sym2 (Fin 3) → ℝ) (hw : ∀ e, 0 ≤ w e),
    0 < totalWeight w ∧ ∃ P : Partition (Fin 3),
      LeidenIteration (1 / (2 * totalWeight w)) (modularity w hw) P P ∧
        ∃ C ∈ P.parts, ¬ IsConnected (modularity w hw) C := by
  have hw : ∀ e, (0 : ℝ) ≤ isolatedWeight e := fun e => Nat.cast_nonneg _
  have hm : totalWeight (fun e => (isolatedWeight e : ℝ)) = 1 := by
    rw [totalWeight, ← Nat.cast_sum, show ∑ e, isolatedWeight e = 1 by decide +kernel, Nat.cast_one]
  have hs : ∀ v, (modularity _ hw).size v = (![1, 1, 0] v : ℕ) := fun v => by
    have h : ∀ v, (∑ u, isolatedWeight s(v, u)) + isolatedWeight s(v, v) = ![1, 1, 0] v := by
      decide +kernel
    rw [← h, modularity]
    push_cast
    rfl
  have hg : (modularity _ hw).HasIntGains
      (1 / (2 * totalWeight fun e => (isolatedWeight e : ℝ))) 2
      fun u v : Fin 3 => if s(u, v) = s(0, 1) then 1 else 0 := by
    have h : ∀ u v : Fin 3, u ≠ v → 2 * (isolatedWeight s(u, v) : ℤ) -
        (![1, 1, 0] u : ℕ) * (![1, 1, 0] v : ℕ) = if s(u, v) = s(0, 1) then 1 else 0 := by
      decide +kernel
    refine ⟨two_pos, fun u v huv => ?_⟩
    rw [hm, hs, hs]
    simp only [← h u v huv, modularity]
    push_cast
    ring
  have hP : (partitionBy ![1, 1, 1] : Partition (Fin 3)).parts = {univ} :=
    parts_partitionBy_const (by decide)
  have hn : NodeOptimal (modularity _ hw) _ (partitionBy ![1, 1, 1]) := hg.nodeOptimal (by decide)
  obtain ⟨P₁, h₁⟩ := exists_moveNodesFast (modularity _ hw)
    (1 / (2 * totalWeight fun e => (isolatedWeight e : ℝ))) (partitionBy ![1, 1, 1])
  obtain rfl := hn.eq_of_moveNodesFast h₁
  refine ⟨_, hw, by rw [hm]; exact one_pos, _, iteration_of_refine h₁ (by rw [hP]; decide) ?_
    (separated_partitionBy hg (by decide)), univ, hP ▸ mem_singleton_self _,
    Checker.not_isConnected_of_split (S := {2}) (mem_univ 2) (by decide) (mem_univ 0) (by decide)
      ?_⟩
  · -- the refinement merges node 0 with node 1, and then node 2 with them
    have h0 : MergeStep (modularity _ hw) _ univ 0 (partitionBy ![0, 1, 2])
        (partitionBy ![1, 1, 2]) := mergeStep_part hg 1 (by decide)
    have h2 : MergeStep (modularity _ hw) _ univ 2 (partitionBy ![1, 1, 2])
        (partitionBy ![1, 1, 1]) := mergeStep_part hg 1 (by decide)
    refine ⟨[univ], mem_orders.2 ⟨List.nodup_singleton _, by simp [hP]⟩, _,
      ⟨[0, 2, 1], mem_orders_candidates hg (by decide) (by decide) (by decide), ?_⟩, rfl⟩
    rw [← partitionBy_eq_bot (f := ![0, 1, 2]) (by decide)]
    refine ⟨_, h0, _, h2, _, Or.inr ⟨?_, rfl⟩, rfl⟩
    rw [hP]
    decide
  · have h : ∀ u : Fin 3, u ∈ ({2} : Finset (Fin 3)) → ∀ v : Fin 3, v ∉ ({2} : Finset (Fin 3)) →
        isolatedWeight s(u, v) = 0 := by decide +kernel
    intro u _ hu v _ hv
    simp only [modularity, h u hu v hv, Nat.cast_zero]

end Leiden

end
