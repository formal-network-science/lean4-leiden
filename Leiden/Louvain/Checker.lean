module

public import Leiden.Louvain.Guarantees

/-! # Checking a run of the Louvain algorithm

A run on a concrete graph is checked by integer arithmetic. The nodes are numbered from `0`, a
partition is given by a label for each node, and `A u v` is the excess `E(u, v) - γ ‖u‖ ‖v‖` of two
different nodes, multiplied by a positive number that makes it an integer. When a node `v` moves
from its community `C` to `D`, the quality changes by the sum of `A v u` over `D` minus the sum over
`C - v`, up to this number, so all the choices of `MoveNodes` are comparisons of such sums
(`score`).

`checkRound`, `checkOptimal` and `checkSeparated` are Boolean functions on these data, and
`Model.visit_of_check`, `Model.nodeOptimal_of_check` and `Model.separated_of_check` say what they
establish. A `Model` allows excesses that depend on a parameter `t` in `[0, 1]` as
`(1 - t) A + t B`: comparisons that hold for `A` and for `B` hold for every `t`. `Model.aggregate`
is the model of an aggregate graph.

Graphs are given by the list of their edges (`edgeWeight`), and `isConnected_of_attached` and
`not_isConnected_of_split` decide whether a set of nodes is connected. -/

@[expose] public section

open Finset

universe u

namespace Leiden.Checker

/-! ### The computations -/

/-- The sum of `a u` over the nodes `u < n` with the label `d`. -/
def score (a : ℕ → ℤ) (L : ℕ → ℕ) (d : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => bif (L k).beq d then a k + score a L d k else score a L d k

/-- Whether `p k` for all `k < n`. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => p k && allBelow p k

/-- Whether the label `c` has the highest score of all labels, and at least the score `0` of the
empty community. -/
def isBest (a : ℕ → ℤ) (L : ℕ → ℕ) (n c : ℕ) : Bool :=
  decide (0 ≤ score a L c n) && allBelow (fun d => decide (score a L d n ≤ score a L c n)) n

/-- Whether visiting the nodes of the list in order, each one taking the label next to it, is a
round of `MoveNodes` from the labels `L` to the labels `L'`: each label is a best one, and a node
only changes its label for a strictly better one. -/
def checkRound (A : ℕ → ℕ → ℤ) {n : ℕ} : (ℕ → ℕ) → List (Fin n × ℕ) → (ℕ → ℕ) → Bool
  | L, [], L' => allBelow (fun u => (L u).beq (L' u)) n
  | L, (v, c) :: r, L' => c.blt n && isBest (A v) L n c &&
      (c.beq (L v) || decide (score (A v) L (L v) n < score (A v) L c n)) &&
      checkRound A (fun u => bif u.beq v then c else L u) r L'

/-- Whether each node has a best label. -/
def checkOptimal (A : ℕ → ℕ → ℤ) (n : ℕ) (L : ℕ → ℕ) : Bool :=
  allBelow (fun v => isBest (A v) L n (L v)) n

/-- `∑ A u v` over the nodes `u` with the label `c` and the nodes `v` with the label `d`. -/
def pairScore (A : ℕ → ℕ → ℤ) (n : ℕ) (L : ℕ → ℕ) (c d : ℕ) : ℤ :=
  score (fun u => score (A u) L d n) L c n

/-- Whether merging the nodes with two different labels is never a gain. -/
def checkSeparated (A : ℕ → ℕ → ℤ) (n : ℕ) (L : ℕ → ℕ) : Bool :=
  allBelow (fun c => allBelow (fun d => c.beq d || decide (pairScore A n L c d ≤ 0)) n) n

theorem allBelow_iff {p : ℕ → Bool} {n : ℕ} : allBelow p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h2 k hk
      · exact h1
    · exact fun h => ⟨h n n.lt_succ_self, fun k hk => h k (hk.trans n.lt_succ_self)⟩

theorem score_eq_sum (a : ℕ → ℤ) (L : ℕ → ℕ) (d n : ℕ) :
    score a L d n = ∑ u : Fin n, if L u = d then a u else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun u => if L u = d then a u else 0)]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [score, sum_range_succ, ← ih]
    by_cases h : L n = d
    · simp [h, add_comm]
    · simp [h]

theorem isBest_iff {a : ℕ → ℤ} {L : ℕ → ℕ} {n c : ℕ} :
    isBest a L n c = true ↔ 0 ≤ score a L c n ∧ ∀ d < n, score a L d n ≤ score a L c n := by
  simp [isBest, allBelow_iff]

/-! ### What the computations establish -/

variable {V : Type u} [Fintype V] [DecidableEq V]

variable {n : ℕ} (node : Fin n ≃ V)

/-- The partition of the nodes by their labels. -/
def labelled (L : ℕ → ℕ) : Partition V := partitionBy fun x => L (node.symm x)

/-- The nodes with the label `d`. -/
def cls (L : ℕ → ℕ) (d : ℕ) : Finset V := {x | L (node.symm x) = d}

variable {node}

theorem part_labelled_eq_iff {L : ℕ → ℕ} {u v : V} :
    (labelled node L).part u = (labelled node L).part v ↔ L (node.symm u) = L (node.symm v) :=
  part_partitionBy_eq_iff _

/-- A partition by the values of a function is a partition by labels when the function and the
labels tell the same nodes apart. -/
theorem partitionBy_eq_labelled {β : Type*} [DecidableEq β] {f : V → β} {L : ℕ → ℕ}
    (h : ∀ i j : Fin n, f (node i) = f (node j) ↔ L i = L j) : partitionBy f = labelled node L :=
  partition_ext fun u v => by
    rw [part_partitionBy_eq_iff, part_labelled_eq_iff, ← h, node.apply_symm_apply,
      node.apply_symm_apply]

theorem labelled_congr {L L' : ℕ → ℕ} (h : ∀ i j : Fin n, L i = L j ↔ L' i = L' j) :
    labelled node L = labelled node L' :=
  partitionBy_eq_labelled fun i j => by rw [node.symm_apply_apply, node.symm_apply_apply, h]

variable (node) in
/-- The partition into single nodes: each node has its number as label. -/
theorem labelled_id : labelled node (fun u => u) = ⊥ := by
  refine eq_of_parts_subset fun A hA => ?_
  obtain ⟨v, rfl⟩ := (mem_parts_partitionBy _).1 hA
  refine Finpartition.mem_bot_iff.2 ⟨v, mem_univ v, ?_⟩
  ext u
  simp [Fin.val_inj]

omit [DecidableEq V] in
theorem mem_cls {L : ℕ → ℕ} {d : ℕ} {x : V} : x ∈ cls node L d ↔ L (node.symm x) = d := by
  simp [cls]

theorem mem_parts_labelled {L : ℕ → ℕ} {D : Finset V} :
    D ∈ (labelled node L).parts ↔ ∃ i : Fin n, D = cls node L (L i) := by
  rw [labelled, mem_parts_partitionBy]
  exact ⟨fun ⟨v, h⟩ => ⟨node.symm v, h⟩,
    fun ⟨i, h⟩ => ⟨node i, by rw [h, cls, node.symm_apply_apply]⟩⟩

theorem cls_mem_insert_empty (L : ℕ → ℕ) (d : ℕ) :
    cls node L d ∈ insert ∅ (labelled node L).parts := by
  rcases (cls node L d).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]
    exact mem_insert_self _ _
  · rw [mem_cls] at hx
    exact mem_insert_of_mem (mem_parts_labelled.2 ⟨node.symm x, by rw [hx]⟩)

omit [DecidableEq V] in
theorem mem_cls_self (L : ℕ → ℕ) (i : Fin n) : node i ∈ cls node L (L i) := by
  rw [mem_cls, node.symm_apply_apply]

omit [DecidableEq V] in
theorem disjoint_cls (L : ℕ → ℕ) {c d : ℕ} (h : c ≠ d) : Disjoint (cls node L c) (cls node L d) :=
  disjoint_left.2 fun _ hc hd => h ((mem_cls.1 hc).symm.trans (mem_cls.1 hd))

/-- Changing the label of a node moves it to the nodes with the new label. -/
theorem labelled_update (L : ℕ → ℕ) (i : Fin n) (c : ℕ) :
    labelled node (fun u => bif u.beq i then c else L u) =
      move (labelled node L) {node i} (cls node L c) := by
  have hL : ∀ x, (bif ((node.symm x : Fin n) : ℕ).beq i then c else L (node.symm x)) =
      if x = node i then c else L (node.symm x) := by
    intro x
    by_cases h : x = node i
    · subst h; simp
    · have h' : ((node.symm x : Fin n) : ℕ) ≠ i := fun e =>
        h ((node.symm_apply_eq).1 (Fin.ext e))
      simp [h, h']
  refine eq_of_parts_subset fun A hA => ?_
  obtain ⟨w, rfl⟩ := (mem_parts_partitionBy _).1 hA
  rw [mem_parts_move ⟨node i, mem_union_left _ (mem_singleton_self _)⟩]
  simp only [hL]
  by_cases hw : w = node i ∨ L (node.symm w) = c
  · left
    have : (if w = node i then c else L (node.symm w)) = c := by
      rcases hw with h | h <;> simp [h]
    rw [this]
    ext x
    by_cases hx : x = node i <;> simp [hx, mem_cls]
  · right
    obtain ⟨h1, h2⟩ := not_or.1 hw
    refine ⟨cls node L (L (node.symm w)), mem_parts_labelled.2 ⟨_, rfl⟩, fun h => ?_, ?_⟩
    · have := h (mem_cls.2 rfl)
      simp [mem_cls, h1, h2] at this
    · ext x
      by_cases hx : x = node i
      · simp [hx, h1, Ne.symm h2]
      · simp only [mem_sdiff, mem_cls, mem_union, mem_singleton, hx, false_or, h1, ite_false,
          mem_filter_univ]
        exact ⟨fun h => h.1, fun h => ⟨h, fun h' => h2 (h ▸ h')⟩⟩

/-- `(1 - t) A + t B` is `q` times the excess of two different nodes, with a positive `q` and `t` in
`[0, 1]`. -/
structure Model (G : Graph V) (γ : ℝ) (node : Fin n ≃ V) (A B : ℕ → ℕ → ℤ) (q t : ℝ) : Prop where
  q_pos : 0 < q
  t_nonneg : 0 ≤ t
  t_le_one : t ≤ 1
  diag : ∀ i : Fin n, A i i = 0 ∧ B i i = 0
  excess_node : ∀ i j : Fin n, i ≠ j →
    q * G.excess γ {node i} {node j} = (1 - t) * A i j + t * B i j

namespace Model

variable {G : Graph V} {γ : ℝ} {A B : ℕ → ℕ → ℤ} {q t : ℝ} (M : Model G γ node A B q t)

include M

/-- Comparisons that hold for `A` and for `B` hold for the excesses. -/
theorem le_of_le {a a' b b' : ℤ} (h : a ≤ a') (h' : b ≤ b') :
    (1 - t) * a + t * b ≤ (1 - t) * a' + t * b' := by
  have h1 : (a : ℝ) ≤ a' := Int.cast_le.2 h
  have h2 : (b : ℝ) ≤ b' := Int.cast_le.2 h'
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 M.t_le_one))
    (mul_le_mul_of_nonneg_left h2 M.t_nonneg)

theorem lt_of_lt {a a' b b' : ℤ} (h : a < a') (h' : b < b') :
    (1 - t) * a + t * b < (1 - t) * a' + t * b' := by
  have h1 : (a : ℝ) < a' := Int.cast_lt.2 h
  have h2 : (b : ℝ) < b' := Int.cast_lt.2 h'
  rcases M.t_nonneg.eq_or_lt with rfl | h0
  · simpa using h1
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 M.t_le_one))
      (mul_lt_mul_of_pos_left h2 h0)

/-- The excess of a node with the other nodes of a set. -/
theorem excess_sdiff (i : Fin n) (D : Finset V) :
    q * G.excess γ {node i} (D \ {node i}) =
      ∑ x ∈ D, ((1 - t) * A i (node.symm x) + t * B i (node.symm x)) := by
  have h0 : (1 - t) * (A i (node.symm (node i)) : ℝ) + t * B i (node.symm (node i)) = 0 := by
    rw [node.symm_apply_apply, (M.diag i).1, (M.diag i).2]
    simp
  have h1 : ∑ x ∈ D, ((1 - t) * (A i (node.symm x) : ℝ) + t * B i (node.symm x)) =
      ∑ x ∈ D \ {node i}, ((1 - t) * (A i (node.symm x) : ℝ) + t * B i (node.symm x)) := by
    rw [sdiff_singleton_eq_erase]
    exact (sum_erase (f := fun x => (1 - t) * (A i (node.symm x) : ℝ) + t * B i (node.symm x)) D
      h0).symm
  rw [h1, Graph.excess_eq_sum G γ disjoint_sdiff, sum_singleton, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hx' : i ≠ node.symm x := fun h => (mem_sdiff.1 hx).2 (by rw [h]; simp)
  have h2 := M.excess_node i (node.symm x) hx'
  rwa [node.apply_symm_apply, Graph.excess_eq_sum G γ (by
    simpa using fun h => hx' (by rw [← h, node.symm_apply_apply])), sum_singleton,
    sum_singleton] at h2

/-- The excess of two disjoint sets of nodes. -/
theorem excess_eq {S T : Finset V} (h : Disjoint S T) : q * G.excess γ S T =
    ∑ x ∈ S, ∑ y ∈ T, ((1 - t) * A (node.symm x) (node.symm y) +
      t * B (node.symm x) (node.symm y)) := by
  rw [Graph.excess_eq_sum G γ h, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have hx' : Disjoint {x} T := disjoint_singleton_left.2 (disjoint_left.1 h hx)
  have h1 := M.excess_sdiff (node.symm x) T
  rwa [node.apply_symm_apply, sdiff_eq_self_of_disjoint hx'.symm,
    Graph.excess_eq_sum G γ hx', sum_singleton] at h1

/-- The excess of two disjoint sets of nodes, from the integer sums over their pairs. -/
theorem excess_eq_of_sum {S T : Finset V} (h : Disjoint S T) {z z' : ℤ}
    (hz : ∑ x ∈ S, ∑ y ∈ T, A (node.symm x) (node.symm y) = z)
    (hz' : ∑ x ∈ S, ∑ y ∈ T, B (node.symm x) (node.symm y) = z') :
    q * G.excess γ S T = (1 - t) * z + t * z' := by
  rw [M.excess_eq h, ← hz, ← hz']
  push_cast
  simp only [sum_add_distrib, mul_sum]

omit M [DecidableEq V] in
theorem sum_cls (a b : ℕ → ℤ) (L : ℕ → ℕ) (d : ℕ) :
    ∑ x ∈ cls node L d, ((1 - t) * a (node.symm x) + t * b (node.symm x)) =
      (1 - t) * score a L d n + t * score b L d n := by
  rw [score_eq_sum, score_eq_sum, cls, sum_filter, ← node.sum_comp]
  push_cast
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [node.symm_apply_apply]
  split_ifs <;> simp

theorem excess_cls (i : Fin n) (L : ℕ → ℕ) (d : ℕ) :
    q * G.excess γ {node i} (cls node L d \ {node i}) =
      (1 - t) * score (A i) L d n + t * score (B i) L d n := by
  rw [M.excess_sdiff, sum_cls (fun k => A i k) (fun k => B i k)]

theorem excess_cls_cls (L : ℕ → ℕ) {c d : ℕ} (h : c ≠ d) :
    q * G.excess γ (cls node L c) (cls node L d) =
      (1 - t) * pairScore A n L c d + t * pairScore B n L c d := by
  rw [M.excess_eq (disjoint_cls L h), pairScore, pairScore,
    ← sum_cls (node := node) (fun u => score (A u) L d n) (fun u => score (B u) L d n)]
  exact sum_congr rfl fun x _ =>
    sum_cls (fun k => A (node.symm x) k) (fun k => B (node.symm x) k) L d

/-- The change of the quality when a node changes its label. -/
theorem delta_cls (i : Fin n) (L : ℕ → ℕ) (d : ℕ) :
    q * G.delta γ (labelled node L) {node i} (cls node L d) =
      ((1 - t) * score (A i) L d n + t * score (B i) L d n) -
        ((1 - t) * score (A i) L (L i) n + t * score (B i) L (L i) n) := by
  have hC : cls node L (L i) ∈ (labelled node L).parts := mem_parts_labelled.2 ⟨i, rfl⟩
  have hS : {node i} ⊆ cls node L (L i) := singleton_subset_iff.2 (mem_cls_self L i)
  by_cases h : cls node L d = cls node L (L i)
  · have h' : L i = d := by
      have := h ▸ mem_cls_self (node := node) L i
      rwa [mem_cls, node.symm_apply_apply] at this
    rw [h, G.delta_self γ hC hS, h']
    ring
  · have h' : Disjoint (cls node L d) {node i} := by
      rw [disjoint_singleton_right, mem_cls, node.symm_apply_apply]
      exact fun e => h (by rw [e])
    rw [G.delta_eq γ hC hS (cls_mem_insert_empty L d) h, mul_sub, M.excess_cls i L (L i),
      ← M.excess_cls i L d, sdiff_eq_self_of_disjoint h']

theorem delta_empty (i : Fin n) (L : ℕ → ℕ) :
    q * G.delta γ (labelled node L) {node i} ∅ =
      0 - ((1 - t) * score (A i) L (L i) n + t * score (B i) L (L i) n) := by
  rw [G.delta_empty γ (mem_parts_labelled.2 ⟨i, rfl⟩)
    (singleton_subset_iff.2 (mem_cls_self L i)), mul_neg, M.excess_cls i L (L i), zero_sub]

/-- A best label gives a best community. -/
theorem delta_le_of_isBest {L : ℕ → ℕ} (hL : ∀ i : Fin n, L i < n) {i : Fin n} {c : ℕ}
    (hA : isBest (A i) L n c = true) (hB : isBest (B i) L n c = true) {D : Finset V}
    (hD : D ∈ insert ∅ (labelled node L).parts) :
    G.delta γ (labelled node L) {node i} D ≤
      G.delta γ (labelled node L) {node i} (cls node L c) := by
  rw [isBest_iff] at hA hB
  refine le_of_mul_le_mul_left ?_ M.q_pos
  rw [M.delta_cls]
  rcases mem_insert.1 hD with rfl | hD
  · rw [M.delta_empty]
    have := M.le_of_le hA.1 hB.1
    simp only [Int.cast_zero, mul_zero, add_zero] at this
    exact sub_le_sub_right this _
  · obtain ⟨j, rfl⟩ := mem_parts_labelled.1 hD
    rw [M.delta_cls]
    exact sub_le_sub_right (M.le_of_le (hA.2 _ (hL j)) (hB.2 _ (hL j))) _

/-- **A checked round is a round of `MoveNodes`.** -/
theorem visit_of_check {r : List (Fin n × ℕ)} {L L' : ℕ → ℕ} (hL : ∀ i : Fin n, L i < n)
    (hA : checkRound A L r L' = true) (hB : checkRound B L r L' = true) :
    visit (MoveStep G γ) (r.map fun p => node p.1) (labelled node L) (labelled node L') := by
  induction r generalizing L with
  | nil =>
    rw [checkRound, allBelow_iff] at hA
    have h : ∀ i : Fin n, L' i = L i := fun i => (Nat.eq_of_beq_eq_true (hA i i.2)).symm
    exact labelled_congr fun i j => by rw [h, h]
  | cons p r ih =>
    obtain ⟨i, c⟩ := p
    simp only [checkRound, Bool.and_eq_true, Bool.or_eq_true] at hA hB
    obtain ⟨⟨⟨hc, hA1⟩, hA2⟩, hA3⟩ := hA
    obtain ⟨⟨⟨-, hB1⟩, hB2⟩, hB3⟩ := hB
    have hc : c < n := by simpa using hc
    refine ⟨labelled node fun u => bif u.beq i then c else L u, ?_, ih ?_ hA3 hB3⟩
    · refine ⟨cls node L c, mem_bestCommunities.2
        ⟨cls_mem_insert_empty L c, fun D hD => M.delta_le_of_isBest hL hA1 hB1 hD⟩, ?_⟩
      rw [labelled_update]
      by_cases h : c = L i
      · subst h
        have hC : cls node L (L i) ∈ (labelled node L).parts := mem_parts_labelled.2 ⟨i, rfl⟩
        have hS : {node i} ⊆ cls node L (L i) := singleton_subset_iff.2 (mem_cls_self L i)
        exact Or.inr ⟨by rw [G.delta_self γ hC hS]; exact lt_irrefl _, move_self hC hS⟩
      · have h' : ¬ c.beq (L i) = true := fun e => h (Nat.eq_of_beq_eq_true e)
        refine Or.inl ⟨?_, rfl⟩
        have h1 := M.lt_of_lt (of_decide_eq_true (hA2.resolve_left h'))
          (of_decide_eq_true (hB2.resolve_left h'))
        refine pos_of_mul_pos_right (a := q) ?_ M.q_pos.le
        rw [M.delta_cls]
        exact sub_pos.2 h1
    · intro j
      cases h : ((j : ℕ).beq i)
      · exact hL j
      · exact hc

/-- **A checked partition is node optimal.** -/
theorem nodeOptimal_of_check {L : ℕ → ℕ} (hL : ∀ i : Fin n, L i < n)
    (hA : checkOptimal A n L = true) (hB : checkOptimal B n L = true) :
    NodeOptimal G γ (labelled node L) := by
  intro v D hD
  obtain ⟨i, rfl⟩ := node.surjective v
  rw [checkOptimal, allBelow_iff] at hA hB
  exact (M.delta_le_of_isBest hL (hA i i.2) (hB i i.2) hD).trans_eq
    (G.delta_self γ (mem_parts_labelled.2 ⟨i, rfl⟩) (singleton_subset_iff.2 (mem_cls_self L i)))

/-- **A checked partition is `γ`-separated.** -/
theorem separated_of_check {L : ℕ → ℕ} (hL : ∀ i : Fin n, L i < n)
    (hA : checkSeparated A n L = true) (hB : checkSeparated B n L = true) :
    Separated G γ (labelled node L) := by
  rw [separated_iff]
  intro C hC D hD hCD
  obtain ⟨i, rfl⟩ := mem_parts_labelled.1 hC
  obtain ⟨j, rfl⟩ := mem_parts_labelled.1 hD
  have hij : L i ≠ L j := fun h => hCD (by rw [h])
  simp only [checkSeparated, allBelow_iff, Bool.or_eq_true] at hA hB
  have h' : ¬ (L i).beq (L j) = true := fun e => hij (Nat.eq_of_beq_eq_true e)
  have h1 := M.le_of_le (of_decide_eq_true ((hA _ (hL i) _ (hL j)).resolve_left h'))
    (of_decide_eq_true ((hB _ (hL i) _ (hL j)).resolve_left h'))
  rw [← M.excess_cls_cls L hij] at h1
  simp only [Int.cast_zero, mul_zero, add_zero] at h1
  exact nonpos_of_mul_nonpos_right h1 M.q_pos

/-- A checked round, and a local moving phase from its output. -/
theorem moveNodes_of_check {r : List (Fin n × ℕ)} {L L' : ℕ → ℕ} {P : Partition V}
    (hr : (r.map Prod.fst).Nodup ∧ ∀ i, i ∈ r.map Prod.fst) (hL : ∀ i : Fin n, L i < n)
    (hA : checkRound A L r L' = true) (hB : checkRound B L r L' = true)
    (h : MoveNodes G γ (labelled node L') P) : MoveNodes G γ (labelled node L) P := by
  refine .of_visit (mem_orders.2 ⟨?_, fun x => ?_⟩) (M.visit_of_check hL hA hB) h
  · have := hr.1.map node.injective
    rwa [List.map_map] at this
  · obtain ⟨p, hp, h⟩ := List.mem_map.1 (hr.2 (node.symm x))
    exact iff_of_true (List.mem_map.2 ⟨p, hp, by rw [h, node.apply_symm_apply]⟩) (mem_univ x)

/-- A checked partition is kept by the local moving phase. -/
theorem moveNodes_self_of_check {L : ℕ → ℕ} (hL : ∀ i : Fin n, L i < n)
    (hA : checkOptimal A n L = true) (hB : checkOptimal B n L = true) :
    MoveNodes G γ (labelled node L) (labelled node L) :=
  (M.nodeOptimal_of_check hL hA hB).moveNodes_iff.2 rfl

end Model

/-! ### Aggregate graphs -/

section Aggregate

variable {m : ℕ}

/-- The communities of a partition with the labels `0, …, m - 1`, numbered by their labels. -/
noncomputable def labelEquiv (L : ℕ → ℕ) (hL : ∀ i : Fin n, L i < m)
    (hL' : ∀ c : Fin m, ∃ i : Fin n, L i = c) : Fin m ≃ (labelled node L).parts :=
  .ofBijective (fun c => ⟨cls node L c, mem_parts_labelled.2 <| by
    obtain ⟨i, hi⟩ := hL' c
    exact ⟨i, by rw [hi]⟩⟩) <| by
    constructor
    · intro c d h
      obtain ⟨i, hi⟩ := hL' c
      have h1 : node i ∈ cls node L c := hi ▸ mem_cls_self L i
      rw [show cls node L c = cls node L d from congrArg Subtype.val h, mem_cls,
        node.symm_apply_apply] at h1
      exact Fin.ext (hi.symm.trans h1)
    · rintro ⟨D, hD⟩
      obtain ⟨i, rfl⟩ := mem_parts_labelled.1 hD
      exact ⟨⟨L i, hL i⟩, rfl⟩

variable {L : ℕ → ℕ} {hL : ∀ i : Fin n, L i < m} {hL' : ∀ c : Fin m, ∃ i : Fin n, L i = c}

theorem labelEquiv_apply (c : Fin m) :
    (labelEquiv (node := node) L hL hL' c).1 = cls node L c := rfl

theorem labelEquiv_symm_community (v : V) :
    ((labelEquiv (node := node) L hL hL').symm (community _ v) : ℕ) = L (node.symm v) := by
  have h : community _ v = labelEquiv (node := node) L hL hL' ⟨L (node.symm v), hL _⟩ :=
    community_eq_iff.2 (by rw [labelEquiv_apply, mem_cls])
  rw [h, Equiv.symm_apply_apply]

include hL hL' in
theorem card_parts_labelled : #(labelled node L).parts = m := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (labelEquiv (node := node) L hL hL'),
    Fintype.card_fin]

/-- Labels of the communities give labels of the nodes. -/
theorem flatten_labelled (K : ℕ → ℕ) :
    flatten (labelled node L) (labelled (labelEquiv (node := node) L hL hL') K) =
      labelled node fun u => K (L u) := by
  refine partition_ext fun u v => ?_
  rw [part_flatten, part_flatten, flat_injective.eq_iff, part_labelled_eq_iff, part_labelled_eq_iff,
    labelEquiv_symm_community, labelEquiv_symm_community]

/-- The model of the aggregate graph: the excess of two communities is the sum of the excesses of
their nodes. -/
theorem Model.aggregate {G : Graph V} {γ : ℝ} {A B : ℕ → ℕ → ℤ} {q t : ℝ}
    (M : Model G γ node A B q t) :
    Model (G.aggregate (labelled node L)) γ (labelEquiv (node := node) L hL hL')
      (fun c d => bif c.beq d then 0 else pairScore A n L c d)
      (fun c d => bif c.beq d then 0 else pairScore B n L c d) q t where
  q_pos := M.q_pos
  t_nonneg := M.t_nonneg
  t_le_one := M.t_le_one
  diag c := by simp
  excess_node c d h := by
    have h' : (c : ℕ) ≠ d := fun e => h (Fin.ext e)
    rw [Graph.excess_aggregate, flat_singleton, flat_singleton, labelEquiv_apply, labelEquiv_apply,
      M.excess_cls_cls L h']
    simp [h']

end Aggregate

/-! ### Graphs given by their edges -/

/-- The weight of the edge between `u` and `v` in a list of edges `(a, b, w)`. -/
def edgeWeight : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | (a, b, w) :: E, u, v =>
    bif u.beq a && v.beq b || v.beq a && u.beq b then w else edgeWeight E u v

theorem edgeWeight_comm (E : List (ℕ × ℕ × ℕ)) (u v : ℕ) : edgeWeight E u v = edgeWeight E v u := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨a, b, w⟩ := e
    rw [edgeWeight, edgeWeight, ih, Bool.or_comm]

/-- The weights on the nodes `0, …, n - 1` given by a list of edges. -/
noncomputable def edgeWeights (n : ℕ) (E : List (ℕ × ℕ × ℕ)) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun u v => edgeWeight E u v, fun u v => congrArg Nat.cast (edgeWeight_comm E u v)⟩

theorem edgeWeights_mk (E : List (ℕ × ℕ × ℕ)) (u v : Fin n) :
    edgeWeights n E s(u, v) = edgeWeight E u v := rfl

theorem edgeWeights_nonneg (E : List (ℕ × ℕ × ℕ)) (e : Sym2 (Fin n)) : 0 ≤ edgeWeights n E e := by
  induction e with | _ u v
  rw [edgeWeights_mk]
  exact Nat.cast_nonneg _

/-- `q w(u, v) - s(u) s(v)` for two different nodes: `q` times the excess for the sizes `s` and the
resolution `1 / q`. -/
def scaledExcess (q : ℕ) (w : ℕ → ℕ → ℕ) (s : ℕ → ℕ) (u v : ℕ) : ℤ :=
  bif u.beq v then 0 else (q * w u v : ℕ) - (s u * s v : ℕ)

/-- The model of a graph with integer weights and sizes and a resolution `1 / q`. -/
theorem model_scaledExcess {G : Graph (Fin n)} {γ : ℝ} {q : ℕ} {w : ℕ → ℕ → ℕ} {s : ℕ → ℕ}
    (hq : 0 < q) (hγ : γ = 1 / q) (hw : ∀ u v : Fin n, u ≠ v → G.weight s(u, v) = w u v)
    (hs : ∀ v : Fin n, G.size v = s v) :
    Model G γ (.refl _) (scaledExcess q w s) (scaledExcess q w s) q 0 where
  q_pos := Nat.cast_pos.2 hq
  t_nonneg := le_rfl
  t_le_one := zero_le_one
  diag i := by simp [scaledExcess]
  excess_node i j h := by
    have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    rw [Equiv.refl_apply, Equiv.refl_apply, Graph.excess, Graph.edges_singleton_singleton _ h,
      Graph.setSize_singleton, Graph.setSize_singleton, hw i j h, hs, hs, hγ]
    have h1 : scaledExcess q w s i j = (q * w i j : ℕ) - (s i * s j : ℕ) := by
      simp [scaledExcess, h']
    rw [h1]
    push_cast
    field_simp
    ring

/-! ### Connected and disconnected sets of nodes -/

/-- Each node of the list but the last one has an edge to a later one. -/
def attached (w : ℕ → ℕ → ℕ) : List (Fin n) → Bool
  | [] => false
  | [_] => true
  | v :: u :: l => (u :: l).any (fun x => Nat.blt 0 (w x v)) && attached w (u :: l)

/-- A list of nodes in which each one but the last has an edge to a later one is a connected set. -/
theorem isConnected_of_attached {G : Graph (Fin n)} {w : ℕ → ℕ → ℕ}
    (hw : ∀ u v : Fin n, 0 < w u v → 0 < G.weight s(u, v)) {l : List (Fin n)} (hl : l.Nodup)
    (h : attached w l = true) : IsConnected G l.toFinset := by
  induction l with
  | nil => simp [attached] at h
  | cons v l ih =>
    cases l with
    | nil =>
      rw [IsConnected, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, coe_singleton]
      exact .of_subsingleton
    | cons u l =>
      rw [attached, Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨⟨x, hx, hxv⟩, h2⟩ := h
      have hv := (List.nodup_cons.1 hl).1
      have h1 := ih (List.nodup_cons.1 hl).2 h2
      have hne : x ≠ v := fun e => hv (e ▸ hx)
      rw [IsConnected, List.toFinset_cons, ← union_singleton, coe_union, coe_singleton]
      exact SimpleGraph.connected_induce_union h1.preconnected
        (SimpleGraph.Connected.of_subsingleton (G := G.toSimpleGraph.induce {v})).preconnected
        (mem_coe.2 (List.mem_toFinset.2 hx)) (Set.mem_singleton v)
        ⟨hne, hw x v (by simpa using hxv)⟩

omit [Fintype V] [DecidableEq V] in
/-- A set of nodes with a nonempty proper part that has no edge to the rest is not connected. -/
theorem not_isConnected_of_split {G : Graph V} {C S : Finset V} {a b : V} (ha : a ∈ C) (haS : a ∈ S)
    (hb : b ∈ C) (hbS : b ∉ S)
    (h : ∀ u ∈ C, u ∈ S → ∀ v ∈ C, v ∉ S → G.weight s(u, v) = 0) : ¬ IsConnected G C := by
  intro hC
  obtain ⟨p⟩ := hC.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {x | x.1 ∈ S} haS hbS
  exact d.adj.2.ne' (h _ d.fst.2 h1 _ d.snd.2 h2)

end Leiden.Checker

end
