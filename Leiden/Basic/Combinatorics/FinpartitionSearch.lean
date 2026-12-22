module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Partition.Finpartition

/-! # Checking all partitions of `Fin n`

For integers `g u v`, `u < v`, the pair sum of a labelling `c` is the sum of `g u v` over the pairs
with `c u = c v` (`pairSum`). `search p` runs through the partitions of `{0, …, n - 1}`: the
elements are placed one after another, each in one of the blocks made so far or in a new block, and
the pair sum is updated along the way; `p` is evaluated on the labels and on the pair sum of each
partition.
The computation uses structural recursion on lists of numbers only, so that the kernel can evaluate
it. When `search p` returns `true`, the test `p` holds for every partition (`exists_of_search`). -/

@[expose] public section

open Finset

namespace Finpartition.Search

/-- The entry of a triangular table for the pair `{u, v}`: its row `max u v` has the entries for
`0, …, max u v - 1`. -/
def entry (t : List (List ℤ)) (u v : ℕ) : ℤ := (t.getD (max u v) []).getD (min u v) 0

/-- The labels of `k - 1, …, 0`. -/
def labels (c : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => c k :: labels c k

/-- The entries `g (k - 1) v, …, g 0 v`. -/
def row (g : ℕ → ℕ → ℤ) (v : ℕ) : ℕ → List ℤ
  | 0 => []
  | k + 1 => g k v :: row g v k

/-- The rows of the elements `k, …, k + m - 1`, each with the entries of the elements before it. -/
def rows (g : ℕ → ℕ → ℤ) : ℕ → ℕ → List (List ℤ)
  | _, 0 => []
  | k, m + 1 => row g k k :: rows g (k + 1) m

/-- The sum of the entries of a row at the positions with the label `r`. -/
def joinSum (r : ℕ) : List ℕ → List ℤ → ℤ
  | a :: l, x :: xs => bif a.beq r then x + joinSum r l xs else joinSum r l xs
  | [], _ => 0
  | _ :: _, [] => 0

/-- Runs through the ways to place the elements of the given rows, in one of the `m` blocks made so
far or in a new block. -/
def search (p : List ℕ → ℤ → Bool) : List (List ℤ) → ℕ → List ℕ → ℤ → Bool
  | [], _, l, t => p l t
  | xs :: rs, m, l, t => (List.range (m + 1)).all fun r =>
      search p rs (bif r.beq m then m + 1 else m) (r :: l) (t + joinSum r l xs)

/-- The sum of `g u v` over the pairs `u < v < n` with the same label. -/
def pairSum (g : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ v ∈ range n, ∑ u ∈ range v, if c u = c v then g u v else 0

theorem labels_congr {c c' : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, c i = c' i) :
    labels c k = labels c' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [labels, labels, h k k.lt_succ_self, ih fun i hi => h i (hi.trans k.lt_succ_self)]

theorem eq_of_labels_eq {c c' : ℕ → ℕ} {k : ℕ} (h : labels c k = labels c' k) :
    ∀ i < k, c i = c' i := by
  induction k with
  | zero => exact fun i hi => absurd hi i.not_lt_zero
  | succ k ih =>
    rw [labels, labels, List.cons.injEq] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih h.2 i hi
    · exact h.1

theorem pairSum_congr (g : ℕ → ℕ → ℤ) {c c' : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, c i = c' i) :
    pairSum g c k = pairSum g c' k :=
  sum_congr rfl fun v hv => sum_congr rfl fun u hu => by
    have hv := mem_range.1 hv
    rw [h v hv, h u ((mem_range.1 hu).trans hv)]

theorem joinSum_labels (g : ℕ → ℕ → ℤ) (c : ℕ → ℕ) (r v k : ℕ) :
    joinSum r (labels c k) (row g v k) = ∑ u ∈ range k, if c u = r then g u v else 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [labels, row, joinSum, ih, sum_range_succ]
    rcases eq_or_ne (c k) r with h | h
    · simp [h, add_comm]
    · simp [h]

theorem search_step {p : List ℕ → ℤ → Bool} {g : ℕ → ℕ → ℤ} {α : Type*} (f : ℕ → α) (m : ℕ) :
    ∀ (k b : ℕ) (c : ℕ → ℕ), (∀ i < k, c i < b) → (∀ i < k, ∀ j < k, c i = c j ↔ f i = f j) →
      search p (rows g k m) b (labels c k) (pairSum g c k) = true →
      ∃ c' : ℕ → ℕ, (∀ i < k + m, ∀ j < k + m, c' i = c' j ↔ f i = f j) ∧
        p (labels c' (k + m)) (pairSum g c' (k + m)) = true := by
  induction m with
  | zero => exact fun k b c _ hf h => ⟨c, hf, h⟩
  | succ m ih =>
    intro k b c hb hf h
    rw [rows, search, List.all_eq_true] at h
    -- the label of `k` in a labelling that agrees with `f`
    obtain ⟨r, hr, hrf⟩ : ∃ r ≤ b, ∀ i < k, c i = r ↔ f i = f k := by
      by_cases hk : ∃ i < k, f i = f k
      · obtain ⟨i, hi, hik⟩ := hk
        exact ⟨c i, (hb i hi).le, fun j hj => by rw [hf j hj i hi, hik]⟩
      · refine ⟨b, le_rfl, fun i hi => ?_⟩
        exact iff_of_false (hb i hi).ne fun h => hk ⟨i, hi, h⟩
    have hc : ∀ i < k, c i = Function.update c k r i := fun i hi => by
      rw [Function.update_of_ne hi.ne]
    have h1 := h r (List.mem_range.2 (Nat.lt_succ_of_le hr))
    have h2 : r :: labels c k = labels (Function.update c k r) (k + 1) := by
      rw [labels, Function.update_self, labels_congr hc]
    have h3 : pairSum g c k + joinSum r (labels c k) (row g k k) =
        pairSum g (Function.update c k r) (k + 1) := by
      rw [joinSum_labels, pairSum_congr g hc, pairSum, pairSum, sum_range_succ]
      congr 1
      refine sum_congr rfl fun u hu => ?_
      rw [Function.update_self, ← hc u (mem_range.1 hu)]
    rw [h2, h3] at h1
    have h4 : ∀ i < k + 1, Function.update c k r i < bif r.beq b then b + 1 else b := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [← hc i hi]
        rcases eq_or_ne r b with h | h
        · simpa [h] using (hb i hi).trans b.lt_succ_self
        · simpa [h] using hb i hi
      · rw [Function.update_self]
        rcases eq_or_ne r b with h | h
        · simp [h]
        · simpa [h] using hr.lt_of_ne h
    have h5 : ∀ i < k + 1, ∀ j < k + 1,
        Function.update c k r i = Function.update c k r j ↔ f i = f j := by
      intro i hi j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [← hc i hi, ← hc j hj, hf i hi j hj]
      · rw [← hc i hi, Function.update_self, hrf i hi]
      · rw [← hc j hj, Function.update_self, eq_comm, hrf j hj, eq_comm]
      · simp
    obtain ⟨c', hc', hp⟩ := ih (k + 1) _ _ h4 h5 h1
    rw [Nat.add_right_comm] at hc' hp
    exact ⟨c', hc', hp⟩

/-- The sum of `g u v` over the pairs `u < v` in the same block of a partition of `Fin n`. -/
def blockSum {n : ℕ} (g : ℕ → ℕ → ℤ) (P : Finpartition (univ : Finset (Fin n))) : ℤ :=
  ∑ v : Fin n, ∑ u : Fin n, if u < v ∧ P.part u = P.part v then g u v else 0

theorem blockSum_eq_pairSum {n : ℕ} (g : ℕ → ℕ → ℤ) {P : Finpartition (univ : Finset (Fin n))}
    {c : ℕ → ℕ} (h : ∀ u v : Fin n, c u = c v ↔ P.part u = P.part v) :
    blockSum g P = pairSum g c n := by
  rw [blockSum, pairSum, ← Fin.sum_univ_eq_sum_range (fun v => ∑ u ∈ range v, _)]
  refine sum_congr rfl fun v _ => ?_
  have h1 : ∑ u ∈ range n, (if u < v ∧ c u = c v then g u v else 0) =
      ∑ u ∈ range v, if c u = c v then g u v else 0 := by
    simp only [ite_and]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext u
    rw [mem_filter, mem_range, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.trans v.2, h⟩⟩
  rw [← h1, ← Fin.sum_univ_eq_sum_range (fun u => if u < v ∧ c u = c v then g u v else 0)]
  refine sum_congr rfl fun u _ => ?_
  simp only [h, Fin.lt_def]

/-- A test that `search` verifies holds for every partition of `Fin n`, for the labels and the pair
sum of some labelling of its blocks. -/
theorem exists_of_search {n : ℕ} {p : List ℕ → ℤ → Bool} {g : ℕ → ℕ → ℤ}
    (h : search p (rows g 0 n) 0 [] 0 = true) (P : Finpartition (univ : Finset (Fin n))) :
    ∃ c : ℕ → ℕ, (∀ u v : Fin n, c u = c v ↔ P.part u = P.part v) ∧
      p (labels c n) (blockSum g P) = true := by
  obtain ⟨c, hc, hp⟩ := search_step (g := g) (p := p)
    (fun i => if h : i < n then P.part ⟨i, h⟩ else ∅) n 0 0 (fun _ => 0)
    (fun i hi => absurd hi i.not_lt_zero) (fun i hi => absurd hi i.not_lt_zero) h
  rw [zero_add] at hc hp
  have hc' : ∀ u v : Fin n, c u = c v ↔ P.part u = P.part v := fun u v => by
    simpa using hc u u.2 v v.2
  exact ⟨c, hc', by rwa [blockSum_eq_pairSum g hc']⟩

end Finpartition.Search

end
