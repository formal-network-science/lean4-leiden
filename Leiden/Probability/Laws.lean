module

public import Leiden.Guarantees.Asymptotic

/-! # The probabilities of the outputs

The relations of `Leiden.Defs` are the supports of the laws: a partition is a possible output of an
iteration of the Leiden algorithm if and only if its probability is not `0`
(`leidenLaw_ne_zero_iff`). The outputs of `MoveNodesFast` and of `RefinePartition` have total
probability `1` (`sum_moveNodesFastLaw`, `sum_refinePartitionLaw`). -/

@[expose] public section

open Finset ENNReal

universe u

noncomputable section

namespace Leiden

/-! ### Means, and lists of random steps -/

section Mean

variable {α β : Type*} {S : Finset α}

theorem mean_ne_zero_iff {f : α → ℝ≥0∞} : mean S f ≠ 0 ↔ ∃ a ∈ S, f a ≠ 0 := by
  rw [mean, ENNReal.div_ne_zero, and_iff_left (natCast_ne_top _), ne_eq, sum_eq_zero_iff]
  push Not
  rfl

theorem mean_mono {f g : α → ℝ≥0∞} (h : ∀ a ∈ S, f a ≤ g a) : mean S f ≤ mean S g :=
  ENNReal.div_le_div_right (sum_le_sum h) _

/-- The mean of a function that is `1` on a nonempty set. -/
theorem mean_eq_one (hS : S.Nonempty) {f : α → ℝ≥0∞} (h : ∀ a ∈ S, f a = 1) : mean S f = 1 := by
  rw [mean, sum_congr rfl h, sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.div_self (Nat.cast_ne_zero.2 hS.card_ne_zero) (natCast_ne_top _)

theorem sum_mean [Fintype β] (f : α → β → ℝ≥0∞) :
    ∑ b, mean S (fun a => f a b) = mean S fun a => ∑ b, f a b := by
  simp only [mean]
  rw [← ENNReal.sum_div, sum_comm]

theorem mean_iSup {f : α → ℕ → ℝ≥0∞} (h : ∀ a, Monotone (f a)) :
    mean S (fun a => ⨆ n, f a n) = ⨆ n, mean S fun a => f a n := by
  simp only [mean]
  rw [ENNReal.finsetSum_iSup_of_monotone h, ENNReal.iSup_div]

theorem sum_sum_filter_eq [Fintype β] [DecidableEq β] (f : α → ℝ≥0∞) (g : α → β) :
    ∑ b, ∑ a ∈ S with b = g a, f a = ∑ a ∈ S, f a := by
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp

/-- If a probability vector is positive at `b ≠ a`, it is less than `1` at `a`. -/
theorem lt_one_of_sum_eq_one [Fintype β] [DecidableEq β] {f : β → ℝ≥0∞} (h : ∑ b, f b = 1) {a b : β}
    (hab : b ≠ a) (hb : f b ≠ 0) : f a < 1 := by
  have hle : f a + f b ≤ 1 := by
    rw [← h, ← sum_pair hab.symm]
    exact sum_le_sum_of_subset (subset_univ _)
  exact (ENNReal.lt_add_right (ne_top_of_le_ne_top one_ne_top (le_self_add.trans hle)) hb).trans_le
    hle

/-- On a finite type, a real function cannot increase forever. -/
theorem wellFounded_lt_of_finite [Finite α] (f : α → ℝ) : WellFounded fun b a => f a < f b :=
  let : IsTrans α fun b a => f a < f b := ⟨fun _ _ _ h h' => h'.trans h⟩
  let : Std.Irrefl fun b a : α => f a < f b := ⟨fun _ => lt_irrefl _⟩
  Finite.wellFounded_of_trans_of_irrefl _

end Mean

section VisitLaw

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] {step : α → σ → σ → ℝ≥0∞}

theorem visitLaw_ne_zero_iff {rel : α → σ → σ → Prop} (h : ∀ a s t, step a s t ≠ 0 ↔ rel a s t)
    {l : List α} {s t : σ} : visitLaw step l s t ≠ 0 ↔ visit rel l s t := by
  induction l generalizing s with
  | nil => simp [visitLaw, visit]
  | cons a l ih =>
    rw [visitLaw, visit, ne_eq, sum_eq_zero_iff]
    push Not
    simp only [mem_univ, true_and, mul_ne_zero_iff, h, ih]

/-- Steps whose outputs have total probability `1` lead somewhere with probability `1`. -/
theorem sum_visitLaw {l : List α} (h : ∀ a ∈ l, ∀ s, ∑ t, step a s t = 1) (s : σ) :
    ∑ t, visitLaw step l s t = 1 := by
  induction l generalizing s with
  | nil => simp [visitLaw]
  | cons a l ih =>
    simp only [visitLaw]
    rw [sum_comm, ← h a List.mem_cons_self s]
    refine sum_congr rfl fun s' _ => ?_
    rw [← mul_sum, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), mul_one]

end VisitLaw

variable {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V} {γ : ℝ}

variable {θ : ℝ}

/-! ### The local moving phase -/

theorem fastLaw_mono (P : Partition V) (l : List V) (P' : Partition V) :
    Monotone fun n => fastLaw G γ n P l P' := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n generalizing P l with
  | zero => cases l <;> simp [fastLaw]
  | succ n ih =>
    cases l with
    | nil => simp [fastLaw]
    | cons v Q =>
      rw [fastLaw, fastLaw]
      refine mean_mono fun C _ => ?_
      split_ifs
      · exact mean_mono fun N _ => ih _ _
      · exact ih _ _

/-- The probabilities of `fastLaw` are positive on the outputs of the evaluations. -/
theorem exists_fastLaw_ne_zero_iff {P P' : Partition V} {l : List V} :
    (∃ n, fastLaw G γ n P l P' ≠ 0) ↔ Relation.ReflTransGen (FastStep G γ) (P, l) (P', []) := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing P l with
    | zero =>
      cases l with
      | nil =>
        obtain rfl : P' = P := by simpa [fastLaw] using h
        exact .refl
      | cons v Q => simp [fastLaw] at h
    | succ n ih =>
      cases l with
      | nil =>
        obtain rfl : P' = P := by simpa [fastLaw] using h
        exact .refl
      | cons v Q =>
        rw [fastLaw] at h
        obtain ⟨C, hC, h⟩ := mean_ne_zero_iff.1 h
        split_ifs at h with hd
        · obtain ⟨N, hN, h⟩ := mean_ne_zero_iff.1 h
          exact .head (.move hC hd hN) (ih h)
        · exact .head (.stay hC hd) (ih h)
  · intro h
    generalize hs : (P, l) = s at h
    induction h using Relation.ReflTransGen.head_induction_on generalizing P l with
    | refl =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      exact ⟨0, by simp [fastLaw]⟩
    | head h _ ih =>
      subst hs
      cases h with
      | @stay P v Q C hC h =>
        obtain ⟨n, hn⟩ := ih rfl
        refine ⟨n + 1, ?_⟩
        rw [fastLaw]
        exact mean_ne_zero_iff.2 ⟨C, hC, by rwa [ite_eq_right h]⟩
      | @move P v Q N C hC h hN =>
        obtain ⟨n, hn⟩ := ih rfl
        refine ⟨n + 1, ?_⟩
        rw [fastLaw]
        exact mean_ne_zero_iff.2 ⟨C, hC, by
          rw [ite_eq_left h]; exact mean_ne_zero_iff.2 ⟨N, hN, hn⟩⟩

theorem moveNodesFastLaw_ne_zero_iff {P P' : Partition V} :
    moveNodesFastLaw G γ P P' ≠ 0 ↔ MoveNodesFast G γ P P' := by
  rw [moveNodesFastLaw, mean_ne_zero_iff, MoveNodesFast]
  refine exists_congr fun l => and_congr_right fun _ => ?_
  rw [← exists_fastLaw_ne_zero_iff, ne_eq, ENNReal.iSup_eq_zero, not_forall]

/-- The probability that the queue empties, from a partition and a queue, is that after one
evaluation. -/
private theorem iSup_fastLaw_cons (P : Partition V) (v : V) (Q : List V) (P' : Partition V) :
    ⨆ n, fastLaw G γ n P (v :: Q) P' = mean (bestCommunities G γ P v) fun C =>
      if 0 < G.delta γ P {v} C then
        mean (orders (toVisit G v C Q)) fun N => ⨆ n, fastLaw G γ n (move P {v} C) (Q ++ N) P'
      else ⨆ n, fastLaw G γ n P Q P' := by
  have h1 : ⨆ n, fastLaw G γ n P (v :: Q) P' = ⨆ n, fastLaw G γ (n + 1) P (v :: Q) P' :=
    ((fastLaw_mono P (v :: Q) P').iSup_nat_add 1).symm
  have h2 : ∀ C, (if 0 < G.delta γ P {v} C then
        mean (orders (toVisit G v C Q)) fun N => ⨆ n, fastLaw G γ n (move P {v} C) (Q ++ N) P'
      else ⨆ n, fastLaw G γ n P Q P') = ⨆ n, if 0 < G.delta γ P {v} C then
        mean (orders (toVisit G v C Q)) fun N => fastLaw G γ n (move P {v} C) (Q ++ N) P'
      else fastLaw G γ n P Q P' := fun C => by
    split_ifs
    · exact mean_iSup fun N => fastLaw_mono _ _ _
    · rfl
  simp only [h1, h2, fastLaw]
  refine (mean_iSup fun C => ?_).symm
  split_ifs
  · exact fun m n h => mean_mono fun N _ => fastLaw_mono _ _ _ h
  · exact fastLaw_mono _ _ _

/-- The evaluations of nodes empty the queue with probability `1`: an evaluation shortens the queue
or strictly increases the quality. -/
theorem sum_iSup_fastLaw (P : Partition V) (l : List V) :
    ∑ P', ⨆ n, fastLaw G γ n P l P' = 1 := by
  induction P using (wellFounded_lt_of_finite (G.quality γ)).induction generalizing l with
  | _ P ih
  induction l with
  | nil => simp [fastLaw]
  | cons v Q ihQ =>
    simp only [iSup_fastLaw_cons]
    rw [sum_mean]
    refine mean_eq_one (bestCommunities_nonempty P v) fun C _ => ?_
    split_ifs with h
    · rw [sum_mean]
      exact mean_eq_one (orders_nonempty _) fun N _ => ih _ (sub_pos.1 h) _
    · exact ihQ

theorem sum_moveNodesFastLaw (P : Partition V) : ∑ P', moveNodesFastLaw G γ P P' = 1 := by
  simp only [moveNodesFastLaw]
  rw [sum_mean]
  exact mean_eq_one (orders_nonempty _) fun l _ => sum_iSup_fastLaw P l

/-! ### The refinement phase -/

/-- **The larger the increase of the quality, the more likely the merger** (`merge-likely`). -/
theorem mergeWeight_lt (hθ : 0 < θ) {P : Partition V} {v : V} {C D : Finset V}
    (hC : 0 ≤ G.delta γ P {v} C) (h : G.delta γ P {v} C < G.delta γ P {v} D) :
    mergeWeight G γ θ P v C < mergeWeight G γ θ P v D := by
  rw [mergeWeight, mergeWeight, ite_eq_left hC, ite_eq_left (hC.trans h.le),
    ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp]
  exact div_lt_div_of_pos_right h hθ

theorem mergeWeight_ne_zero_iff {P : Partition V} {v : V} {C : Finset V} :
    mergeWeight G γ θ P v C ≠ 0 ↔ 0 ≤ G.delta γ P {v} C := by
  simp [mergeWeight, Real.exp_pos]

theorem mergeWeight_ne_top {P : Partition V} {v : V} {C : Finset V} :
    mergeWeight G γ θ P v C ≠ ∞ := by
  rw [mergeWeight]; split_ifs <;> simp

theorem mergeStepLaw_ne_zero_iff {S : Finset V} {v : V} {P P' : Partition V} :
    mergeStepLaw G γ θ S v P P' ≠ 0 ↔ MergeStep G γ S v P P' := by
  rw [mergeStepLaw, MergeStep]
  split_ifs with h
  · rw [ENNReal.div_ne_zero, and_iff_left (ENNReal.sum_ne_top.2 fun C _ => mergeWeight_ne_top),
      ne_eq, sum_eq_zero_iff]
    push Not
    simp only [h, true_and, mem_filter, mergeWeight_ne_zero_iff, not_true_eq_false, false_and,
      or_false]
    exact exists_congr fun C => by tauto
  · simpa [h]
  · simpa [h]

open Classical in
/-- A candidate alone in its community may stay there, so that the probabilities of its merger add
up to `1`. -/
theorem sum_mergeStepLaw {S : Finset V} {v : V} (hv : v ∈ candidates G γ S) (P : Partition V) :
    ∑ P', mergeStepLaw G γ θ S v P P' = 1 := by
  simp only [mergeStepLaw]
  split_ifs with h
  · rw [← ENNReal.sum_div, sum_sum_filter_eq]
    refine ENNReal.div_self (fun h0 => ?_) (ENNReal.sum_ne_top.2 fun C _ => mergeWeight_ne_top)
    obtain ⟨hvS, hv⟩ := mem_filter.1 hv
    refine mergeWeight_ne_zero_iff.2 (G.delta_self γ h (Subset.refl {v})).ge
      (sum_eq_zero_iff.1 h0 {v} ?_)
    exact mem_filter.2 ⟨h, singleton_subset_iff.2 hvS, hv⟩
  · simp

theorem mergeNodesSubsetLaw_ne_zero_iff {S : Finset V} {P P' : Partition V} :
    mergeNodesSubsetLaw G γ θ S P P' ≠ 0 ↔ MergeNodesSubset G γ S P P' := by
  rw [mergeNodesSubsetLaw, mean_ne_zero_iff, MergeNodesSubset]
  exact exists_congr fun l => and_congr_right fun _ =>
    visitLaw_ne_zero_iff fun _ _ _ => mergeStepLaw_ne_zero_iff

theorem sum_mergeNodesSubsetLaw (S : Finset V) (P : Partition V) :
    ∑ P', mergeNodesSubsetLaw G γ θ S P P' = 1 := by
  simp only [mergeNodesSubsetLaw]
  rw [sum_mean]
  exact mean_eq_one (orders_nonempty _) fun l hl =>
    sum_visitLaw (fun v hv => sum_mergeStepLaw (((mem_orders.1 hl).2 v).1 hv)) P

theorem refinePartitionLaw_ne_zero_iff {P P' : Partition V} :
    refinePartitionLaw G γ θ P P' ≠ 0 ↔ RefinePartition G γ P P' := by
  rw [refinePartitionLaw, mean_ne_zero_iff, RefinePartition]
  exact exists_congr fun l => and_congr_right fun _ =>
    visitLaw_ne_zero_iff fun _ _ _ => mergeNodesSubsetLaw_ne_zero_iff

theorem sum_refinePartitionLaw (P : Partition V) : ∑ P', refinePartitionLaw G γ θ P P' = 1 := by
  simp only [refinePartitionLaw]
  rw [sum_mean]
  exact mean_eq_one (orders_nonempty _) fun l _ =>
    sum_visitLaw (fun C _ => sum_mergeNodesSubsetLaw C) ⊥

/-! ### An iteration -/

theorem leidenLawWithin_mono (γ θ : ℝ) {V : Type u} [Fintype V] [DecidableEq V] (G : Graph V)
    (P P' : Partition V) : Monotone fun n => leidenLawWithin γ θ n G P P' := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n generalizing V with
  | zero => simp [leidenLawWithin]
  | succ n ih =>
    rw [leidenLawWithin, leidenLawWithin]
    refine sum_le_sum fun P₁ _ => ?_
    split_ifs
    · rfl
    · rfl
    · gcongr
      exact ih _ _ _

theorem exists_leidenLawWithin_ne_zero_iff {V : Type u} [Fintype V] [DecidableEq V] {G : Graph V}
    {P P' : Partition V} : (∃ n, leidenLawWithin γ θ n G P P' ≠ 0) ↔ LeidenIteration γ G P P' := by
  have key : ∀ n {V : Type u} [Fintype V] [DecidableEq V] (G : Graph V) (P P' : Partition V),
      leidenLawWithin γ θ (n + 1) G P P' ≠ 0 ↔ ∃ P₁, MoveNodesFast G γ P P₁ ∧
        ((#P₁.parts = Fintype.card V ∧ P' = P₁) ∨ (#P₁.parts ≠ Fintype.card V ∧
          ∃ R, RefinePartition G γ P₁ R ∧ ∃ Q, P' = flatten R Q ∧
            leidenLawWithin γ θ n (G.aggregate R) (maintain R P₁) Q ≠ 0)) := by
    intro n V _ _ G P P'
    rw [leidenLawWithin, ne_eq, sum_eq_zero_iff]
    push Not
    simp only [mem_univ, true_and, mul_ne_zero_iff, moveNodesFastLaw_ne_zero_iff]
    refine exists_congr fun P₁ => and_congr_right fun _ => ?_
    split_ifs with h h'
    · simp [h, h']
    · simp [h, h']
    · rw [ne_eq, sum_eq_zero_iff]
      push Not
      simp [h, refinePartitionLaw_ne_zero_iff, sum_eq_zero_iff]
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing V with
    | zero => simp [leidenLawWithin] at h
    | succ n ih =>
      obtain ⟨P₁, h₁, ⟨hd, rfl⟩ | ⟨hd, R, hR, Q, rfl, hQ⟩⟩ := (key n G P P').1 h
      · exact .done h₁ hd
      · exact .aggregate h₁ hd hR (ih hQ)
  · intro h
    induction h with
    | done h hd => exact ⟨1, (key 0 _ _ _).2 ⟨_, h, Or.inl ⟨hd, rfl⟩⟩⟩
    | aggregate h hd hR _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, (key n _ _ _).2 ⟨_, h, Or.inr ⟨hd, _, hR, _, rfl, hn⟩⟩⟩

/-- **The possible outputs are those of positive probability** (`law-support`). -/
theorem leidenLaw_ne_zero_iff {P P' : Partition V} :
    leidenLaw G γ θ P P' ≠ 0 ↔ LeidenIteration γ G P P' := by
  rw [← exists_leidenLawWithin_ne_zero_iff, leidenLaw, ne_eq, ENNReal.iSup_eq_zero, not_forall]

end Leiden

end
