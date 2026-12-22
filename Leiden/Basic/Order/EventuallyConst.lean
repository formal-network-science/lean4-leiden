module

public import Mathlib.Order.Preorder.Finite

/-! # Sequences that stop changing

A sequence in a finite type is constant from some index on, when each step keeps the element or
strictly increases a function of it. -/

@[expose] public section

/-- A sequence in a finite type, in which each step keeps the element or strictly increases a
function of it, is constant from some index on. -/
theorem exists_forall_ge_eq_of_eq_or_lt {α β : Type*} [Finite α] [Preorder β] {f : α → β}
    {X : ℕ → α} (hX : ∀ t, X (t + 1) = X t ∨ f (X t) < f (X (t + 1))) :
    ∃ τ, ∀ t ≥ τ, X t = X τ := by
  -- a step that changes the element gives one that differs from all those before it
  have hmono : ∀ s t, s ≤ t → f (X s) ≤ f (X t) := fun s t hst => by
    induction t, hst using Nat.le_induction with
    | base => exact le_rfl
    | succ t _ ih =>
      rcases hX t with h | h
      · rwa [h]
      · exact ih.trans h.le
  have hnew : ∀ t, X (t + 1) ≠ X t → ∀ t' ≤ t, X (t + 1) ≠ X t' := fun t h t' ht' he =>
    ((hmono t' t ht').trans_lt ((hX t).resolve_left h)).ne' (he ▸ rfl)
  -- if there is no such `τ`, then after any `τ` an element occurs for the first time
  by_contra! h
  have hfirst : ∀ τ, ∃ t ∈ {t | ∀ t' < t, X t ≠ X t'}, τ < t := fun τ => by
    by_contra! hc
    obtain ⟨t, ht, hne⟩ := h τ
    refine hne ?_
    clear hne
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      by_contra hne
      refine absurd (hc (t + 1) fun t' ht' => hnew t (ih ▸ hne) t' (Nat.lt_succ_iff.1 ht')) ?_
      exact not_le.2 (Nat.lt_succ_of_le ht)
  -- so infinitely many elements occur, but there are finitely many
  have hinj : Set.InjOn X {t | ∀ t' < t, X t ≠ X t'} := fun s hs t ht he => by
    rcases lt_trichotomy s t with h' | h' | h'
    · exact absurd he.symm (ht s h')
    · exact h'
    · exact absurd he (hs t h')
  exact (Set.infinite_of_forall_exists_gt hfirst).image hinj (Set.toFinite _)
