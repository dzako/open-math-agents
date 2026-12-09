import OMAReductions.R_mo_508996_R1

-- MO-508996, exact counting by the subgroup a triple generates.
-- Credit: @Mythmaker28
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_mo_508996_R1.H2 := by
  classical
  intro G gr fg fs C H
  let InH := (i : Fin 3) → {x : G // x ∈ C i ∧ x ∈ H}
  let Exact (K : Subgroup G) := {t : Fin 3 → G //
    (∀ i, t i ∈ C i) ∧ Subgroup.closure (Set.range t) = K}
  let split : InH ≃ ((K : {K : Subgroup G // K ≤ H}) × Exact K.val) :=
    { toFun := fun t =>
        let u : Fin 3 → G := fun i => (t i).val
        let K := Subgroup.closure (Set.range u)
        have within : K ≤ H := by
          change Subgroup.closure (Set.range u) ≤ H
          rw [Subgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          exact (t i).property.2
        ⟨⟨K, within⟩, ⟨u, fun i => (t i).property.1, rfl⟩⟩
      invFun := fun p i =>
        ⟨p.2.val i, p.2.property.1 i, p.1.property (by
          exact (le_of_eq p.2.property.2) (Subgroup.subset_closure ⟨i, rfl⟩))⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨K, hK⟩, ⟨u, hc, he⟩⟩
        change Subgroup.closure (Set.range u) = K at he
        subst K
        rfl }
  have counted : (∏ i : Fin 3, Nat.card {x : G // x ∈ C i ∧ x ∈ H}) =
      ∑ K : {K : Subgroup G // K ≤ H}, Nat.card (Exact K.val) := by
    simpa only [InH, Nat.card_pi, Nat.card_sigma] using Nat.card_congr split
  have reindex : (∑ K : {K : Subgroup G // K ≤ H}, Nat.card (Exact K.val)) =
      ∑ K : Subgroup G, if K ≤ H then Nat.card (Exact K) else 0 := by
    rw [← Finset.sum_filter]
    symm
    exact Finset.sum_subtype _ (by simp) _
  have natVer := counted.trans reindex
  exact_mod_cast natVer
