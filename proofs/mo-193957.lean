import OMAStatements.S_mo_193957

theorem OMA.solution : type_of% @OMA.S_mo_193957.main := by
  intro g _ h
  have hc : ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by
    intro a b
    have ha : a ∈ Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) := by
      rw [h]
      exact Subgroup.mem_top a
    have hb : b ∈ Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) := by
      rw [h]
      exact Subgroup.mem_top b
    rw [Subgroup.mem_closure_singleton] at ha hb
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨n, rfl⟩ := hb
    rw [← zpow_add, ← zpow_add, add_comm]
  have := hc (Equiv.swap 0 1) (Equiv.swap 1 2)
  revert this
  decide
