import OMAStatements.S_mo_293009

theorem OMA.solution : type_of% @OMA.S_mo_293009.main := by
  intro A V _ _ _ _ _ _ _ _
  have hnt : Nontrivial V := IsSimpleModule.nontrivial A V
  have key : ∀ a : A, ∃ c : ℂ, ∀ w : V, a • w = c • w := by
    intro a
    let f : Module.End ℂ V :=
      { toFun := fun w => a • w
        map_add' := smul_add a
        map_smul' := fun c w => smul_comm a c w }
    obtain ⟨c, hc⟩ := f.exists_eigenvalue
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    let N : Submodule A V :=
      { carrier := {w | a • w = c • w}
        add_mem' := by
          intro x y hx hy
          simp only [Set.mem_ofPred_eq] at hx hy ⊢
          rw [smul_add, smul_add, hx, hy]
        zero_mem' := by simp
        smul_mem' := by
          intro b w hw
          simp only [Set.mem_ofPred_eq] at hw ⊢
          rw [smul_comm a b w, hw, smul_comm b c w] }
    have hvN : v ∈ N := Module.End.mem_eigenspace_iff.1 hv.1
    have hN : N = ⊤ := (eq_bot_or_eq_top N).resolve_left fun h => by
      rw [h] at hvN
      exact hv.2 ((Submodule.mem_bot A).1 hvN)
    exact ⟨c, fun w => (hN ▸ Submodule.mem_top : w ∈ N)⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  rw [finrank_eq_one_iff_of_nonzero' v hv]
  intro w
  have hw : w ∈ Submodule.span A {v} := by
    rw [(eq_bot_or_eq_top (Submodule.span A {v})).resolve_left
      (by rw [Submodule.span_singleton_eq_bot]; exact hv)]
    exact Submodule.mem_top
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  obtain ⟨c, hc⟩ := key a
  exact ⟨c, (hc v).symm⟩
