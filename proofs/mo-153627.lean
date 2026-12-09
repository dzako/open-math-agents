import OMAStatements.S_mo_153627

theorem OMA.solution : type_of% @OMA.S_mo_153627.main := by
  intro α p
  have hq : ∀ v : Option α → ℕ, p (v ∘ some) = (v none : ℤ) ↔ (p.map some - Poly.proj none : Poly (Option α)) v = 0 := by
    intro v
    rw [Poly.sub_apply, Poly.map_apply, Poly.proj_apply, sub_eq_zero]
  exact ⟨_, hq, Dioph.of_no_dummies _ _ hq⟩
