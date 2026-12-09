import OMAStatements.S_mo_53739

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  refine ⟨fun x hx => ?_, by norm_num, by norm_num, by norm_num⟩
  have hne : x + c ≠ 0 := (by linarith : 0 < x + c).ne'
  have h1 := (hasDerivAt_id' x).add_const c
  refine ⟨(h1.inv hne).congr_deriv (by ring), ?_⟩
  exact (((h1.pow 2).inv (pow_ne_zero 2 hne)).neg).congr_deriv
    (by simp only [Pi.pow_apply]; rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]; push_cast; first | (field_simp; ring) | field_simp)
