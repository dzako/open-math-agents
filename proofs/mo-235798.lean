import OMAStatements.S_mo_235798

theorem OMA.solution : type_of% @OMA.S_mo_235798.main := by
  intro κ hκ
  have h2 : (2 : Cardinal) ≤ Cardinal.aleph0 := by
    exact (Cardinal.natCast_lt_aleph0 (n := 2)).le
  exact ⟨(one_mul κ).trans (Cardinal.mul_eq_right hκ (h2.trans hκ) (by norm_num)).symm,
    by norm_num⟩
