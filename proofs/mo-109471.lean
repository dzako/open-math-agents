import OMAStatements.S_mo_109471

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb
  dsimp only
  have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have hv : inner ℝ b ((c / ‖b‖ ^ 2) • b) = c := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ c hb2
  refine ⟨hv, fun hx => ?_⟩
  have h0 : inner ℝ ((c / ‖b‖ ^ 2) • b) (x - (c / ‖b‖ ^ 2) • b) = 0 := by
    rw [real_inner_smul_left, inner_sub_right, hx, hv]
    ring
  have e := norm_add_sq_real ((c / ‖b‖ ^ 2) • b) (x - (c / ‖b‖ ^ 2) • b)
  have e2 : (c / ‖b‖ ^ 2) • b + (x - (c / ‖b‖ ^ 2) • b) = x := by abel
  rw [e2, h0] at e
  linarith
