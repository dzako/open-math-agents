import OMAStatements.S_mo_262560

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA
  have hB0 : B ≠ 0 := by rintro rfl; simp at hB
  refine ⟨fun t => A * Complex.exp (t * Complex.log (B / A)), by fun_prop, by simp, ?_, fun t => ?_⟩
  · simp only [Complex.ofReal_one, one_mul]
    rw [Complex.exp_log (div_ne_zero hB0 hA0)]
    field_simp
  · rw [norm_mul, hA, one_mul, Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re, norm_div,
      hA, hB, div_one, Real.log_one, mul_zero, Real.exp_zero]
