import OMAStatements.S_mo_214942

theorem OMA.solution : type_of% @OMA.S_mo_214942.main := by
  intro t ht m
  have hb : (0:ℝ) < 1 / (4 * t) := by positivity
  have h1 : Filter.Tendsto (fun y : ℝ => y ^ (m:ℝ) * Real.exp (-(1 / (4 * t)) * y ^ 2)) Filter.atTop (nhds 0) :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (m:ℝ)).trans_tendsto
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num)))
  have h2 := (h1.comp (tendsto_norm_cocompact_atTop (E := ℝ))).const_mul (1 / Real.sqrt (4 * Real.pi * t))
  rw [mul_zero] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp, Real.norm_eq_abs, Real.rpow_natCast, sq_abs]
  rw [show -(1 / (4 * t)) * x ^ 2 = -x ^ 2 / (4 * t) by ring]
  ring
