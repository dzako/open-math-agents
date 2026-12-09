import OMAReductions.R_mo_83550_R1

theorem OMA.solution : OMA.R_mo_83550_R1.H1 := by
  intro h
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := h (b * Real.pi / 2)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hpi := Real.pi_pos
  set m : ℤ := round ((n : ℝ) / Real.pi)
  have hr : |(n : ℝ) / Real.pi - m| ≤ 1 / 2 := abs_sub_round _
  set x : ℝ := (n : ℝ) - m * Real.pi
  have hx : |x| ≤ Real.pi / 2 := by
    have : x = ((n : ℝ) / Real.pi - m) * Real.pi := by
      simp only [x]; field_simp
    rw [this, abs_mul, abs_of_pos hpi]
    nlinarith
  have hsin : |Real.sin n| = |Real.sin x| := by
    have : (n : ℝ) = x + m * Real.pi := by simp only [x]; ring
    rw [this, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hj : 2 / Real.pi * |x| ≤ |Real.sin x| := by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0]
      have := Real.mul_le_sin h0 (by rw [abs_of_nonneg h0] at hx; exact hx)
      exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos h0]
      have := Real.mul_le_sin (neg_nonneg.mpr h0) (by rw [abs_of_nonpos h0] at hx; exact hx)
      rw [Real.sin_neg] at this
      exact this.trans (neg_le_abs _)
  have h1 := hN n hn m
  rw [hsin]
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have h2 : b ≤ (n : ℝ) ^ 2 * (2 / Real.pi * |x|) := by
    have e : (n : ℝ) ^ 2 * (2 / Real.pi * |x|) = 2 / Real.pi * ((n : ℝ) ^ 2 * |x|) := by ring
    have e2 : b = 2 / Real.pi * (b * Real.pi / 2) := by field_simp
    rw [e]
    conv_lhs => rw [e2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  exact h2.trans (mul_le_mul_of_nonneg_left hj hn2)
