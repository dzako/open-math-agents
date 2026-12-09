import OMAStatements.S_mo_153154

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ n = s^2 :=
    ⟨Real.sqrt n, Real.sqrt_pos.mpr hn, (Real.sq_sqrt hn.le).symm⟩
  have h3 : Real.sqrt ((s^2)^3) = s^3 := by
    rw [show (s^2)^3 = (s^3)^2 by ring, Real.sqrt_sq (by positivity)]
  rw [h3] at h
  have key : s ≤ 2*C := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_pos (pow_pos hs0 3) (sub_pos.mpr hlt)]
  nlinarith [mul_nonneg (sub_nonneg.mpr key) (by linarith : (0:ℝ) ≤ 2*C + s)]
