import OMAReductions.R_Irrational_irrational_e_plus_pi_R1

theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R1.H1 := by
  intro h
  rintro ⟨r, hr⟩
  obtain ⟨p, q, hpos, hlt⟩ := h r.den
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.pos
  have hr_eq : Real.exp 1 + Real.pi = (r.num : ℝ) / (r.den : ℝ) := by
    rw [← hr, Rat.cast_def]
  rw [hr_eq] at hpos hlt
  have hmul : (q : ℝ) * ((r.num : ℝ) / (r.den : ℝ)) - (p : ℝ) =
      (((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ) / (r.den : ℝ) := by
    push_cast
    field_simp [hden_pos.ne']
  rw [hmul, abs_div, abs_of_pos hden_pos] at hpos hlt
  have hz_ne : (q : ℤ) * r.num - p * (r.den : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero, zero_div] at hpos
    exact lt_irrefl 0 hpos
  have hz_ge1 : (1 : ℝ) ≤ |(((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(q : ℤ) * r.num - p * (r.den : ℤ)| :=
      Int.one_le_abs hz_ne
    exact_mod_cast h1
  have hge : (1 : ℝ) / (r.den : ℝ) ≤
      |(((q : ℤ) * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| / (r.den : ℝ) :=
    div_le_div_of_nonneg_right hz_ge1 hden_pos.le
  have hcontra : (1 : ℝ) / (r.den : ℝ) < ((r.den : ℝ) + 1)⁻¹ := lt_of_le_of_lt hge hlt
  rw [one_div, inv_lt_inv₀ hden_pos (by linarith)] at hcontra
  linarith
