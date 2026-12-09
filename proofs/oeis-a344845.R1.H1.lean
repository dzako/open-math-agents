import OMAReductions.R_oeis_a344845_R1

theorem OMA.solution : OMA.R_oeis_a344845_R1.H1 := by
  intro h n hn
  have h1 := h n hn
  have h2 : (3 : ℝ) * (OMA.S_oeis_a344845.m n : ℝ) ^ 2 < 4 * (OMA.S_oeis_a344845.a n : ℝ) ^ 2 := by
    exact_mod_cast h1
  have hs : Real.sqrt (3 / 4) ^ 2 = 3 / 4 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt (3 / 4) := Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ (OMA.S_oeis_a344845.m n : ℝ) := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ (OMA.S_oeis_a344845.a n : ℝ) := Nat.cast_nonneg _
  by_contra hc
  push_neg at hc
  have h3 : (OMA.S_oeis_a344845.a n : ℝ) ^ 2 ≤ (Real.sqrt (3 / 4) * (OMA.S_oeis_a344845.m n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ ha0 hc 2
  rw [mul_pow, hs] at h3
  linarith
