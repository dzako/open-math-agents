import OMAReductions.R_oeis_a078444_R2

-- Step oeis-a078444.R2.H2: hypothesis H2 of reduction oeis-a078444.R2
-- Credit: @bobcy2015
-- H2 := ∀ a b : ℝ, 0 < a → a ≤ b →   Real.sqrt b - Real.sqrt a < 1 → Real.sqrt (a * b) > (a + b) / 2 - 1

theorem OMA.solution : OMA.R_oeis_a078444_R2.H2 := by
  intro a b ha hab hdiff
  have hb : 0 ≤ b := ha.le.trans hab
  rw [Real.sqrt_mul ha.le]
  have hsa := Real.sq_sqrt ha.le
  have hsb := Real.sq_sqrt hb
  have hd : (Real.sqrt b - Real.sqrt a) ^ 2 < 1 := by
    have hnonneg : 0 ≤ Real.sqrt b - Real.sqrt a :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt hab)
    have hsq : (Real.sqrt b - Real.sqrt a) ^ 2 < (1 : ℝ) ^ 2 :=
      (sq_lt_sq₀ hnonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr hdiff
    simpa only [one_pow] using hsq
  nlinarith [hd, hsa, hsb]
