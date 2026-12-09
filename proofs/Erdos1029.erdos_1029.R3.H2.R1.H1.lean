import OMAReductions.R_Erdos1029_erdos_1029_R3_H2_R1

open Filter

theorem OMA.solution :
    OMA.R_Erdos1029_erdos_1029_R3_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  rw [eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  have h1 : (Real.sqrt (Real.sqrt 2) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ)) ^ 4 ≤
      (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) ^ 4 := by
    have h4 : (Real.sqrt (Real.sqrt 2)) ^ 4 = 2 := by
      have hsq : (Real.sqrt (Real.sqrt 2)) ^ 2 = Real.sqrt 2 :=
        Real.sq_sqrt (Real.sqrt_nonneg 2)
      calc (Real.sqrt (Real.sqrt 2)) ^ 4
          = ((Real.sqrt (Real.sqrt 2)) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt 2) ^ 2 := by rw [hsq]
        _ = 2 := Real.sq_sqrt (by norm_num)
    rw [mul_pow, h4]
    exact_mod_cast hK k hk
  have h2 : ((Real.sqrt (Real.sqrt 2) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ)) ^ 2) ^ 2 ≤
      ((SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) ^ 2) ^ 2 := by
    calc ((Real.sqrt (Real.sqrt 2) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ)) ^ 2) ^ 2
        = (Real.sqrt (Real.sqrt 2) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ)) ^ 4 := by ring
      _ ≤ (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) ^ 4 := h1
      _ = ((SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) ^ 2) ^ 2 := by ring
  have h3 : (Real.sqrt (Real.sqrt 2) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ)) ^ 2 ≤
      (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) ^ 2 := by
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)] at this
  have h4 := Real.sqrt_le_sqrt h3
  rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)),
    Real.sqrt_sq (Nat.cast_nonneg _)] at h4
