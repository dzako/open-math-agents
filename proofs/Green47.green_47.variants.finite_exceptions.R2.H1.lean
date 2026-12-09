import OMAReductions.R_Green47_green_47_variants_finite_exceptions_R2

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_Green47_green_47_variants_finite_exceptions_R2.H1 := by
  intro hcore A hA
  rcases hcore A hA with ⟨C, N₀, hN₀⟩ | hpoly
  · left
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.sqrt (C : ℝ) * (2 : ℝ) ^ 100, eventually_atTop.mpr ⟨max N₀ 2, fun X hX => ?_⟩⟩
    have hXN : N₀ ≤ X := le_trans (le_max_left _ _) hX
    have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
    have hlogX_pos : 0 < Real.log (X : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hlogX_pos.le 100))]
    have hlog2_lt1 : Real.log 2 < 1 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 := Real.log_lt_log (by norm_num) h1
      rwa [Real.log_exp] at h2
    have hL_ge1 : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hlogX_le : Real.log (X : ℝ) ≤ 2 * (Nat.log 2 X : ℝ) := by
      have h1 : (X : ℝ) < (2 : ℝ) ^ (Nat.log 2 X + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
      have h2 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < X)) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      have hL1R : (1 : ℝ) ≤ (Nat.log 2 X : ℝ) := by exact_mod_cast hL_ge1
      nlinarith
    have hcoreR : ((A ∩ Set.Iic X).ncard : ℝ) ^ 2 * (Nat.log 2 X : ℝ) ^ 200 ≤ (C : ℝ) * (X : ℝ) := by
      exact_mod_cast hN₀ X hXN
    have hpow200 : (Real.log (X : ℝ)) ^ 200 ≤ (2 : ℝ) ^ 200 * (Nat.log 2 X : ℝ) ^ 200 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hlogX_pos.le hlogX_le 200
    have hsq : (((A ∩ Set.Iic X).ncard : ℝ) * (Real.log (X : ℝ)) ^ 100) ^ 2 ≤
        (Real.sqrt (C : ℝ) * (2 : ℝ) ^ 100 * Real.sqrt (X : ℝ)) ^ 2 := by
      have hL : (((A ∩ Set.Iic X).ncard : ℝ) * (Real.log (X : ℝ)) ^ 100) ^ 2 =
          ((A ∩ Set.Iic X).ncard : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 200 := by ring
      have hR : (Real.sqrt (C : ℝ) * (2 : ℝ) ^ 100 * Real.sqrt (X : ℝ)) ^ 2 =
          (2 : ℝ) ^ 200 * ((C : ℝ) * (X : ℝ)) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg C), Real.sq_sqrt (Nat.cast_nonneg X)]
        ring
      rw [hL, hR]
      calc ((A ∩ Set.Iic X).ncard : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 200
          ≤ ((A ∩ Set.Iic X).ncard : ℝ) ^ 2 * ((2 : ℝ) ^ 200 * (Nat.log 2 X : ℝ) ^ 200) :=
            mul_le_mul_of_nonneg_left hpow200 (sq_nonneg _)
        _ = (2 : ℝ) ^ 200 * (((A ∩ Set.Iic X).ncard : ℝ) ^ 2 * (Nat.log 2 X : ℝ) ^ 200) := by ring
        _ ≤ (2 : ℝ) ^ 200 * ((C : ℝ) * (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hcoreR (by positivity)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hlogX_pos.le 100)),
      Real.sqrt_sq (by positivity)] at hsqrt
    have hdiv := div_le_div_of_nonneg_right hsqrt (pow_pos hlogX_pos 100).le
    rw [mul_div_cancel_right₀ _ (pow_pos hlogX_pos 100).ne'] at hdiv
    linarith [show Real.sqrt (C : ℝ) * (2 : ℝ) ^ 100 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100 =
      Real.sqrt (C : ℝ) * (2 : ℝ) ^ 100 * (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 100) by ring]
  · exact Or.inr hpoly
