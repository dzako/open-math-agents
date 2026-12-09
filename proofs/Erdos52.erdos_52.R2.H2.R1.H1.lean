import OMAReductions.R_Erdos52_erdos_52_R2_H2_R1

open scoped Pointwise

theorem OMA.solution :
    OMA.R_Erdos52_erdos_52_R2_H2_R1.H1 := by
  intro hcore ε hε0 _hε1
  obtain ⟨k0, hk0⟩ := exists_nat_gt (2 / ε)
  set k : ℕ := max k0 3
  have hk3 : 3 ≤ k := le_max_right _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2k_le : 2 / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk_pos]
    have h1 : 2 / ε < (k : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast le_max_left k0 3)
    have h2 := (div_lt_iff₀ hε0).mp h1
    linarith
  obtain ⟨K, M, hM, hA⟩ := hcore k hk3
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  refine ⟨K, 1 / (M : ℝ), by positivity, fun A hA2 hmax => ?_⟩
  have hA1R : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ A.card)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by linarith
  have hmax2 : (max (A + A).card (A * A).card : ℝ) <
      (1 / (M : ℝ)) * (A.card : ℝ) ^ (2 - 2 / (k : ℝ)) :=
    lt_of_lt_of_le hmax (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hA1R (by linarith)) (by positivity))
  have hmul : (M : ℝ) * (max (A + A).card (A * A).card : ℝ) <
      (A.card : ℝ) ^ (2 - 2 / (k : ℝ)) := by
    have h1 := mul_lt_mul_of_pos_left hmax2 hM_pos
    rwa [← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul] at h1
  have hpow : ((M : ℝ) * (max (A + A).card (A * A).card : ℝ)) ^ k <
      ((A.card : ℝ) ^ (2 - 2 / (k : ℝ))) ^ k :=
    pow_lt_pow_left₀ hmul (by positivity) (by omega)
  have hrhs : ((A.card : ℝ) ^ (2 - 2 / (k : ℝ))) ^ k = (A.card : ℝ) ^ (2 * k - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]
    have hexp : (2 - 2 / (k : ℝ)) * (k : ℝ) = ((2 * k - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]
      push_cast
      field_simp [hk_pos.ne']
    rw [hexp, Real.rpow_natCast]
  rw [hrhs] at hpow
  have hnat_lt : (M * max (A + A).card (A * A).card) ^ k < A.card ^ (2 * k - 2) := by
    exact_mod_cast hpow
  obtain ⟨I, a, d, hd, hI, hIpow⟩ := hA A hA2 hnat_lt
  refine ⟨I, a, d, hd, hI, ?_⟩
  have hIreal : (A.card : ℝ) ^ ((2 * k - 1 : ℕ) : ℝ) ≤ ((I.card : ℝ) ^ 2) ^ (k : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hIpow
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hIreal
    (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  rw [← Real.rpow_mul hA_pos.le, ← Real.rpow_mul (sq_nonneg _),
    mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hroot
  have hexp2 : ((2 * k - 1 : ℕ) : ℝ) * (1 / (k : ℝ)) = 2 - 1 / (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
    push_cast
    field_simp [hk_pos.ne']
  rw [hexp2] at hroot
  have hle_exp : 2 - ε / 2 ≤ 2 - 1 / (k : ℝ) := by
    have hhalf : 1 / (k : ℝ) = (2 / (k : ℝ)) / 2 := by ring
    linarith
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hA1R hle_exp) hroot
