import OMAReductions.R_Green36_green_36_R1_H2_R1

open Filter
open scoped Pointwise Classical

theorem OMA.solution :
    OMA.R_Green36_green_36_R1_H2_R1.H1 := by
  intro hcore d N hd
  obtain ⟨n, hnN, hn1, H, hAdd, hFin, A, B, hH, hAB, hProp⟩ := hcore d N hd
  refine ⟨n, hnN, hn1, H, hAdd, hFin, A, B, ?_, ?_, hProp⟩
  · have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hH_R : ((Nat.card H : ℝ) ^ (d : ℝ)) ≤ (n : ℝ) ^ ((2 * d + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact_mod_cast hH
    have h1 := Real.rpow_le_rpow (by positivity) hH_R (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hdpos.ne', Real.rpow_one] at h1
    have hexp : ((2 * d + 1 : ℕ) : ℝ) * (1 / (d : ℝ)) = 2 + 1 / (d : ℝ) := by
      push_cast; field_simp [hdpos.ne']
    rwa [hexp] at h1
  · intro i
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hAB_R : (n : ℝ) ^ ((2 * d - 1 : ℕ) : ℝ) ≤ (((A i).card : ℝ) * ((B i).card : ℝ)) ^ (d : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact_mod_cast hAB i
    have h1 := Real.rpow_le_rpow (by positivity) hAB_R (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hdpos.ne', Real.rpow_one] at h1
    have hexp : ((2 * d - 1 : ℕ) : ℝ) * (1 / (d : ℝ)) = 2 - 1 / (d : ℝ) := by
      have h2d : 1 ≤ 2 * d := by omega
      rw [Nat.cast_sub h2d]
      push_cast; field_simp [hdpos.ne']
    rwa [hexp] at h1
