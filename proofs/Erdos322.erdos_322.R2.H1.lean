import OMAReductions.R_Erdos322_erdos_322_R2

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_Erdos322_erdos_322_R2.H1 := by
  intro hcore k hk
  obtain ⟨m, hm, hinf⟩ := hcore k hk
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨1 / (m : ℝ), one_div_pos.mpr hm_posR, ?_⟩
  refine hinf.mono fun n hn => ?_
  rw [Set.mem_setOf_eq] at hn ⊢
  have h1 : (n : ℝ) < (Erdos322.representationCount k n : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hn
  have hpow := Real.rpow_lt_rpow (Nat.cast_nonneg n) h1 (one_div_pos.mpr hm_posR)
  rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hm_posR.ne', Real.rpow_one] at hpow
  exact hpow
