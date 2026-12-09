import OMAReductions.R_Erdos455_erdos_455_R1_H2_R1

open Filter

theorem OMA.solution :
    OMA.R_Erdos455_erdos_455_R1_H2_R1.H1 := by
  intro hcore q hmono hq ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  set m : ℕ := max m0 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨D₀, hD₀⟩ := hcore q hmono hq m hm1
  refine eventually_atTop.mpr ⟨D₀, fun D hD M => ?_⟩
  have hR : (m : ℝ) * (((Finset.range M).filter (fun n => q (n + 1) - q n ≤ D ∧ 3 ∣ q (n + 1) - q n)).card : ℝ) ≤
      (D : ℝ) := by exact_mod_cast hD₀ D hD M
  have hdiv := div_le_div_of_nonneg_right hR hm_pos.le
  rw [mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
  have h1m : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have hm0' : 1 / ε < (m : ℝ) := lt_of_lt_of_le hm0 (by exact_mod_cast le_max_left m0 1)
    have := (div_lt_iff₀ hε).mp hm0'
    linarith
  have hmul := mul_le_mul_of_nonneg_right h1m (Nat.cast_nonneg D)
  linarith [show (D : ℝ) / (m : ℝ) = (1 / (m : ℝ)) * (D : ℝ) by ring]
