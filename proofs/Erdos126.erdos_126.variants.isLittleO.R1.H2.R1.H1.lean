import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1

open Filter Asymptotics
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1.H1 := by
  intro hcore ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  set m : ℕ := max m0 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨K, hK1, hK⟩ := hcore m hm1
  refine eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
  obtain ⟨A, hAcard, hbound⟩ := hK k hk
  refine ⟨A, hAcard, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hmk_pos : (0 : ℝ) < (m : ℝ) * (k : ℝ) := mul_pos hm_pos hk_pos
  have hR : (m : ℝ) * (k : ℝ) * (((∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ k := by exact_mod_cast hbound
  have hdiv := div_le_div_of_nonneg_right hR hmk_pos.le
  rw [mul_div_cancel_left₀ _ hmk_pos.ne'] at hdiv
  have h1m : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have hm0' : 1 / ε < (m : ℝ) := lt_of_lt_of_le hm0 (by exact_mod_cast le_max_left m0 1)
    have := (div_lt_iff₀ hε).mp hm0'
    linarith
  have hmul : (1 / (m : ℝ)) * ((2 : ℝ) ^ k / (k : ℝ)) ≤ ε * (2 : ℝ) ^ k / (k : ℝ) := by
    have := mul_le_mul_of_nonneg_right h1m (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k / (k : ℝ))
    linarith [show ε * ((2 : ℝ) ^ k / (k : ℝ)) = ε * (2 : ℝ) ^ k / (k : ℝ) by ring]
  linarith [show (2 : ℝ) ^ k / ((m : ℝ) * (k : ℝ)) = (1 / (m : ℝ)) * ((2 : ℝ) ^ k / (k : ℝ)) by ring]
