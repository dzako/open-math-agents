import OMAReductions.R_Erdos564_erdos_564_R1_H1_R1_H2_R1

open Filter

theorem OMA.solution :
    OMA.R_Erdos564_erdos_564_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨D, K, hD, hK⟩
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  refine ⟨1 / (D : ℝ), by positivity, eventually_atTop.mpr ⟨K, fun k hk m hf => ?_⟩⟩
  obtain ⟨r, hkr, hg⟩ := hK k hk m hf
  refine ⟨r, ?_, hg⟩
  have hkrR : (k : ℝ) ≤ (D : ℝ) * (r : ℝ) := by exact_mod_cast hkr
  have hdiv := div_le_div_of_nonneg_right hkrR hD_pos.le
  rw [mul_div_cancel_left₀ _ hD_pos.ne'] at hdiv
  linarith [show (1 / (D : ℝ)) * (k : ℝ) = (k : ℝ) / (D : ℝ) by ring]
