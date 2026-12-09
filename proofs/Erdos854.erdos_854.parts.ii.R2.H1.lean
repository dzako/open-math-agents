import OMAReductions.R_Erdos854_erdos_854_parts_ii_R2

theorem OMA.solution : OMA.R_Erdos854_erdos_854_parts_ii_R2.H1 := by
  rintro ⟨m, hm, hfreq⟩
  refine ⟨((m : ℝ))⁻¹, inv_pos.mpr (by exact_mod_cast hm), ?_⟩
  refine hfreq.mono fun k hk => ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hk_real : (Erdos854.maxGap (Erdos854.kthPrimorial k) : ℝ) ≤
      (m : ℝ) * ((Erdos854.gapSet (Erdos854.kthPrimorial k)).card : ℝ) := by
    exact_mod_cast hk
  rw [inv_mul_le_iff₀ hm_pos]
  exact hk_real
