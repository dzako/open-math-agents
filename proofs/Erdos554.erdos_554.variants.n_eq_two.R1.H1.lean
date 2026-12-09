import OMAReductions.R_Erdos554_erdos_554_variants_n_eq_two_R1

open Filter SimpleGraph

theorem OMA.solution : OMA.R_Erdos554_erdos_554_variants_n_eq_two_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ε⁻¹
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (inv_pos.mpr hε) hM
  obtain ⟨K, hK⟩ := h M
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hpos, hmul⟩ := hK k hk
  have hden_pos : (0 : ℝ) < (SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ) := by
    exact_mod_cast hpos
  have hnum_nn : (0 : ℝ) ≤ (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ) :=
    Nat.cast_nonneg _
  have hmul_r : (M : ℝ) * (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ) ≤
      (SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ) := by
    exact_mod_cast hmul
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
  rw [div_lt_iff₀ hden_pos]
  have hinv : ε⁻¹ * (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ) ≤
      (SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hM.le hnum_nn) hmul_r
  have hlt : (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ) <
      ε * (SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ) := by
    have h1 : (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ) ≤
        ε * ((M : ℝ) * (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ)) := by
      have hεM : (1 : ℝ) < ε * (M : ℝ) := by
        calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
          _ < ε * (M : ℝ) := mul_lt_mul_of_pos_left hM hε
      nlinarith
    have h2 : ε * ((M : ℝ) * (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ)) ≤
        ε * (SimpleGraph.multicolourGraphRamsey k (completeGraph (Fin 3)) : ℝ) :=
      mul_le_mul_of_nonneg_left hmul_r hε.le
    by_cases hz : (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ) = 0
    · rw [hz]; positivity
    · have hnum_pos : (0 : ℝ) < (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ) :=
        lt_of_le_of_ne hnum_nn (Ne.symm hz)
      have hεM : (1 : ℝ) < ε * (M : ℝ) := by
        calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
          _ < ε * (M : ℝ) := mul_lt_mul_of_pos_left hM hε
      have hstrict : (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ) <
          ε * ((M : ℝ) * (SimpleGraph.multicolourGraphRamsey k (cycleGraph 5) : ℝ)) := by
        nlinarith
      exact lt_of_lt_of_le hstrict h2
  exact hlt
