import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1

open Filter
open scoped Topology Real

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1.H2 := by
  intro C
  have hlim : Tendsto (fun u : ℝ => (2 + 4 * Real.log u) ^ C / u) atTop (𝓝 0) := by
    have hlog : Tendsto (fun u : ℝ => Real.log u / u ^ (1 / ((C : ℝ) + 1))) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / ((C : ℝ) + 1))).tendsto_div_nhds_zero
      exact h
    have h1 : Tendsto (fun u : ℝ => (2 + 4 * Real.log u) / u ^ (1 / ((C : ℝ) + 1))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun u : ℝ => 2 / u ^ (1 / ((C : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
      have hsum := h2.add (hlog.const_mul 4)
      simpa [add_div, mul_div_assoc] using hsum
    have hpow := h1.pow C
    by_cases hC0 : C = 0
    · subst hC0
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
    · have hpow0 : Tendsto (fun u : ℝ => ((2 + 4 * Real.log u) / u ^ (1 / ((C : ℝ) + 1))) ^ C) atTop (𝓝 0) := by
        simpa [zero_pow hC0] using hpow
      refine squeeze_zero' ?_ ?_ hpow0
      · refine eventually_atTop.mpr ⟨1, fun u hu => ?_⟩
        have : 0 ≤ Real.log u := Real.log_nonneg hu
        positivity
      · refine eventually_atTop.mpr ⟨1, fun u hu => ?_⟩
        rw [div_pow, ← Real.rpow_natCast (u ^ (1 / ((C : ℝ) + 1))) C,
          ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ u)]
        have hexp : (1 / ((C : ℝ) + 1)) * (C : ℝ) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one (by positivity)]
          linarith
        have hden : u ^ ((1 / ((C : ℝ) + 1)) * (C : ℝ)) ≤ u := by
          conv_rhs => rw [← Real.rpow_one u]
          exact Real.rpow_le_rpow_of_exponent_le hu hexp
        have hnum_nn : 0 ≤ (2 + 4 * Real.log u) ^ C := by
          have : 0 ≤ Real.log u := Real.log_nonneg hu
          positivity
        exact div_le_div_of_nonneg_left hnum_nn (by positivity) hden
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hlog_atTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog_atTop.eventually_ge_atTop (max U 2)] with N hN
  have hNU : U ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ Real.log (N : ℝ) := le_trans (le_max_right _ _) hN
  intro m hm hm_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlogm : Real.log (m : ℝ) ≤ 4 * Real.log (Real.log (N : ℝ)) := by
    have h1 := Real.log_le_log hm_pos hm_le
    rwa [Real.log_pow] at h1
  have h2m : 2 + Real.log (m : ℝ) ≤ 2 + 4 * Real.log (Real.log (N : ℝ)) := by linarith
  have h2m_nn : 0 ≤ 2 + Real.log (m : ℝ) := by
    have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    linarith
  have hlt := hU (Real.log (N : ℝ)) hNU
  have hle : (2 + 4 * Real.log (Real.log (N : ℝ))) ^ C ≤ Real.log (N : ℝ) := by
    have := (div_lt_one (by linarith : 0 < Real.log (N : ℝ))).mp hlt
    linarith
  exact le_trans (pow_le_pow_left₀ h2m_nn h2m C) hle
