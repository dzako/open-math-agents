import OMAStatements.S_arxiv_2312_14875

open Filter Topology
open scoped Matrix.Norms.Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_14875.main := by
  intro n G
  constructor
  · intro hG
    have hnorm : Tendsto (fun k : ℕ => ‖G ^ k‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hG)
    have hev : ∀ᶠ k : ℕ in atTop, ‖G ^ k‖ < (‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ + 1)⁻¹ :=
      hnorm.eventually (gt_mem_nhds (inv_pos.mpr (by positivity)))
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hlt := hN (N + 1) (Nat.le_succ N)
    have h1 := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ G N
    have hprod : (‖G ^ (N + 1)‖₊ : NNReal) * ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖₊ < 1 := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, NNReal.coe_one]
      have hpos : 0 ≤ ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ := norm_nonneg _
      by_cases h0 : ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ = 0
      · simp [h0]
      · calc ‖G ^ (N + 1)‖ * ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖
            < (‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ + 1)⁻¹ *
              ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ :=
                mul_lt_mul_of_pos_right hlt (lt_of_le_of_ne hpos (Ne.symm h0))
          _ ≤ 1 := by
                rw [inv_mul_le_iff₀ (by positivity), mul_one]
                linarith
    refine h1.trans_lt ?_
    rw [← ENNReal.coe_mul_rpow]
    have hlt_e : ((‖G ^ (N + 1)‖₊ * ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖₊ : NNReal) : ENNReal) < 1 :=
      ENNReal.coe_lt_one_iff.mpr hprod
    have hexp : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    calc ((‖G ^ (N + 1)‖₊ * ‖(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖₊ : NNReal) : ENNReal) ^
          (1 / ((N : ℝ) + 1))
        < (1 : ENNReal) ^ (1 / ((N : ℝ) + 1)) :=
          ENNReal.rpow_lt_rpow hlt_e hexp
      _ = 1 := ENNReal.one_rpow _
  · intro hsr
    have hgelf := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius G
    have hne_top : spectralRadius ℂ G ≠ ⊤ := ne_top_of_lt hsr
    have htoReal : (spectralRadius ℂ G).toReal < 1 := by
      simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hsr
    let r : ℝ := ((spectralRadius ℂ G).toReal + 1) / 2
    have hr0 : 0 ≤ (spectralRadius ℂ G).toReal := ENNReal.toReal_nonneg
    have hr_lt_one : r < 1 := by dsimp [r]; linarith
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hsr_lt_r : spectralRadius ℂ G < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal hne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by dsimp [r]; linarith)
    have hev : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (‖G ^ k‖ ^ (1 / (k : ℝ))) < ENNReal.ofReal r :=
      hgelf.eventually (gt_mem_nhds hsr_lt_r)
    have hbound : ∀ᶠ k : ℕ in atTop, ‖G ^ k‖ ≤ r ^ k := by
      filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have h1 : ‖G ^ k‖ ^ (1 / (k : ℝ)) < r :=
        (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hk
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1.le hk_pos.le
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at h2
      exact h2
    have hr_tendsto : Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr_tendsto
        (Eventually.of_forall fun k => norm_nonneg _) hbound)
