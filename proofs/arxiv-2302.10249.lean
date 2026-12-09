import OMAStatements.S_arxiv_2302_10249
import Mathlib
namespace OMA.P2302

open MeasureTheory

theorem mom_ne_zero {α : Type} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (r : ℝ) (hr : 0 < r) :
    OMA.S_arxiv_2302_10249.renyiMoment r μ ν ≠ 0 := by
  unfold OMA.S_arxiv_2302_10249.renyiMoment
  split_ifs with h
  · intro h0
    rw [lintegral_eq_zero_iff' ((Measure.measurable_rnDeriv μ ν).pow_const r).aemeasurable] at h0
    have h1 : μ.rnDeriv ν =ᵐ[ν] 0 := by
      filter_upwards [h0] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      rcases (ENNReal.rpow_eq_zero_iff.1 hx) with h | h
      · exact h.1
      · linarith [h.2]
    have h2 : μ = 0 := by
      rw [← Measure.withDensity_rnDeriv_eq μ ν h, withDensity_congr_ae h1, withDensity_zero]
    have hu : μ Set.univ = 1 := measure_univ
    rw [h2] at hu
    simp at hu
  · exact ENNReal.top_ne_zero

theorem key_pow (b : ENNReal) (hbt : b ≠ ⊤) (t : ℝ) (ht : 0 < t) : b ^ (t + 1) = b ^ t * b := by
  by_cases hb : b = 0
  · subst hb
    rw [ENNReal.zero_rpow_of_pos (by linarith), mul_zero]
  · rw [ENNReal.rpow_add _ _ hb hbt, ENNReal.rpow_one]

theorem holder_step {α : Type} [MeasurableSpace α] (μ ν π : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (q l : ℝ) (hq : 1 < q) (hl0 : 0 < l) (hl1 : l < 1) :
    OMA.S_arxiv_2302_10249.renyiMoment q μ π ≤
      OMA.S_arxiv_2302_10249.renyiMoment (q / l) μ ν ^ l *
        OMA.S_arxiv_2302_10249.renyiMoment ((q - l) / (1 - l)) ν π ^ (1 - l) := by
  have hs : 0 < (q - l) / (1 - l) := div_pos (by linarith) (by linarith)
  have hY := mom_ne_zero μ ν (q / l) (div_pos (by linarith) hl0)
  have hZ := mom_ne_zero ν π ((q - l) / (1 - l)) hs
  by_cases hμν : μ ≪ ν
  · by_cases hνπ : ν ≪ π
    · have hμπ : μ ≪ π := hμν.trans hνπ
      unfold OMA.S_arxiv_2302_10249.renyiMoment
      rw [if_pos hμν, if_pos hνπ, if_pos hμπ]
      have ha : ∀ᵐ x ∂π, μ.rnDeriv π x ^ q =
          ν.rnDeriv π x * (μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ (q - 1)) := by
        filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := π) hμν, Measure.rnDeriv_lt_top ν π]
          with x hx hlt
        rw [← hx, Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
        have := key_pow (ν.rnDeriv π x) hlt.ne (q - 1) (by linarith)
        rw [sub_add_cancel] at this
        rw [this]; ring
      have hf : AEMeasurable (fun x => μ.rnDeriv ν x ^ q) ν :=
        ((Measure.measurable_rnDeriv μ ν).pow_const q).aemeasurable
      have hg : AEMeasurable (fun x => ν.rnDeriv π x ^ (q - 1)) ν :=
        ((Measure.measurable_rnDeriv ν π).pow_const (q - 1)).aemeasurable
      have hF : AEMeasurable (fun x => μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ (q - 1)) π :=
        (((Measure.measurable_rnDeriv μ ν).pow_const q).mul
          ((Measure.measurable_rnDeriv ν π).pow_const (q - 1))).aemeasurable
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.inv_one_sub_inv hl0 hl1)
        hf hg
      have hf' : ∫⁻ x, (fun x => μ.rnDeriv ν x ^ q) x ^ l⁻¹ ∂ν = ∫⁻ x, μ.rnDeriv ν x ^ (q / l) ∂ν := by
        apply lintegral_congr
        intro x
        simp only
        rw [← ENNReal.rpow_mul, div_eq_mul_inv]
      have hg' : ∫⁻ x, (fun x => ν.rnDeriv π x ^ (q - 1)) x ^ (1 - l)⁻¹ ∂ν =
          ∫⁻ x, ν.rnDeriv π x ^ ((q - l) / (1 - l)) ∂π := by
        have hmeas : AEMeasurable (fun x => ν.rnDeriv π x ^ ((q - 1) * (1 - l)⁻¹)) π :=
          ((Measure.measurable_rnDeriv ν π).pow_const _).aemeasurable
        simp only
        simp_rw [← ENNReal.rpow_mul]
        rw [← lintegral_rnDeriv_mul hνπ hmeas]
        apply lintegral_congr_ae
        filter_upwards [Measure.rnDeriv_lt_top ν π] with x hlt
        have ht : 0 < (q - 1) * (1 - l)⁻¹ := mul_pos (by linarith) (inv_pos.2 (by linarith))
        have := key_pow (ν.rnDeriv π x) hlt.ne _ ht
        have e : (q - l) / (1 - l) = (q - 1) * (1 - l)⁻¹ + 1 := by
          field_simp [show (1 - l) ≠ 0 by linarith]
          ring
        rw [e, this, mul_comm]
      calc ∫⁻ x, μ.rnDeriv π x ^ q ∂π
          = ∫⁻ x, ν.rnDeriv π x * (μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ (q - 1)) ∂π :=
            lintegral_congr_ae ha
        _ = ∫⁻ x, μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ (q - 1) ∂ν :=
            lintegral_rnDeriv_mul hνπ hF
        _ = ∫⁻ x, ((fun x => μ.rnDeriv ν x ^ q) * (fun x => ν.rnDeriv π x ^ (q - 1))) x ∂ν := rfl
        _ ≤ _ := hH
        _ = _ := by rw [hf', hg', one_div, one_div, inv_inv, inv_inv]
    · have hZt : OMA.S_arxiv_2302_10249.renyiMoment ((q - l) / (1 - l)) ν π = ⊤ := by
        unfold OMA.S_arxiv_2302_10249.renyiMoment; rw [if_neg hνπ]
      rw [hZt, ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top]
      · exact le_top
      · intro h0
        rcases ENNReal.rpow_eq_zero_iff.1 h0 with h | h
        · exact hY h.1
        · linarith [h.2]
  · have hYt : OMA.S_arxiv_2302_10249.renyiMoment (q / l) μ ν = ⊤ := by
      unfold OMA.S_arxiv_2302_10249.renyiMoment; rw [if_neg hμν]
    rw [hYt, ENNReal.top_rpow_of_pos hl0, ENNReal.top_mul]
    · exact le_top
    · intro h0
      rcases ENNReal.rpow_eq_zero_iff.1 h0 with h | h
      · exact hZ h.1
      · linarith [h.2]

end OMA.P2302

open MeasureTheory OMA.P2302 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10249.main := by
  intro α _ μ ν π _ _ _ q l hq hl0 hl1
  have hH := holder_step μ ν π q l hq hl0 hl1
  unfold OMA.S_arxiv_2302_10249.renyi
  have hlog : ENNReal.log (OMA.S_arxiv_2302_10249.renyiMoment q μ π) ≤
      ((l : ℝ) : EReal) * ENNReal.log (OMA.S_arxiv_2302_10249.renyiMoment (q / l) μ ν) +
        ((1 - l : ℝ) : EReal) *
          ENNReal.log (OMA.S_arxiv_2302_10249.renyiMoment ((q - l) / (1 - l)) ν π) := by
    rw [← ENNReal.log_rpow, ← ENNReal.log_rpow, ← ENNReal.log_mul_add]
    exact ENNReal.log_le_log hH
  have e1 : (q - l) / (q - 1) * (q / l - 1)⁻¹ = (q - 1)⁻¹ * l := by
    have : q - l ≠ 0 := by linarith
    have : q - 1 ≠ 0 := by linarith
    have : l ≠ 0 := by linarith
    field_simp
  have e2 : ((q - l) / (1 - l) - 1)⁻¹ = (q - 1)⁻¹ * (1 - l) := by
    have h1 : 1 - l ≠ 0 := by linarith
    rw [show (q - l) / (1 - l) - 1 = (q - 1) / (1 - l) by field_simp; ring, inv_div,
      div_eq_inv_mul]
  have hc : (0 : EReal) ≤ (((q - 1)⁻¹ : ℝ) : EReal) := by
    exact_mod_cast (inv_pos.2 (by linarith : (0 : ℝ) < q - 1)).le
  rw [← mul_assoc, ← EReal.coe_mul, e1, e2, EReal.coe_mul, EReal.coe_mul, mul_assoc, mul_assoc,
    ← EReal.left_distrib_of_nonneg_of_ne_top hc (EReal.coe_ne_top _)]
  exact mul_le_mul_of_nonneg_left hlog hc
