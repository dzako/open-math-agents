import OMAStatements.S_mo_278928
import Mathlib.Analysis.Fourier.LpSpace

namespace MO278928

open MeasureTheory Set OMA.S_mo_278928
open scoped ENNReal

noncomputable def model (x : ℝ) : ℂ := (x / (1 + x^2) : ℝ)

noncomputable def remainder (β : ℝ → ℝ) (x : ℝ) : ℂ :=
  cutoffReciprocal β x - model x

theorem continuous_model : Continuous model := by
  unfold model
  exact Complex.continuous_ofReal.comp
    (continuous_id.div (by fun_prop) fun _ => by positivity)

theorem continuous_cutoff {β : ℝ → ℝ} (hβ : Continuous β)
    (hzero : ∃ δ > 0, ∀ x : ℝ, |x| < δ → β x = 1) :
    Continuous (cutoffReciprocal β) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨δ, hδ, h⟩ := hzero
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with y hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    simp [cutoffReciprocal, h y hy]
  · exact Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.sub hβ.continuousAt).div continuousAt_id hx)

theorem model_memLp : MemLp model 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm continuous_model.aestronglyMeasurable).mpr
  apply Integrable.mono' integrable_inv_one_add_sq
    ((continuous_model.norm.pow 2).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    have hp : 0 < 1+x^2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖model x‖^2 ≤ _
    simp only [model, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hp]
    nlinarith [sq_nonneg x]

theorem remainder_integrable {β : ℝ → ℝ} (hβ : Continuous β)
    (hs : ∀ x ∉ Icc (-1 : ℝ) 1, β x = 0)
    (hzero : ∃ δ > 0, ∀ x : ℝ, |x| < δ → β x = 1) :
    Integrable (remainder β) ∧ MemLp (remainder β) 2 volume := by
  have hc : Continuous (remainder β) := (continuous_cutoff hβ hzero).sub continuous_model
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hc.continuousOn
  let K := max 1 (2*M)
  have hk : 1 ≤ K := le_max_left _ _
  have hb (x : ℝ) : ‖remainder β x‖ ≤ K * (1+x^2)⁻¹ := by
    have hp : 0 < 1+x^2 := by positivity
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
      have hleft : 0 ≤ 1+x := by linarith [hx.1]
      have hright : 0 ≤ 1-x := by linarith [hx.2]
      have hxs : x^2 ≤ 1 := by nlinarith [mul_nonneg hleft hright]
      rw [← div_eq_mul_inv, le_div_iff₀ hp]
      calc
        ‖remainder β x‖ * (1+x^2) ≤ M * (1+x^2) :=
          mul_le_mul_of_nonneg_right (hM x hx) hp.le
        _ ≤ 2*M := by nlinarith [mul_nonneg hM₀ (sub_nonneg.mpr hxs)]
        _ ≤ K := le_max_right _ _
    · have hx' : 1 ≤ |x| := by
        by_contra! h
        exact hx ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
      have hxn : x ≠ 0 := by intro h; norm_num [h] at hx'
      have he : remainder β x = ((1/(x*(1+x^2)) : ℝ) : ℂ) := by
        unfold remainder cutoffReciprocal model
        rw [hs x hx, sub_zero, ← Complex.ofReal_sub]
        congr 1
        field_simp; ring
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one, abs_mul,
        abs_of_pos hp, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by positivity) hp).mpr
      have hmul : 1+x^2 ≤ |x| * (1+x^2) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hx' hp.le
      exact mul_le_mul hk hmul (hp.le) (zero_le_one.trans hk)
  have hr : Integrable (remainder β) :=
    (integrable_inv_one_add_sq.const_mul K).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  refine ⟨hr, ?_⟩
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply (integrable_inv_one_add_sq.const_mul (K^2)).mono'
    ((hc.norm.pow 2).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun x => by
    have hp : 0 < 1+x^2 := by positivity
    change ‖‖remainder β x‖^2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖remainder β x‖)]
    calc
      ‖remainder β x‖^2 ≤ (K * (1+x^2)⁻¹)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
      _ = K^2 * ((1+x^2)⁻¹)^2 := mul_pow _ _ _
      _ ≤ K^2 * (1+x^2)⁻¹ := by
        have hle : (1+x^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr hle)]) (sq_nonneg _)

theorem cutoff_memLp {β : ℝ → ℝ} (hβ : Continuous β)
    (hs : ∀ x ∉ Icc (-1 : ℝ) 1, β x = 0)
    (hzero : ∃ δ > 0, ∀ x : ℝ, |x| < δ → β x = 1) :
    MemLp (cutoffReciprocal β) 2 volume := by
  have h := (remainder_integrable hβ hs hzero).2.add model_memLp
  have he : remainder β + model = cutoffReciprocal β := by
    funext x
    exact sub_add_cancel _ _
  rwa [he] at h

end MO278928

namespace MO278928

open MeasureTheory Set OMA.S_mo_278928
open scoped ENNReal FourierTransform

private noncomputable def rate : ℂ := 2 * Real.pi
private noncomputable def weight : ℂ := -(Real.pi : ℂ) * Complex.I

noncomputable def spectrum : ℝ → ℂ :=
  fun w => weight * ((Ioi (0 : ℝ)).indicator (fun t => Complex.exp (-rate * t)) w -
    (Iic (0 : ℝ)).indicator (fun t => Complex.exp (rate * t)) w)

theorem spectrum_integrable : Integrable spectrum := by
  have hp : 0 < rate.re := by simp [rate, Real.pi_pos]
  have hl := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_mul_complex_Ioi (a := -rate) (by simpa) 0)
  have hr := (integrable_indicator_iff measurableSet_Iic).mpr
    (integrableOn_exp_mul_complex_Iic hp 0)
  exact (hl.sub hr).const_mul weight

theorem spectrum_bound (w : ℝ) : ‖spectrum w‖ ≤ Real.pi := by
  have hw : ‖weight‖ = Real.pi := by
    simp [weight, abs_of_nonneg Real.pi_pos.le]
  by_cases h : 0 < w
  · have hn : w ∉ Iic (0 : ℝ) := not_le.mpr h
    have hm : w ∈ Ioi (0 : ℝ) := h
    simp only [spectrum, indicator_of_mem hm, indicator_of_notMem hn, sub_zero, norm_mul, hw,
      Complex.norm_exp]
    apply mul_le_of_le_one_right Real.pi_pos.le
    apply Real.exp_le_one_iff.mpr
    norm_num [rate, Complex.mul_re, Complex.mul_im]
    nlinarith [mul_pos Real.pi_pos h]
  · have hn : w ∉ Ioi (0 : ℝ) := h
    have hh : w ∈ Iic (0 : ℝ) := le_of_not_gt h
    simp only [spectrum, indicator_of_notMem hn, indicator_of_mem hh, zero_sub, norm_mul, norm_neg, hw,
      Complex.norm_exp]
    apply mul_le_of_le_one_right Real.pi_pos.le
    apply Real.exp_le_one_iff.mpr
    norm_num [rate, Complex.mul_re, Complex.mul_im]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (show w ≤ 0 from hh)]

theorem spectrum_memLp : MemLp spectrum 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm spectrum_integrable.aestronglyMeasurable).mpr
  apply (spectrum_integrable.norm.const_mul Real.pi).mono'
    (spectrum_integrable.aestronglyMeasurable.norm.pow 2)
  exact Filter.Eventually.of_forall fun x => by
    change ‖‖spectrum x‖^2‖ ≤ Real.pi * ‖spectrum x‖
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (spectrum_bound x) (norm_nonneg _)

theorem inverse_spectrum_eq_model (x : ℝ) : 𝓕⁻ spectrum x = model x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  let a := -rate + rate * (x : ℂ) * Complex.I
  let b := rate + rate * (x : ℂ) * Complex.I
  have ha : a.re < 0 := by simp [a, rate, Real.pi_pos]
  have hb : 0 < b.re := by simp [b, rate, Real.pi_pos]
  have hpoint (w : ℝ) :
      Complex.exp (↑(-2 * Real.pi * w * -x) * Complex.I) • spectrum w =
        weight * ((Ioi (0 : ℝ)).indicator (fun t => Complex.exp (a*t)) w -
          (Iic (0 : ℝ)).indicator (fun t => Complex.exp (b*t)) w) := by
    have hp : Complex.exp (↑(-2 * Real.pi * w * -x) * Complex.I) *
        Complex.exp (-rate * w) = Complex.exp (a*w) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      dsimp [a, rate]
      ring
    have hq : Complex.exp (↑(-2 * Real.pi * w * -x) * Complex.I) *
        Complex.exp (rate * w) = Complex.exp (b*w) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      dsimp [b, rate]
      ring
    by_cases hw : w ∈ Ioi (0 : ℝ)
    · have hnot : w ∉ Iic (0 : ℝ) := not_le.mpr (show 0 < w from hw)
      simp only [spectrum, indicator_of_mem hw, indicator_of_notMem hnot,
        sub_zero, smul_eq_mul, ← hp]
      ring
    · have hn : w ∈ Iic (0 : ℝ) := le_of_not_gt (show ¬0 < w from hw)
      simp only [spectrum, indicator_of_notMem hw, indicator_of_mem hn,
        zero_sub, smul_eq_mul, ← hq]
      ring
  have hl := (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi ha 0)
  have hr := (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_mul_complex_Iic hb 0)
  simp_rw [hpoint]
  rw [integral_const_mul, integral_sub hl hr,
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iic,
    integral_exp_mul_complex_Ioi ha, integral_exp_mul_complex_Iic hb]
  have ha' : a ≠ 0 := by intro h; simp [h] at ha
  have hb' : b ≠ 0 := by intro h; simp [h] at hb
  have hc : (1 + (x : ℂ)^2) ≠ 0 := by
    exact_mod_cast (show (1 + x^2 : ℝ) ≠ 0 by positivity)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  unfold model weight
  push_cast
  field_simp [ha', hb', hc]
  dsimp [a, b, rate]
  ring_nf
  rw [Complex.I_sq]
  ring

end MO278928

namespace MO278928

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap InnerProductSpace ContDiff

private theorem ae_eq_of_schwartz {f g : ℝ → ℂ}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (h : ∀ φ : 𝓢(ℝ, ℂ), (∫ x, φ x • f x) = ∫ x, φ x • g x) :
    f =ᵐ[volume] g := by
  apply ae_eq_of_integral_contDiff_smul_eq hf hg
  intro φ hs hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have hs' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  simpa using h (hc'.toSchwartzMap hs')

private theorem integral_fourier_pair (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x • (𝓕 f) x) = ∫ x, (𝓕 g) x • f x := by
  have hf' : (innerₗ ℝ).flip = innerₗ ℝ := by
    ext
    rfl
  simpa only [smul_eq_mul, mul_comm, Real.instFourierTransform, FourierTransform.fourier, hf']
    using VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hf hg

private theorem integral_inverse_pair (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x • (𝓕⁻ f) x) = ∫ x, (𝓕⁻ g) x • f x := by
  have hc : Continuous (fun z : ℝ × ℝ => (-innerₗ ℝ) z.1 z.2) := by
    change Continuous (fun z : ℝ × ℝ => -⟪z.1, z.2⟫_ℝ)
    exact (continuous_inner : Continuous (fun z : ℝ × ℝ => ⟪z.1, z.2⟫_ℝ)).neg
  have hf' : (-innerₗ ℝ).flip = -innerₗ ℝ := by
    ext
    rfl
  simpa only [smul_eq_mul, mul_comm, Real.instFourierTransformInv, FourierTransformInv.fourierInv, hf']
    using VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ ℝ)
      Real.continuous_fourierChar hc hf hg

private theorem continuous_integral_fourier {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

theorem fourier_toLp_ae {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    ((𝓕 (hf₂.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  let L : Lp ℂ 2 volume := 𝓕 (hf₂.toLp f)
  apply ae_eq_of_schwartz ((Lp.memLp L).locallyIntegrable (by norm_num))
    (continuous_integral_fourier hf).locallyIntegrable
  intro φ
  have h := congrArg (fun D : 𝓢'(ℝ, ℂ) => D φ)
    (Lp.fourier_toTemperedDistribution_eq (hf₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h
  rw [integral_fourier_pair f φ hf φ.integrable]
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hf₂.coeFn_toLp] with x hx
  rw [hx, SchwartzMap.fourier_coe]

theorem fourierInv_toLp_ae {f : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    ((𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  let L : Lp ℂ 2 volume := 𝓕⁻ (hf₂.toLp f)
  have hc : Continuous (𝓕⁻ f) := by
    rw [show 𝓕⁻ f = (𝓕 f) ∘ fun x => -x from funext (Real.fourierInv_eq_fourier_neg f)]
    exact (continuous_integral_fourier hf).comp continuous_neg
  apply ae_eq_of_schwartz ((Lp.memLp L).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro φ
  have h := congrArg (fun D : 𝓢'(ℝ, ℂ) => D φ)
    (Lp.fourierInv_toTemperedDistribution_eq (hf₂.toLp f))
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at h
  rw [integral_inverse_pair f φ hf φ.integrable]
  refine h.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hf₂.coeFn_toLp] with x hx
  rw [hx, SchwartzMap.fourierInv_coe]

end MO278928

namespace MO278928

open MeasureTheory Set OMA.S_mo_278928
open scoped ENNReal FourierTransform ContDiff

private theorem fourier_model_ae :
    ((𝓕 (model_memLp.toLp model) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume] spectrum := by
  have he : (𝓕⁻ (spectrum_memLp.toLp spectrum) : Lp ℂ 2 volume) = model_memLp.toLp model := by
    apply Lp.ext
    have hh := fourierInv_toLp_ae spectrum_integrable spectrum_memLp
    filter_upwards [hh, model_memLp.coeFn_toLp] with x hx hmodel
    exact hx.trans ((inverse_spectrum_eq_model x).trans hmodel.symm)
  rw [← he, FourierTransform.fourier_fourierInv_eq]
  exact spectrum_memLp.coeFn_toLp

private theorem integral_fourier_bound (f : ℝ → ℂ) (w : ℝ) :
    ‖𝓕 f w‖ ≤ ∫ x, ‖f x‖ := by
  rw [Real.fourier_real_eq]
  simpa only [Circle.norm_smul] using
    (norm_integral_le_integral_norm (fun x : ℝ => Real.fourierChar (-(x*w)) • f x))

theorem cutoff_fourier_bound : type_of% @OMA.S_mo_278928.main := by
  intro β hβ hs hzero
  obtain ⟨hr, hr₂⟩ := remainder_integrable hβ.continuous hs hzero
  have hb := cutoff_memLp hβ.continuous hs hzero
  let g : ℝ → ℂ := fun w => 𝓕 (remainder β) w + spectrum w
  have he : hr₂.toLp (remainder β) + model_memLp.toLp model =
      hb.toLp (cutoffReciprocal β) := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun x => sub_add_cancel _ _
  have hae : ((𝓕 (hb.toLp (cutoffReciprocal β)) : Lp ℂ 2 volume) : ℝ → ℂ)
      =ᵐ[volume] g := by
    rw [← he, FourierTransform.fourier_add]
    apply (Lp.coeFn_add _ _).trans
    exact (fourier_toLp_ae hr hr₂).add fourier_model_ae
  let B := (∫ x, ‖remainder β x‖) + Real.pi
  have hg (w : ℝ) : ‖g w‖ ≤ B :=
    (norm_add_le _ _).trans (add_le_add (integral_fourier_bound _ _) (spectrum_bound w))
  refine ⟨hb, g, B+B, hae, 1, zero_lt_one, fun T _ τ => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hg _) (hg _))

end MO278928

theorem OMA.solution : type_of% @OMA.S_mo_278928.main := MO278928.cutoff_fourier_bound
