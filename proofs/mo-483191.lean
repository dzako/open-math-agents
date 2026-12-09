import OMAStatements.S_mo_483191

open MeasureTheory Set
open scoped FourierTransform

namespace OMA.S_mo_483191_Proof

private lemma fourier_apply_eq (f : ℝ → ℝ) (t : ℝ) :
    𝓕 (fun y => (f y : ℂ)) t =
      ∫ y : ℝ, Complex.exp ((-(2 * Real.pi * y * t) : ℝ) * Complex.I) * (f y : ℂ) := by
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
      (fun y => (f y : ℂ)) t = _
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  congr 1
  ext y
  rw [smul_eq_mul]
  congr 1
  change Complex.exp (↑(-2 * Real.pi * (t * y)) * Complex.I) = _
  push_cast
  ring_nf

private lemma integrable_exp_mul (f : ℝ → ℝ) (hf : Integrable f) (t : ℝ) :
    Integrable (fun y : ℝ => Complex.exp ((-(2 * Real.pi * y * t) : ℝ) * Complex.I) * (f y : ℂ)) := by
  refine Integrable.mono' hf.norm ?_ ?_
  · exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  · filter_upwards with y
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

private lemma fourier_re_eq (f : ℝ → ℝ) (hf : Integrable f) (t : ℝ) :
    (𝓕 (fun y => (f y : ℂ)) t).re = ∫ y : ℝ, Real.cos (2 * Real.pi * y * t) * f y := by
  rw [fourier_apply_eq, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_exp_mul f hf t)]
  congr 1
  ext y
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma fourier_im_eq_zero (f : ℝ → ℝ) (heven : Function.Even f) (hf : Integrable f) (t : ℝ) :
    (𝓕 (fun y => (f y : ℂ)) t).im = 0 := by
  rw [fourier_apply_eq, ← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm (integrable_exp_mul f hf t)]
  let h : ℝ → ℝ := fun y => -(Real.sin (2 * Real.pi * y * t) * f y)
  have h1 : (fun y : ℝ =>
      Complex.imCLM (Complex.exp ((-(2 * Real.pi * y * t) : ℝ) * Complex.I) * (f y : ℂ))) = h := by
    ext y
    simp only [h, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_mul]
  rw [h1]
  have hneg : ∀ y : ℝ, h (-y) = -h y := by
    intro y
    simp only [h, heven y]
    have : 2 * Real.pi * -y * t = -(2 * Real.pi * y * t) := by ring
    rw [this, Real.sin_neg]
    ring
  have hself : (∫ y : ℝ, h y) = -(∫ y : ℝ, h y) := by
    calc (∫ y : ℝ, h y) = ∫ y : ℝ, h (-y) := (MeasureTheory.integral_neg_eq_self h volume).symm
      _ = ∫ y : ℝ, -h y := by congr 1; ext y; exact hneg y
      _ = -(∫ y : ℝ, h y) := integral_neg h
  linarith

private lemma fourier_re_even (f : ℝ → ℝ) (hf : Integrable f) :
    Function.Even (fun t : ℝ => (𝓕 (fun y => (f y : ℂ)) t).re) := by
  intro t
  dsimp only
  rw [fourier_re_eq f hf (-t), fourier_re_eq f hf t]
  congr 1
  ext y
  have : 2 * Real.pi * y * (-t) = -(2 * Real.pi * y * t) := by ring
  rw [this, Real.cos_neg]

private lemma integral_fourier_re_eq (f : ℝ → ℝ) (hcont : Continuous f)
    (hf : Integrable f) (hFf : Integrable (𝓕 (fun y => (f y : ℂ)))) :
    ∫ t : ℝ, (𝓕 (fun y => (f y : ℂ)) t).re = f 0 := by
  have hcontC : Continuous (fun y => (f y : ℂ)) := Complex.continuous_ofReal.comp hcont
  have hfC : Integrable (fun y => (f y : ℂ)) := hf.ofReal
  have hinv := hcontC.fourierInv_fourier_eq hfC hFf
  have h0 : 𝓕⁻ (𝓕 (fun y => (f y : ℂ))) 0 = (f 0 : ℂ) := congrFun hinv 0
  have h0' : (∫ t : ℝ, 𝓕 (fun y => (f y : ℂ)) t) = (f 0 : ℂ) := by
    change VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ)
        (𝓕 (fun y => (f y : ℂ))) 0 = (f 0 : ℂ) at h0
    simpa [VectorFourier.fourierIntegral] using h0
  have hre := congrArg Complex.re h0'
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hFf] at hre
  simpa using hre

private lemma integral_Iic_zero_of_even {g : ℝ → ℝ} (heven : Function.Even g)
    (hg : Integrable g) :
    ∫ t in Iic (0 : ℝ), g t = (∫ t : ℝ, g t) / 2 := by
  have h1 : ∫ t in Iic (0 : ℝ), g t = ∫ t in Ici (0 : ℝ), g t := by
    have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
      Measure.measurePreserving_neg volume
    have hneg := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding g (Iic 0)
    have hpre : (Neg.neg ⁻¹' Iic (0 : ℝ)) = Ici (0 : ℝ) := by
      ext t; simp
    rw [hpre] at hneg
    rw [← hneg]
    congr 1; ext t; exact heven t
  have h2 : ∫ t in Ioi (0 : ℝ), g t = ∫ t in Ici (0 : ℝ), g t :=
    setIntegral_congr_set Ioi_ae_eq_Ici
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) := Set.Iic_disjoint_Ioi le_rfl
  have hsplit : (∫ t in Iic (0 : ℝ), g t) + ∫ t in Ioi (0 : ℝ), g t = ∫ t : ℝ, g t := by
    rw [← setIntegral_union hdisj measurableSet_Ioi hg.integrableOn hg.integrableOn,
      Iic_union_Ioi, setIntegral_univ]
  linarith

private lemma integral_Iic_pos_eq {g : ℝ → ℝ} (hg : Integrable g) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Iic x, g t = (∫ t in Iic (0 : ℝ), g t) + ∫ t in Ioc 0 x, g t := by
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 x) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1 ht2.1
  rw [← setIntegral_union hdisj measurableSet_Ioc hg.integrableOn hg.integrableOn,
    Iic_union_Ioc_eq_Iic hx]

private lemma integral_Iic_neg_eq {g : ℝ → ℝ} (heven : Function.Even g) (hg : Integrable g)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Iic (-x), g t = (∫ t in Iic (0 : ℝ), g t) - ∫ t in Ioc 0 x, g t := by
  have hdisj : Disjoint (Iic (-x)) (Ioc (-x) 0) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1 ht2.1
  have hsplit : (∫ t in Iic (-x), g t) + ∫ t in Ioc (-x) 0, g t = ∫ t in Iic (0 : ℝ), g t := by
    rw [← setIntegral_union hdisj measurableSet_Ioc hg.integrableOn hg.integrableOn,
      Iic_union_Ioc_eq_Iic (by linarith)]
  have hsym : ∫ t in Ioc (-x) 0, g t = ∫ t in Ioc 0 x, g t := by
    rw [← intervalIntegral.integral_of_le (by linarith : -x ≤ 0),
      ← intervalIntegral.integral_of_le hx]
    have hcomp := intervalIntegral.integral_comp_neg (a := -x) (b := 0) (f := g)
    simp only [neg_zero, neg_neg] at hcomp
    rw [← hcomp]
    congr 1; ext t; exact (heven t).symm
  linarith

private lemma integral_cos_eq_sineKernel (x y : ℝ) :
    ∫ t in (0 : ℝ)..x, Real.cos (2 * Real.pi * y * t) = OMA.S_mo_483191.sineKernel x y := by
  unfold OMA.S_mo_483191.sineKernel
  split_ifs with hy
  · simp [hy]
  · have hc : 2 * Real.pi * y ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hy
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun s => Real.sin (2 * Real.pi * y * s) / (2 * Real.pi * y))
          (Real.cos (2 * Real.pi * y * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s => 2 * Real.pi * y * s) (2 * Real.pi * y) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * y)
      have h2 := (Real.hasDerivAt_sin (2 * Real.pi * y * t)).comp t h1
      have h3 := h2.div_const (2 * Real.pi * y)
      simpa [Function.comp, mul_div_cancel_right₀ _ hc] using h3
    have hint : IntervalIntegrable (fun t => Real.cos (2 * Real.pi * y * t)) volume 0 x :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp

private lemma integral_Ioc_fourier_re_eq (f : ℝ → ℝ) (hf : Integrable f) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Ioc 0 x, (𝓕 (fun y => (f y : ℂ)) t).re =
      ∫ y : ℝ, f y * OMA.S_mo_483191.sineKernel x y := by
  simp_rw [fourier_re_eq f hf]
  let μ : Measure ℝ := volume.restrict (Ioc 0 x)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hprod_int : Integrable
      (Function.uncurry fun t y : ℝ => Real.cos (2 * Real.pi * y * t) * f y) (μ.prod volume) := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const (1 : ℝ)
    have hdom : Integrable (Function.uncurry fun (_ : ℝ) (y : ℝ) => (1 : ℝ) * ‖f y‖) (μ.prod volume) :=
      h1.mul_prod hf.norm
    refine hdom.mono' ?_ ?_
    · have hmeas_cos : AEStronglyMeasurable
          (fun p : ℝ × ℝ => Real.cos (2 * Real.pi * p.2 * p.1)) (μ.prod volume) :=
        (Real.continuous_cos.comp
          ((continuous_const.mul continuous_snd).mul continuous_fst)).aestronglyMeasurable
      have hmeas_f : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) (μ.prod volume) :=
        hf.aestronglyMeasurable.comp_snd
      exact hmeas_cos.mul hmeas_f
    · filter_upwards with ⟨t, y⟩
      simp only [Function.uncurry, norm_mul, one_mul, Real.norm_eq_abs]
      calc |Real.cos (2 * Real.pi * y * t)| * |f y| ≤ 1 * |f y| :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |f y| := one_mul _
  rw [MeasureTheory.integral_integral_swap hprod_int]
  congr 1
  ext y
  rw [integral_mul_const, ← intervalIntegral.integral_of_le hx, integral_cos_eq_sineKernel, mul_comm]

private theorem main_proof :
    ∀ (f : ℝ → ℝ), Function.Even f → Continuous f →
      Integrable f → Integrable (𝓕 (fun y => (f y : ℂ))) →
      (∀ t : ℝ, (𝓕 (fun y => (f y : ℂ)) t).im = 0) ∧
      ((∀ x : ℝ, 0 ≤ ∫ t in Iic x, (𝓕 (fun y => (f y : ℂ)) t).re) ↔
      (∀ x : ℝ, 0 ≤ x → |∫ y, f y * OMA.S_mo_483191.sineKernel x y| ≤ f 0 / 2)) := by
  intro f heven hcont hf hFf
  refine ⟨fourier_im_eq_zero f heven hf, ?_⟩
  let g : ℝ → ℝ := fun t => (𝓕 (fun y => (f y : ℂ)) t).re
  have hg_int : Integrable g := Complex.reCLM.integrable_comp hFf
  have hg_even : Function.Even g := fourier_re_even f hf
  have hg_tot : ∫ t : ℝ, g t = f 0 := integral_fourier_re_eq f hcont hf hFf
  have hg_half : ∫ t in Iic (0 : ℝ), g t = f 0 / 2 := by
    rw [integral_Iic_zero_of_even hg_even hg_int, hg_tot]
  constructor
  · intro hnonneg x hx
    have hpos := hnonneg x
    have hneg := hnonneg (-x)
    rw [integral_Iic_pos_eq hg_int hx, hg_half, integral_Ioc_fourier_re_eq f hf hx] at hpos
    rw [integral_Iic_neg_eq hg_even hg_int hx, hg_half, integral_Ioc_fourier_re_eq f hf hx] at hneg
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · intro hbound x
    rcases le_total 0 x with hx | hx
    · rw [integral_Iic_pos_eq hg_int hx, hg_half, integral_Ioc_fourier_re_eq f hf hx]
      have hb := abs_le.mp (hbound x hx)
      linarith
    · have hnx : 0 ≤ -x := by linarith
      have hx_eq : x = -(-x) := (neg_neg x).symm
      rw [hx_eq, integral_Iic_neg_eq hg_even hg_int hnx, hg_half,
        integral_Ioc_fourier_re_eq f hf hnx]
      have hb := abs_le.mp (hbound (-x) hnx)
      linarith

end OMA.S_mo_483191_Proof

theorem OMA.solution : type_of% @OMA.S_mo_483191.main :=
  OMA.S_mo_483191_Proof.main_proof
