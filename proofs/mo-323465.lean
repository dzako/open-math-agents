import OMAStatements.S_mo_323465

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace
open OMA.S_mo_323465

namespace OMA.P_mo_323465

private noncomputable def dilate (R : ℝ) (hR : 0 < R) (f : SchwartzMap V ℂ) :
    SchwartzMap V ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := V) (Units.mk0 R⁻¹ (by positivity))) f

private lemma dilate_apply (R : ℝ) (hR : 0 < R) (f : SchwartzMap V ℂ) (x : V) :
    dilate R hR f x = f (R⁻¹ • x) := rfl

private lemma integral_dilate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : ℝ) (hR : 0 ≤ R) (g : V → F) :
    (∫ x, g (R⁻¹ • x)) = R ^ 3 • ∫ x, g x := by
  simpa only [finrank_euclideanSpace_fin] using
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V) g hR

private lemma fourier_dilate (R : ℝ) (hR : 0 < R) (f : SchwartzMap V ℂ) (ξ : V) :
    𝓕 (⇑(dilate R hR f)) ξ = R ^ 3 • 𝓕 (⇑f) (R • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  rw [← integral_dilate R hR.le (fun x ↦ 𝐞 (-⟪x, R • ξ⟫) • f x)]
  congr 1
  funext x
  rw [dilate_apply, real_inner_smul_left, real_inner_smul_right]
  congr 2
  field_simp

private lemma riesz_one (f : SchwartzMap V ℂ) :
    riesz 1 f 0 = ∫ x, (‖x‖⁻¹ : ℝ) • f x := by
  simp [riesz, Real.rpow_neg_one, Complex.real_smul]

private lemma riesz_dilate (R : ℝ) (hR : 0 < R) (f : SchwartzMap V ℂ) :
    riesz 1 (dilate R hR f) 0 = R ^ 2 • riesz 1 f 0 := by
  rw [riesz_one, riesz_one]
  calc
    (∫ x : V, (‖x‖⁻¹ : ℝ) • dilate R hR f x) =
        ∫ x : V, R⁻¹ • ((‖R⁻¹ • x‖⁻¹ : ℝ) • f (R⁻¹ • x)) := by
      congr 1
      funext x
      rw [dilate_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
        mul_inv_rev, inv_inv, smul_smul, mul_left_comm, inv_mul_cancel₀ hR.ne', mul_one]
    _ = R ^ 2 • ∫ x : V, (‖x‖⁻¹ : ℝ) • f x := by
      rw [integral_smul,
        integral_dilate R hR.le (fun x : V ↦ (‖x‖⁻¹ : ℝ) • f x), smul_smul]
      congr 1
      field_simp

/-- Multiplying a nonnegative bump by the squared radius makes its potential integrand
continuous at the origin and positive at a unit vector. -/
private lemma exists_riesz_pos : ∃ f : SchwartzMap V ℂ, 0 < ‖riesz 1 f 0‖ := by
  let b : ContDiffBump (0 : V) :=
    { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let f₀ : V → ℂ := fun x ↦ ((‖x‖ ^ 2 * b x : ℝ) : ℂ)
  have hc : HasCompactSupport f₀ :=
    (b.hasCompactSupport.mul_left (f := fun x : V ↦ ‖x‖ ^ 2)).comp_left
      (g := Complex.ofReal) (by simp)
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f₀ :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_norm_sq ℝ).mul b.contDiff)
  refine ⟨hc.toSchwartzMap hs, ?_⟩
  let g : V → ℝ := fun x ↦ ‖x‖ * b x
  have heq : ∀ x : V, (‖x‖⁻¹ : ℝ) • (hc.toSchwartzMap hs) x = (g x : ℂ) := by
    intro x
    change (‖x‖⁻¹ : ℝ) • ((‖x‖ ^ 2 * b x : ℝ) : ℂ) = (g x : ℂ)
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    dsimp [g]
    by_cases hx : ‖x‖ = 0
    · simp [hx]
    · field_simp
  rw [riesz_one]
  simp_rw [heq]
  rw [integral_complex_ofReal (μ := (volume : Measure V)) (f := g)]
  apply norm_pos_iff.mpr
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  have hg : Continuous g := continuous_norm.mul b.continuous
  let a : V := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have ha : ‖a‖ = 1 := by simp [a, EuclideanSpace.single]
  have hb : b a = 1 := b.one_of_mem_closedBall (by simp [Metric.mem_closedBall, dist_zero_right, ha, b])
  exact integral_pos_of_integrable_nonneg_nonzero hg
    (hg.integrable_of_hasCompactSupport (b.hasCompactSupport.mul_left (f := fun x : V ↦ ‖x‖)))
    (fun x ↦ mul_nonneg (norm_nonneg _) (b.nonneg' x)) (x := a) (by simp [g, ha, hb])

private noncomputable def density (s : ℝ) (f : SchwartzMap V ℂ) (x : V) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ s * ‖𝓕 (⇑f) x‖ ^ 2

private lemma integrable_density (s : ℝ) (f : SchwartzMap V ℂ) :
    Integrable (density s f) := by
  let weight : V → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (s / 2)
  have hw : weight.HasTemperateGrowth := Function.hasTemperateGrowth_one_add_norm_sq_rpow V _
  let g : SchwartzMap V ℂ := SchwartzMap.smulLeftCLM ℂ weight (𝓕 f)
  have hi := (g.memLp 2 volume).integrable_norm_pow (p := 2) (by decide)
  convert hi using 1
  funext x
  change density s f x = ‖g x‖ ^ 2
  rw [show g x = weight x • (𝓕 f) x from SchwartzMap.smulLeftCLM_apply_apply hw _ _]
  have hb : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
  have hw₀ : 0 ≤ weight x := Real.rpow_nonneg hb _
  simp only [density, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw₀, mul_pow,
    SchwartzMap.fourier_coe]
  dsimp [weight]
  rw [← Real.rpow_two ((1 + ‖x‖ ^ 2) ^ (s / 2)), ← Real.rpow_mul hb,
    div_mul_cancel₀ s (by norm_num)]

/-- The inverse dilation contracts the Fourier variable in the Sobolev weight. -/
private lemma sobolev_dilate_le (s : ℝ) (f : SchwartzMap V ℂ) (R : ℝ) (hR : 0 < R)
    (hR₁ : 1 ≤ R) :
    sobolevNorm s (dilate R hR f) ≤ Real.sqrt (R ^ 3) * sobolevNorm (max s 0) f := by
  let g : V → ℝ := fun x ↦ (1 + ‖R⁻¹ • x‖ ^ 2) ^ s * ‖𝓕 (⇑f) x‖ ^ 2
  have hg₀ (x : V) : 0 ≤ g x :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  have hb (x : V) : g x ≤ density (max s 0) f x := by
    have hn : ‖R⁻¹ • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR₁)
    change (1 + ‖R⁻¹ • x‖ ^ 2) ^ s * ‖𝓕 (⇑f) x‖ ^ 2 ≤
      (1 + ‖x‖ ^ 2) ^ max s 0 * ‖𝓕 (⇑f) x‖ ^ 2
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg ‖R⁻¹ • x‖))
      (le_max_left s 0)).trans
      (Real.rpow_le_rpow (by positivity)
        (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) 1) (le_max_right s 0))
  have hg : Continuous g := by
    apply Continuous.mul _ ((𝓕 f).continuous.norm.pow 2)
    apply Continuous.rpow_const (by fun_prop)
    intro x
    exact Or.inl (by positivity)
  have hi := integrable_density (max s 0) f
  have hgi := hi.mono_nonneg hg.aestronglyMeasurable (ae_of_all _ hg₀) (ae_of_all _ hb)
  have heq : density s (dilate R hR f) = fun x ↦ (R ^ 3) ^ 2 * g (R • x) := by
    funext x
    rw [density, fourier_dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hR 3), mul_pow]
    dsimp [g]
    rw [inv_smul_smul₀ hR.ne']
    ring
  change Real.sqrt (∫ x, density s (dilate R hR f) x) ≤
    Real.sqrt (R ^ 3) * Real.sqrt (∫ x, density (max s 0) f x)
  rw [heq, integral_const_mul]
  have hscale := integral_dilate R hR.le (fun x ↦ g (R • x))
  simp only [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, smul_eq_mul] at hscale
  have hrew : (R ^ 3) ^ 2 * (∫ x, g (R • x)) = R ^ 3 * ∫ x, g x := by
    rw [sq, mul_assoc, ← hscale]
  rw [hrew, Real.sqrt_mul (pow_nonneg hR.le 3)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (integral_mono hgi hi hb))
    (Real.sqrt_nonneg _)

end OMA.P_mo_323465

open OMA.P_mo_323465

/-- At exponent one, dilation gives quadratic growth of the potential and at most
three-halves power growth of the inhomogeneous Sobolev norm. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323465.main) := by
  intro h
  obtain ⟨s, C, hC⟩ := h 1 (by norm_num) (by norm_num)
  obtain ⟨f, hf⟩ := exists_riesz_pos
  let A := ‖riesz 1 f 0‖
  let B := max C 0 * sobolevNorm (max s 0) f
  have hA : 0 < A := hf
  have hB : 0 ≤ B := mul_nonneg (le_max_right C 0) (Real.sqrt_nonneg _)
  let t := 1 + B / A
  have ht : 1 ≤ t := le_add_of_nonneg_right (div_nonneg hB hA.le)
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hR : 0 < t ^ 2 := pow_pos ht₀ 2
  have hR₁ : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have hsqrt : Real.sqrt ((t ^ 2) ^ 3) = t ^ 3 := by
    rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul,
      Real.sqrt_sq (pow_nonneg ht₀.le 3)]
  have hbound : t ^ 4 * A ≤ t ^ 3 * B := calc
    t ^ 4 * A = ‖riesz 1 (dilate (t ^ 2) hR f) 0‖ := by
      rw [riesz_dilate, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hR 2), ← pow_mul]
    _ ≤ C * sobolevNorm s (dilate (t ^ 2) hR f) := hC _ 0
    _ ≤ max C 0 * sobolevNorm s (dilate (t ^ 2) hR f) :=
      mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)
    _ ≤ max C 0 * (Real.sqrt ((t ^ 2) ^ 3) * sobolevNorm (max s 0) f) :=
      mul_le_mul_of_nonneg_left (sobolev_dilate_le s f _ hR hR₁) (le_max_right C 0)
    _ = t ^ 3 * B := by rw [hsqrt]; dsimp [B]; ring
  have htA : t * A ≤ B := by
    apply (mul_le_mul_iff_right₀ (pow_pos ht₀ 3)).mp
    calc
      t ^ 3 * (t * A) = t ^ 4 * A := by ring
      _ ≤ t ^ 3 * B := hbound
  have heq : t * A = A + B := by
    dsimp [t]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hA.ne']
  linarith
