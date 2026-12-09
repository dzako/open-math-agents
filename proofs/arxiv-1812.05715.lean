import OMAStatements.S_arxiv_1812_05715
import Mathlib

open OMA.S_arxiv_1812_05715 Filter MeasureTheory Set Real Complex
open scoped Topology

private noncomputable def gammaLoop (t : ℝ) : ℂ :=
  2 * Complex.I + Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

private lemma gammaLoop_eq_circleMap (t : ℝ) :
    gammaLoop t = circleMap (2 * Complex.I) 1 (2 * Real.pi * t) := by
  simp [gammaLoop, circleMap]

private lemma gammaLoop_im (t : ℝ) : (gammaLoop t).im = 2 + Real.sin (2 * Real.pi * t) := by
  unfold gammaLoop
  rw [Complex.add_im, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_im,
    Complex.ofReal_im, Complex.ofReal_re]
  norm_num

private lemma gammaLoop_hasDerivAt (t : ℝ) :
    HasDerivAt gammaLoop
      ((2 * Real.pi : ℂ) * Complex.I * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * s : ℝ)) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun s : ℝ => ((2 * Real.pi * s : ℝ) : ℂ)) (((2 * Real.pi : ℝ) : ℂ)) t :=
    h1.ofReal_comp
  have h3 : HasDerivAt (fun s : ℝ => ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t := h2.mul_const Complex.I
  have h4 : HasDerivAt (fun s : ℝ => Complex.exp (((2 * Real.pi * s : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) t :=
    h3.cexp
  have h5 := h4.const_add (2 * Complex.I)
  have h6 : Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      (2 * Real.pi : ℂ) * Complex.I * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
    push_cast; ring
  rw [← h6]
  exact h5

private lemma gammaLoop_deriv_norm (t : ℝ) : ‖deriv gammaLoop t‖ = 2 * Real.pi := by
  rw [(gammaLoop_hasDerivAt t).deriv]
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_I, mul_one]
  have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hpos]

private lemma gammaLoop_isInteriorCurve : IsInteriorCurve gammaLoop := by
  refine ⟨?_, Or.inr ⟨?_, ?_⟩, ?_, ?_⟩
  · have hdiff : ContDiff ℝ 1 gammaLoop := by
      unfold gammaLoop
      refine contDiff_const.add ?_
      exact Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
    exact hdiff.contDiffOn
  · simp [gammaLoop, Complex.exp_two_pi_mul_I]
  · intro s hs t ht hst
    have hexp : Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
      have := congrArg (fun z => z - 2 * Complex.I) hst
      simpa [gammaLoop] using this
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨n, hn⟩
    have hreal : 2 * Real.pi * s = 2 * Real.pi * t + (n : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hn
      simp [Complex.mul_im] at him
      linarith
    have hdiff : s - t = (n : ℝ) := by
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have : 2 * Real.pi * (s - t) = 2 * Real.pi * (n : ℝ) := by linarith
      exact mul_left_cancel₀ hpi this
    have hn_lt : (n : ℝ) < 1 := by linarith [hs.1, hs.2, ht.1, ht.2]
    have hn_gt : (-1 : ℝ) < (n : ℝ) := by linarith [hs.1, hs.2, ht.1, ht.2]
    have hn0 : n = 0 := by
      have h1 : n < 1 := by exact_mod_cast hn_lt
      have h2 : -1 < n := by exact_mod_cast hn_gt
      omega
    subst hn0
    simp at hdiff
    linarith
  · intro t _
    change 0 < (gammaLoop t).im
    rw [gammaLoop_im]
    linarith [Real.neg_one_le_sin (2 * Real.pi * t)]
  · intro t _ h0
    have hnorm := gammaLoop_deriv_norm t
    rw [h0, norm_zero] at hnorm
    linarith [Real.pi_pos]

private noncomputable def witnessG (w : ℂ) : ℂ := (1 / 2 : ℂ) / (w + Complex.I)

private lemma witnessG_inHardyUnitBall : InHardyUnitBall witnessG := by
  refine ⟨?_, ?_⟩
  · intro w hw
    have hne : w + Complex.I ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
      have hw' : 0 < w.im := hw
      linarith
    exact ((differentiableAt_const _).div
      ((differentiableAt_id (x := w)).add (differentiableAt_const _)) hne).differentiableWithinAt
  · intro y hy
    have hle : ∀ x : ℝ,
        ENNReal.ofReal (‖witnessG ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) * (1 + x ^ 2)⁻¹) := by
      intro x
      apply ENNReal.ofReal_le_ofReal
      have hden : ‖(x : ℂ) + (y : ℂ) * Complex.I + Complex.I‖ ^ 2 = x ^ 2 + (y + 1) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : ((x : ℂ) + (y : ℂ) * Complex.I + Complex.I).re = x := by simp
        have him : ((x : ℂ) + (y : ℂ) * Complex.I + Complex.I).im = y + 1 := by simp
        rw [hre, him]
        ring
      have hnorm : ‖witnessG ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 =
          (1 / 4 : ℝ) / (x ^ 2 + (y + 1) ^ 2) := by
        unfold witnessG
        rw [norm_div, div_pow, hden]
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hhalf]
        ring
      rw [hnorm, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply inv_anti₀ (by positivity)
      nlinarith
    calc
      ∫⁻ x : ℝ, ENNReal.ofReal (‖witnessG ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)
          ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((1 / 4 : ℝ) * (1 + x ^ 2)⁻¹) :=
            lintegral_mono hle
      _ = ENNReal.ofReal (∫ x : ℝ, (1 / 4 : ℝ) * (1 + x ^ 2)⁻¹) := by
            rw [ofReal_integral_eq_lintegral_ofReal]
            · exact integrable_inv_one_add_sq.const_mul (1 / 4 : ℝ)
            · exact Filter.Eventually.of_forall (fun x => by positivity)
      _ = ENNReal.ofReal ((1 / 4 : ℝ) * Real.pi) := by
            rw [integral_const_mul, integral_univ_inv_one_add_sq]
      _ ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            apply ENNReal.ofReal_le_ofReal
            linarith [Real.pi_lt_four]

private lemma witnessG_curveNormSq_le_one : curveNormSq gammaLoop witnessG ≤ 1 := by
  unfold curveNormSq
  have hle : ∀ t : ℝ,
      ENNReal.ofReal (‖witnessG (gammaLoop t)‖ ^ 2 * ‖deriv gammaLoop t‖) ≤
      ENNReal.ofReal 1 := by
    intro t
    apply ENNReal.ofReal_le_ofReal
    rw [gammaLoop_deriv_norm t]
    have him : (gammaLoop t + Complex.I).im = 3 + Real.sin (2 * Real.pi * t) := by
      rw [Complex.add_im, gammaLoop_im, Complex.I_im]
      ring
    have hge2 : (2 : ℝ) ≤ ‖gammaLoop t + Complex.I‖ := by
      have h1 : (2 : ℝ) ≤ (gammaLoop t + Complex.I).im := by
        rw [him]; linarith [Real.neg_one_le_sin (2 * Real.pi * t)]
      exact h1.trans (by
        have := Complex.abs_im_le_norm (gammaLoop t + Complex.I)
        linarith [le_abs_self (gammaLoop t + Complex.I).im])
    have hgn : ‖witnessG (gammaLoop t)‖ ≤ 1 / 4 := by
      unfold witnessG
      rw [norm_div]
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf]
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hgn2 : ‖witnessG (gammaLoop t)‖ ^ 2 ≤ 1 / 16 := by
      nlinarith [norm_nonneg (witnessG (gammaLoop t))]
    nlinarith [Real.pi_lt_four]
  calc
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (‖witnessG (gammaLoop t)‖ ^ 2 * ‖deriv gammaLoop t‖)
        ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal 1 :=
          lintegral_mono hle
    _ = ENNReal.ofReal 1 * volume (Icc (0 : ℝ) 1) := by
          rw [setLIntegral_const]
    _ = 1 := by
          simp [Real.volume_Icc]

private lemma norm_eval_le {f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hfH : InHardyUnitBall f) (hfC : curveNormSq gammaLoop f ≤ ENNReal.ofReal (ε ^ 2)) :
    ‖f (2 * Complex.I)‖ ≤ ε := by
  have hdiffCl : DiffContOnCl ℂ f (Metric.ball (2 * Complex.I) |(1 : ℝ)|) := by
    have hsub : Metric.closedBall (2 * Complex.I) |(1 : ℝ)| ⊆ upperHalfPlane := by
      intro w hw
      rw [abs_one, Metric.mem_closedBall, dist_eq_norm] at hw
      change 0 < w.im
      have him : |(w - 2 * Complex.I).im| ≤ ‖w - 2 * Complex.I‖ := Complex.abs_im_le_norm _
      have him' : (w - 2 * Complex.I).im = w.im - 2 := by simp
      rw [him'] at him
      linarith [(abs_le.mp (him.trans hw)).1]
    have hdiffOn : DifferentiableOn ℂ f (Metric.closedBall (2 * Complex.I) |(1 : ℝ)|) :=
      hfH.1.mono hsub
    exact ⟨hdiffOn.mono Metric.ball_subset_closedBall,
      hdiffOn.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have havg : circleAverage f (2 * Complex.I) 1 = f (2 * Complex.I) := hdiffCl.circleAverage
  have hf_eq : f (2 * Complex.I) = ∫ t in (0 : ℝ)..1, f (gammaLoop t) := by
    rw [← havg, circleAverage_def]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun θ => f (circleMap (2 * Complex.I) 1 θ)) (a := (0 : ℝ)) (b := 1)
      (c := 2 * Real.pi)
    simp only [mul_zero, mul_one] at hcomp
    have hfun : (fun t : ℝ => f (gammaLoop t)) =
        fun t => f (circleMap (2 * Complex.I) 1 (2 * Real.pi * t)) := by
      ext t; rw [gammaLoop_eq_circleMap]
    rw [hfun, ← hcomp]
    simp
  have hcont : ContinuousOn (fun t : ℝ => f (gammaLoop t)) (Icc 0 1) := by
    have hsub : MapsTo gammaLoop (Icc 0 1) upperHalfPlane := gammaLoop_isInteriorCurve.2.2.1
    exact hfH.1.continuousOn.comp gammaLoop_isInteriorCurve.1.continuousOn hsub
  have hnorm_le : ‖f (2 * Complex.I)‖ ≤ ∫ t in (0 : ℝ)..1, ‖f (gammaLoop t)‖ := by
    rw [hf_eq]
    exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  have hcs : (∫ t in (0 : ℝ)..1, ‖f (gammaLoop t)‖) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖f (gammaLoop t)‖ ^ 2 := by
    set a := ∫ t in (0 : ℝ)..1, ‖f (gammaLoop t)‖
    have hint1 : IntervalIntegrable (fun t : ℝ => ‖f (gammaLoop t)‖) volume 0 1 :=
      (hcont.norm).intervalIntegrable_of_Icc (by norm_num)
    have hint2 : IntervalIntegrable (fun t : ℝ => ‖f (gammaLoop t)‖ ^ 2) volume 0 1 :=
      ((hcont.norm).pow 2).intervalIntegrable_of_Icc (by norm_num)
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (‖f (gammaLoop t)‖ - a) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun t _ => sq_nonneg _)
    have hexpand : (fun t : ℝ => (‖f (gammaLoop t)‖ - a) ^ 2) =
        fun t => ‖f (gammaLoop t)‖ ^ 2 - (2 * a) * ‖f (gammaLoop t)‖ + a ^ 2 := by
      ext t; ring
    rw [hexpand, intervalIntegral.integral_add (hint2.sub (hint1.const_mul (2 * a)))
          intervalIntegrable_const,
        intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * a)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnonneg
    simp only [sub_zero, one_smul] at hnonneg
    change 0 ≤ (∫ t in (0 : ℝ)..1, ‖f (gammaLoop t)‖ ^ 2) - 2 * a * a + a ^ 2 at hnonneg
    linarith
  have hf_sq_le : ‖f (2 * Complex.I)‖ ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, ‖f (gammaLoop t)‖ ^ 2 := by
    have h1 : ‖f (2 * Complex.I)‖ ^ 2 ≤ (∫ t in (0 : ℝ)..1, ‖f (gammaLoop t)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have h2 : ∫ t in (0 : ℝ)..1, ‖f (gammaLoop t)‖ ^ 2 =
        ∫ t in Icc (0 : ℝ) 1, ‖f (gammaLoop t)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
          ← integral_Icc_eq_integral_Ioo]
    linarith
  have hcurve_eq : curveNormSq gammaLoop f =
      ENNReal.ofReal (2 * Real.pi * ∫ t in Icc (0 : ℝ) 1, ‖f (gammaLoop t)‖ ^ 2) := by
    unfold curveNormSq
    have hfun : (fun t : ℝ => ENNReal.ofReal (‖f (gammaLoop t)‖ ^ 2 * ‖deriv gammaLoop t‖)) =
        fun t => ENNReal.ofReal ((2 * Real.pi) * ‖f (gammaLoop t)‖ ^ 2) := by
      ext t; rw [gammaLoop_deriv_norm t, mul_comm]
    rw [hfun, ← integral_const_mul]
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact (((hcont.norm).pow 2).integrableOn_Icc).const_mul (2 * Real.pi)
    · exact Filter.Eventually.of_forall (fun t => by positivity)
  rw [hcurve_eq] at hfC
  have hreal_le : 2 * Real.pi * ∫ t in Icc (0 : ℝ) 1, ‖f (gammaLoop t)‖ ^ 2 ≤ ε ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)).mp hfC
  have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hint_nonneg : 0 ≤ ∫ t in Icc (0 : ℝ) 1, ‖f (gammaLoop t)‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc (fun t _ => sq_nonneg _)
  have hsq : ‖f (2 * Complex.I)‖ ^ 2 ≤ ε ^ 2 := by nlinarith
  nlinarith [norm_nonneg (f (2 * Complex.I))]

private lemma optimalValue_le_self {ε : ℝ} (hε : 0 < ε) :
    optimalValue gammaLoop (2 * Complex.I) ε ≤ ε := by
  unfold optimalValue
  apply Real.sSup_le _ hε.le
  rintro r ⟨f, hfH, hfC, rfl⟩
  exact norm_eval_le hε hfH hfC

private lemma optimalValue_ge_sixth {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (1 / 6 : ℝ) * ε ≤ optimalValue gammaLoop (2 * Complex.I) ε := by
  let f : ℂ → ℂ := fun w => (ε : ℂ) * witnessG w
  have hfH : InHardyUnitBall f := by
    refine ⟨(differentiableOn_const _).mul witnessG_inHardyUnitBall.1, fun y hy => ?_⟩
    have hfun : (fun x : ℝ => ENNReal.ofReal (‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)) =
        fun x : ℝ => ENNReal.ofReal (ε ^ 2) *
          ENNReal.ofReal (‖witnessG ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) := by
      ext x
      dsimp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le, mul_pow,
          ENNReal.ofReal_mul (sq_nonneg ε)]
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      ENNReal.ofReal (ε ^ 2) *
          ∫⁻ x : ℝ, ENNReal.ofReal (‖witnessG ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)
          ≤ ENNReal.ofReal (ε ^ 2) * 1 := by
            gcongr
            exact witnessG_inHardyUnitBall.2 y hy
      _ = ENNReal.ofReal (ε ^ 2) := mul_one _
      _ ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hfC : curveNormSq gammaLoop f ≤ ENNReal.ofReal (ε ^ 2) := by
    unfold curveNormSq
    have hfun : (fun t : ℝ => ENNReal.ofReal (‖f (gammaLoop t)‖ ^ 2 * ‖deriv gammaLoop t‖)) =
        fun t : ℝ => ENNReal.ofReal (ε ^ 2) *
          ENNReal.ofReal (‖witnessG (gammaLoop t)‖ ^ 2 * ‖deriv gammaLoop t‖) := by
      ext t
      dsimp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le, mul_pow, mul_assoc,
          ENNReal.ofReal_mul (sq_nonneg ε)]
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      ENNReal.ofReal (ε ^ 2) * curveNormSq gammaLoop witnessG
          ≤ ENNReal.ofReal (ε ^ 2) * 1 := by
            gcongr
            exact witnessG_curveNormSq_le_one
      _ = ENNReal.ofReal (ε ^ 2) := mul_one _
  have hval : ‖f (2 * Complex.I)‖ = (1 / 6 : ℝ) * ε := by
    dsimp only [f, witnessG]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le, norm_div]
    have h3 : 2 * Complex.I + Complex.I = (3 : ℂ) * Complex.I := by ring
    rw [h3, norm_mul, Complex.norm_I, mul_one]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h3n : ‖(3 : ℂ)‖ = 3 := by norm_num
    rw [h12, h3n]
    ring
  have hbdd : BddAbove {r | ∃ f : ℂ → ℂ,
      InHardyUnitBall f ∧ curveNormSq gammaLoop f ≤ ENNReal.ofReal (ε ^ 2) ∧
        r = ‖f (2 * Complex.I)‖} := by
    refine ⟨ε, ?_⟩
    rintro r ⟨g, hgH, hgC, rfl⟩
    exact norm_eval_le hε0 hgH hgC
  rw [← hval]
  exact le_csSup hbdd ⟨f, hfH, hfC, rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_05715.main) := by
  intro hmain
  have hz_mem : (2 * Complex.I) ∈ upperHalfPlane := by
    change 0 < (2 * Complex.I).im
    simp
  have hz_not : (2 * Complex.I) ∉ gammaLoop '' Icc 0 1 := by
    rintro ⟨t, _, ht⟩
    have := congrArg (fun z => z - 2 * Complex.I) ht
    simp [gammaLoop] at this
  rcases hmain gammaLoop gammaLoop_isInteriorCurve (2 * Complex.I) hz_mem hz_not with ⟨a, ha, htend⟩
  have htend1 : Tendsto (fun ε : ℝ => Real.log (optimalValue gammaLoop (2 * Complex.I) ε) / Real.log ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hupper : Tendsto (fun ε : ℝ => 1 + Real.log (1 / 6 : ℝ) / Real.log ε)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hlog : Tendsto Real.log (𝓝[>] (0 : ℝ)) atBot := Real.tendsto_log_nhdsGT_zero
      have hdiv : Tendsto (fun ε : ℝ => Real.log (1 / 6 : ℝ) / Real.log ε)
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_const_nhds.div_atBot hlog
      simpa using tendsto_const_nhds.add hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      have hlog_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
      have hopt_pos : 0 < optimalValue gammaLoop (2 * Complex.I) ε :=
        lt_of_lt_of_le (by positivity) (optimalValue_ge_sixth hε0 hε1.le)
      have hlog_le : Real.log (optimalValue gammaLoop (2 * Complex.I) ε) ≤ Real.log ε :=
        Real.log_le_log hopt_pos (optimalValue_le_self hε0)
      rw [le_div_iff_of_neg hlog_neg]
      linarith
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      have hlog_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
      have hopt_ge : (1 / 6 : ℝ) * ε ≤ optimalValue gammaLoop (2 * Complex.I) ε :=
        optimalValue_ge_sixth hε0 hε1.le
      have hlog_ge : Real.log ((1 / 6 : ℝ) * ε) ≤ Real.log (optimalValue gammaLoop (2 * Complex.I) ε) :=
        Real.log_le_log (by positivity) hopt_ge
      rw [Real.log_mul (by norm_num) hε0.ne'] at hlog_ge
      rw [div_le_iff_of_neg hlog_neg]
      have hmul : (1 + Real.log (1 / 6 : ℝ) / Real.log ε) * Real.log ε =
          Real.log ε + Real.log (1 / 6 : ℝ) := by
        field_simp [hlog_neg.ne]
      linarith
  have ha1 : a = 1 := tendsto_nhds_unique htend htend1
  linarith [ha.2]
