import OMAStatements.S_mo_363511
import Mathlib

open Filter MeasureTheory Set OMA.S_mo_363511
open scoped Topology NNReal

lemma dk_nonneg {t : ℝ} (ht : 0 < t) (s : ℝ≥0) : 0 ≤ differenceKernel t s := by
  unfold differenceKernel
  apply div_nonneg _ ht.le
  have : Real.exp (-t * (s : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := s.2; nlinarith)
  linarith

lemma dk_le {t : ℝ} (ht : 0 < t) (s : ℝ≥0) : differenceKernel t s ≤ s := by
  unfold differenceKernel
  rw [div_le_iff₀ ht]
  have := Real.add_one_le_exp (-t * (s : ℝ))
  nlinarith

lemma dk_le' {t : ℝ} (ht : 0 < t) (s : ℝ≥0) : differenceKernel t s ≤ 1 / t := by
  unfold differenceKernel
  apply div_le_div_of_nonneg_right _ ht.le
  have := Real.exp_pos (-t * (s : ℝ))
  linarith

lemma dk_cont (t : ℝ) : Continuous fun s : ℝ≥0 => differenceKernel t s := by
  unfold differenceKernel
  fun_prop

lemma dk_tend (s : ℝ≥0) :
    Tendsto (fun t => differenceKernel t s) (𝓝[>] 0) (𝓝 (s : ℝ)) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t * (s : ℝ))) (-(s : ℝ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -t * (s : ℝ)) (-(s : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const (s : ℝ)
    have := h1.exp
    simpa using this
  have := (hasDerivAt_iff_tendsto_slope_zero.mp hd).neg
  have := this.mono_left (nhdsWithin_mono _ (fun x (hx : 0 < x) => ne_of_gt hx))
  simp only [neg_neg] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold differenceKernel
  simp only [zero_add, neg_zero, zero_mul, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

lemma dk_int (μ : Measure ℝ≥0) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 < t) :
    Integrable (fun s => differenceKernel t s) μ := by
  refine Integrable.of_bound (dk_cont t).aestronglyMeasurable (1 / t) ?_
  apply Eventually.of_forall
  intro s
  rw [Real.norm_eq_abs, abs_of_nonneg (dk_nonneg ht s)]
  exact dk_le' ht s

lemma dk_lim (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hs : Integrable (fun s : ℝ≥0 => (s : ℝ)) μ) :
    Tendsto (fun t => ∫ s, differenceKernel t s ∂μ) (𝓝[>] 0) (𝓝 (∫ s, (s : ℝ) ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun s : ℝ≥0 => (s : ℝ))
  · exact Eventually.of_forall fun t => (dk_cont t).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    apply Eventually.of_forall
    intro s
    rw [Real.norm_eq_abs, abs_of_nonneg (dk_nonneg ht s)]
    exact dk_le ht s
  · exact hs
  · exact Eventually.of_forall dk_tend

theorem OMA.solution : type_of% @OMA.S_mo_363511.main := by
  intro μA μB _ _ hB2 hcmp
  have hBs : Integrable (fun s : ℝ≥0 => (s : ℝ)) μB := by
    refine (hB2.add (integrable_const (1 : ℝ))).mono' (by fun_prop) ?_
    apply Eventually.of_forall
    intro s
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg ((s : ℝ) - 1)]
  have hAs : Integrable (fun s : ℝ≥0 => (s : ℝ)) μA := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun s => s.2)]
    have hF := lintegral_liminf_le' (μ := μA) (u := 𝓝[>] (0 : ℝ))
      (f := fun t s => ENNReal.ofReal (differenceKernel t s))
      (fun t => (ENNReal.measurable_ofReal.comp (dk_cont t).measurable).aemeasurable)
    have hlim : ∀ s : ℝ≥0, liminf (fun t => ENNReal.ofReal (differenceKernel t s)) (𝓝[>] 0) =
        ENNReal.ofReal (s : ℝ) := fun s =>
      ((ENNReal.continuous_ofReal.tendsto _).comp (dk_tend s)).liminf_eq
    simp only [hlim] at hF
    refine lt_of_le_of_lt hF (lt_of_le_of_lt ?_
      (ENNReal.ofReal_lt_top (r := ∫ s, (s : ℝ) ∂μB)))
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← ofReal_integral_eq_lintegral_ofReal (dk_int μA ht)
      (Eventually.of_forall fun s => dk_nonneg ht s)]
    apply ENNReal.ofReal_le_ofReal
    exact (hcmp t ht).trans (integral_mono (dk_int μB ht) hBs (fun s => dk_le ht s))
  refine ⟨hAs, dk_lim μA hAs, ?_⟩
  exact le_of_tendsto_of_tendsto (dk_lim μA hAs) (dk_lim μB hBs)
    (eventually_nhdsWithin_of_forall fun t ht => hcmp t ht)
