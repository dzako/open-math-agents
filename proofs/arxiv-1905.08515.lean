import OMAStatements.S_arxiv_1905_08515
import Mathlib

namespace P14arxiv190508515
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

theorem pdf_le (r x : ℝ) (hr : 0 ≤ r) (hx : r ≤ x) :
    gaussianPDF 0 1 x ≤ ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) * gaussianPDF r 1 x := by
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hc : 0 ≤ (√(2 * Real.pi))⁻¹ := by positivity
  rw [show Real.exp (-r ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x - r) ^ 2 / 2)) =
      (√(2 * Real.pi))⁻¹ * (Real.exp (-r ^ 2 / 2) * Real.exp (-(x - r) ^ 2 / 2)) by ring,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.exp_le_exp.mpr
  nlinarith

theorem shift : gaussianReal r 1 (Ici r) = gaussianReal 0 1 (Ici 0) := by
  have h := gaussianReal_map_add_const (μ := 0) (v := 1) r
  rw [zero_add] at h
  rw [← h, Measure.map_apply (measurable_add_const r) measurableSet_Ici]
  congr 1
  ext x
  simp

theorem right_tail (r : ℝ) (hr : 0 ≤ r) :
    gaussianReal 0 1 (Ici r) ≤ ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) * gaussianReal 0 1 (Ici 0) := by
  rw [← shift, gaussianReal_apply 0 one_ne_zero, gaussianReal_apply r one_ne_zero,
    ← lintegral_const_mul _ (measurable_gaussianPDF r 1)]
  apply setLIntegral_mono' measurableSet_Ici
  intro x hx
  exact pdf_le r x hr hx

theorem neg_map : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
  rw [gaussianReal_map_neg, neg_zero]

theorem neg_eq (s : Set ℝ) (hs : MeasurableSet s) :
    gaussianReal 0 1 s = gaussianReal 0 1 ((fun x => -x) ⁻¹' s) := by
  conv_lhs => rw [← neg_map]
  rw [Measure.map_apply measurable_neg hs]

theorem half : gaussianReal 0 1 (Iic 0) + gaussianReal 0 1 (Ici 0) = 1 := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [← measure_union_add_inter _ measurableSet_Ici, Iic_union_Ici, Iic_inter_Ici]
  simp

theorem tail_std (r : ℝ) (hr : 0 ≤ r) :
    gaussianReal 0 1 {x | r ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) := by
  have hset : {x : ℝ | r ≤ |x|} = Iic (-r) ∪ Ici r := by
    ext x
    simp only [mem_setOf_eq, mem_union, mem_Iic, mem_Ici, le_abs']
  have hl : gaussianReal 0 1 (Iic (-r)) = gaussianReal 0 1 (Ici r) := by
    rw [neg_eq _ measurableSet_Iic]
    congr 1
    ext x
    simp [neg_le]
  have h0 : gaussianReal 0 1 (Iic 0) = gaussianReal 0 1 (Ici 0) := by
    rw [neg_eq _ measurableSet_Iic]
    congr 1
    ext x
    simp
  rw [hset]
  calc gaussianReal 0 1 (Iic (-r) ∪ Ici r)
      ≤ gaussianReal 0 1 (Iic (-r)) + gaussianReal 0 1 (Ici r) := measure_union_le _ _
    _ = gaussianReal 0 1 (Ici r) + gaussianReal 0 1 (Ici r) := by rw [hl]
    _ ≤ ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) * gaussianReal 0 1 (Iic 0) +
        ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) * gaussianReal 0 1 (Ici 0) := by
          rw [h0]
          exact add_le_add (right_tail r hr) (right_tail r hr)
    _ = ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) := by rw [← mul_add, half, mul_one]

theorem mset (s : ℝ) : MeasurableSet {x : ℝ | s ≤ |x|} :=
  measurableSet_le measurable_const continuous_abs.measurable

theorem tail_var (v : ℝ≥0) (hv : v ≠ 0) (s : ℝ) (hs : 0 ≤ s) :
    gaussianReal 0 v {x | s ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-s ^ 2 / (2 * v))) := by
  have hvpos : (0 : ℝ) < v := by positivity
  have hsq : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hvpos
  have hmap : (gaussianReal 0 1).map (fun x => √(v : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt hvpos.le]
  rw [← hmap, Measure.map_apply (measurable_const_mul _) (mset s)]
  have hpre : (fun x => √(v : ℝ) * x) ⁻¹' {x | s ≤ |x|} = {x | s / √(v : ℝ) ≤ |x|} := by
    ext x
    simp only [mem_preimage, mem_setOf_eq, abs_mul, abs_of_pos hsq]
    rw [div_le_iff₀ hsq, mul_comm]
  rw [hpre]
  have := tail_std (s / √(v : ℝ)) (div_nonneg hs hsq.le)
  convert this using 3
  rw [div_pow, Real.sq_sqrt hvpos.le]
  field_simp

end P14arxiv190508515

open scoped ENNReal NNReal in
open P14arxiv190508515 MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_08515.main := by
  intro Ω X ι _ _ _ P _ ν u Z c t hc ht hu hZ hlaw
  have hS := mset (c * t)
  have hi : ∀ i, P {ω | c * t ≤ |Z i ω|} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
    intro i
    have : P {ω | c * t ≤ |Z i ω|} = (P.map (Z i)) {x | c * t ≤ |x|} := by
      rw [Measure.map_apply (hZ i) hS]
      rfl
    rw [this, hlaw i]
    by_cases hv : ‖u i‖₊ ^ 2 = 0
    · rw [hv, gaussianReal_zero_var, Measure.dirac_apply' _ hS]
      by_cases h0 : (0 : ℝ) ∈ {x : ℝ | c * t ≤ |x|}
      · rw [indicator_of_mem h0]
        have : c * t ≤ 0 := by simpa using h0
        have ht0 : t = 0 := by nlinarith
        simp [ht0]
      · rw [indicator_of_notMem h0]
        exact bot_le
    · refine (tail_var _ hv (c * t) (by positivity)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hvr : ((‖u i‖₊ ^ 2 : ℝ≥0) : ℝ) = ‖u i‖ ^ 2 := by push_cast; simp
      rw [hvr]
      have hvpos : 0 < ‖u i‖ ^ 2 := by
        have : ((‖u i‖₊ ^ 2 : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast hv
        rw [hvr] at this
        positivity
      have hle : ‖u i‖ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [sq_nonneg t]
  have hU : {ω | ∃ i, c * t ≤ |Z i ω|} = ⋃ i, {ω | c * t ≤ |Z i ω|} := by
    ext ω
    simp
  rw [hU]
  calc P (⋃ i, {ω | c * t ≤ |Z i ω|}) ≤ ∑ i, P {ω | c * t ≤ |Z i ω|} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := Finset.sum_le_sum (fun i _ => hi i)
    _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
