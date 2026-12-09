import OMAStatements.S_mo_417348

open MeasureTheory
open OMA.S_mo_417348

noncomputable section

namespace OMA.P_mo_417348

private def weight (x : Space) : ℝ := ∏ i, Real.exp (-(x i)^2)

private theorem weight_pos (x : Space) : 0 < weight x :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

private theorem weight_continuous : Continuous weight := by
  unfold weight
  fun_prop

private theorem weight_neg (x : Space) : weight (-x) = weight x := by
  simp [weight, Pi.neg_apply]

private theorem weight_integrable : Integrable weight := by
  rw [MeasureTheory.volume_pi]
  unfold weight
  exact Integrable.fintype_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
    (f := fun _ r => Real.exp (-(r ^ 2)))
    (fun _ => by simpa using (integrable_exp_neg_mul_sq (b := 1) zero_lt_one))

private theorem weighted_integrable (g : Space → ℝ) (B : ℝ)
    (hg : Continuous g) (hB : ∀ x, |g x| ≤ B) :
    Integrable (fun x => weight x * g x) := by
  apply (weight_integrable.const_mul B).mono' (weight_continuous.mul hg).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => calc
    ‖weight x * g x‖ = weight x * |g x| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos x)]
    _ ≤ weight x * B := mul_le_mul_of_nonneg_left (hB x) (weight_pos x).le
    _ = B * weight x := mul_comm _ _

private def shape (x : Space) : ℝ := Real.arctan (x 0)

private theorem shape_bound (x : Space) : |shape x| ≤ 2 := by
  unfold shape
  exact abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan (x 0), Real.pi_lt_four],
    by linarith [Real.arctan_lt_pi_div_two (x 0), Real.pi_lt_four]⟩

private def signal (x : Space) : ℝ := 2 + shape x

private theorem signal_pos (x : Space) : 0 < signal x := by
  unfold signal shape
  linarith [Real.neg_pi_div_two_lt_arctan (x 0), Real.pi_lt_four]

private theorem shape_continuous : Continuous shape := Real.continuous_arctan.comp (continuous_apply 0)

private theorem shape_integral_zero : (∫ x : Space, weight x * shape x) = 0 := by
  have h : (∫ x : Space, weight x * shape x) = -(∫ x : Space, weight x * shape x) := calc
    _ = ∫ x : Space, weight (-x) * shape (-x) :=
      (integral_neg_eq_self (fun x : Space => weight x * shape x) volume).symm
    _ = _ := by simp_rw [weight_neg, shape, Pi.neg_apply, Real.arctan_neg, mul_neg, integral_neg]
  linarith

private def kernel (x t : Space) : ℝ := weight (x - t)

private def field (_ : Space) : Space := fun _ => 1

private def slope (x : Space) : ℝ := 1 / (1 + (x 0)^2)

private theorem slope_pos (x : Space) : 0 < slope x := by unfold slope; positivity

private theorem slope_le_one (x : Space) : |slope x| ≤ 1 := by
  rw [abs_of_pos (slope_pos x)]
  exact (div_le_one (by positivity : 0 < 1 + (x 0)^2)).mpr (by nlinarith [sq_nonneg (x 0)])

private theorem slope_continuous : Continuous slope := by
  unfold slope
  apply continuous_const.div (by fun_prop)
  intro x
  positivity

private theorem direction_signal : direction field signal = slope := by
  funext x
  have hinner : HasDerivAt (fun s : ℝ => x 0 + s) 1 0 := (hasDerivAt_id 0).const_add (x 0)
  have h := (Real.hasDerivAt_arctan (x 0 + 0)).comp 0 hinner
  simpa [direction, field, signal, shape, slope, Function.comp_def] using (h.const_add 2).deriv

private theorem compacted_transform (g : Space → ℝ) (x : Space) :
    transform kernel g x = ∫ y : Space, weight y * g y :=
  integral_sub_left_eq_self (fun y : Space => weight y * g y) volume x

private theorem signal_transform_eq : transform kernel signal = transform kernel (fun _ => 2) := by
  funext x
  rw [compacted_transform, compacted_transform]
  simp_rw [signal, mul_add]
  rw [integral_add (weight_integrable.mul_const 2)
    (weighted_integrable shape 2 shape_continuous shape_bound), shape_integral_zero, add_zero]

end OMA.P_mo_417348

open OMA.P_mo_417348 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) := by
  intro h
  obtain ⟨op, hop⟩ := h kernel field (fun x t => weight_pos (x - t))
  have hic := weight_integrable.mul_const 2
  have his := weighted_integrable slope 1 slope_continuous slope_le_one
  have hz : direction field (fun _ => 2) = fun _ => 0 := by ext x; simp [direction]
  have hd : ContDiff ℝ ⊤ signal :=
    contDiff_const.add (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ 0))
  have hop₁ := hop signal hd signal_pos
    (fun x => (weighted_integrable signal 4 (continuous_const.add shape_continuous)
      (fun y => (abs_add_le 2 (shape y)).trans (by
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [shape_bound y]))).comp_sub_left x)
    (by rw [direction_signal]; exact fun x => his.comp_sub_left x)
  have hop₂ := hop (fun _ => 2) contDiff_const (fun _ => by norm_num)
    (fun x => hic.comp_sub_left x) (by rw [hz]; simp [kernel])
  rw [signal_transform_eq, hop₂, hz, direction_signal] at hop₁
  have hzero : (∫ x : Space, weight x * slope x) = 0 := by
    have hx := congrFun hop₁ (0 : Space)
    rw [compacted_transform, compacted_transform] at hx
    simpa using hx.symm
  have hs : Function.support (fun x : Space => weight x * slope x) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (mul_pos (weight_pos x) (slope_pos x)).ne'
  have hpos := (integral_pos_iff_support_of_nonneg
    (fun x => (mul_pos (weight_pos x) (slope_pos x)).le) his).mpr (by
      rw [hs]
      exact Measure.measure_univ_pos.mpr (NeZero.ne _))
  linarith
