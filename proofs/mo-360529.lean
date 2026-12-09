import OMAStatements.S_mo_360529
import Mathlib

open MeasureTheory Set
open scoped FourierTransform

namespace OMA.S_mo_360529

noncomputable def E (w v : ℝ) : ℂ := Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I)

theorem norm_E (w v : ℝ) : ‖E w v‖ = 1 := by
  unfold E; exact Complex.norm_exp_ofReal_mul_I _

theorem ind_bound (a b w : ℝ) :
    ‖∫ v in Ioc a b, E w v‖ ≤ 2 * (|b - a| + 1) / (1 + |w|) := by
  have hw : 0 < 1 + |w| := by positivity
  rcases le_or_gt b a with hab | hab
  · rw [Ioc_eq_empty (not_lt.2 hab)]
    simp only [Measure.restrict_empty, integral_zero_measure, norm_zero]
    positivity
  rcases le_or_gt |w| 1 with hw1 | hw1
  · have h1 : ‖∫ v in Ioc a b, E w v‖ ≤ 1 * (volume (Ioc a b)).toReal :=
      norm_setIntegral_le_of_norm_le_const (by simp) (fun v _ => (norm_E w v).le)
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), one_mul] at h1
    rw [abs_of_pos (by linarith : (0:ℝ) < b - a)]
    rw [le_div_iff₀ hw]
    nlinarith
  · have hw0 : w ≠ 0 := by intro h; rw [h] at hw1; simp at hw1; linarith
    have hc : ((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I ≠ 0 := by
      apply mul_ne_zero _ Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hw0)
    have heq : ∀ v : ℝ, E w v = Complex.exp ((((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * v) := by
      intro v; unfold E; congr 1; push_cast; ring
    rw [← intervalIntegral.integral_of_le hab.le]
    simp_rw [heq]
    rw [integral_exp_mul_complex hc]
    have hn : ∀ x : ℝ, ‖Complex.exp ((((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * x)‖ = 1 := by
      intro x
      rw [show (((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * x = ((-2 * Real.pi * w * x : ℝ) : ℂ) *
        Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_div]
    have hden : ‖((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I‖ = 2 * Real.pi * |w| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_mul, abs_mul]; simp [abs_of_pos Real.pi_pos]
    rw [hden]
    have hnum : ‖Complex.exp ((((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * b) -
        Complex.exp ((((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * a)‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp ((((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * b)‖ +
            ‖Complex.exp ((((-2 * Real.pi * w : ℝ) : ℂ) * Complex.I) * a)‖ := norm_sub_le _ _
        _ = 2 := by rw [hn, hn]; norm_num
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hpos : 0 < 2 * Real.pi * |w| := by positivity
    rw [div_le_div_iff₀ hpos hw]
    have : 0 ≤ |b - a| := abs_nonneg _
    nlinarith

theorem fourier_bound {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (c : ι → ℂ) (f : ℝ → ℂ)
    (hf : ∀ x, f x = ∑ i ∈ s, (Ioc (a i) (b i)).indicator (fun _ => c i) x) (w : ℝ) :
    ‖𝓕 f w‖ ≤ (∑ i ∈ s, ‖c i‖ * (2 * (|b i - a i| + 1))) / (1 + |w|) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * w) * Complex.I) • f v) =
      fun v => ∑ i ∈ s, (Ioc (a i) (b i)).indicator (fun v => c i * E w v) v := by
    funext v
    rw [hf v, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hv : v ∈ Ioc (a i) (b i)
    · simp [indicator_of_mem hv, E, mul_comm]
    · simp [indicator_of_notMem hv]
  rw [h1, integral_finsetSum]
  · rw [Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [integral_indicator measurableSet_Ioc, integral_const_mul, norm_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (ind_bound _ _ _) (norm_nonneg _)
  · intro i _
    refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
    refine Integrable.const_mul ?_ _
    refine Measure.integrableOn_of_bounded (M := 1) (by simp [Real.volume_Ioc]) ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by unfold E; fun_prop))
    · exact Filter.Eventually.of_forall fun v => (norm_E w v).le


end OMA.S_mo_360529

open OMA.S_mo_360529

theorem OMA.solution : type_of% @OMA.S_mo_360529.main := by
  intro ι s a b c f hf p hp
  set K := ∑ i ∈ s, ‖c i‖ * (2 * (|b i - a i| + 1)) with hK
  have hint : Integrable f := by
    have : f = fun x => ∑ i ∈ s, (Ioc (a i) (b i)).indicator (fun _ => c i) x := funext hf
    rw [this]
    refine integrable_finsetSum _ fun i _ => ?_
    exact (integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const (by simp [Real.volume_Ioc]))
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) hint
  let g : ℝ → ℝ := fun w => K * (1 + ‖w‖) ^ (-(1 : ℝ))
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hg : MemLp g (ENNReal.ofReal p) := by
    have hgm : AEStronglyMeasurable g := (Continuous.aestronglyMeasurable (by
      refine continuous_const.mul ?_
      exact Continuous.rpow_const (by fun_prop) fun x => Or.inl (by positivity)))
    refine (integrable_norm_rpow_iff hgm hp0 hpt).1 ?_
    rw [ENNReal.toReal_ofReal (by linarith)]
    have hi : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-p)) :=
      integrable_one_add_norm (by simp; linarith)
    refine (hi.const_mul (|K| ^ p)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [g, Real.norm_eq_abs]
    have h1 : (0 : ℝ) < 1 + |x| := by positivity
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1 _), Real.mul_rpow (abs_nonneg _)
      (Real.rpow_pos_of_pos h1 _).le, ← Real.rpow_mul h1.le]
    simp
  refine hg.of_le hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  refine (fourier_bound s a b c f hf w).trans (le_of_eq ?_)
  simp only [g, Real.norm_eq_abs]
  have h1 : (0 : ℝ) < 1 + |w| := by positivity
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ => by positivity
  rw [Real.rpow_neg_one, abs_mul, abs_of_nonneg hK0, abs_of_pos (inv_pos.2 h1), div_eq_mul_inv]
