import OMAStatements.S_mo_146710
import Mathlib

/-!
Counterexample: A = -1 (average -1) and B = 2 sin (average 0), so 2 a + b^2 = -2 < 0.
But 2 A (s/e) + B (s/e)^2 = -2 + 4 sin^2 (s/e) = -2 cos (2 s / e), whose integral over [0, t]
is -e sin (2 t / e) ≥ -e, so it never tends to minus infinity, whatever e > 0.
-/

open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146710.main) := by
  intro H
  have hA : OMA.S_mo_146710.Average (fun _ => -1) (-1) := by
    show Tendsto (fun t : ℝ => (∫ s in (0:ℝ)..t, (-1:ℝ)) / t) atTop (𝓝 (-1))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [intervalIntegral.integral_const, smul_eq_mul, eq_div_iff ht.ne']
    ring
  have hB : OMA.S_mo_146710.Average (fun s => 2 * Real.sin s) 0 := by
    show Tendsto (fun t : ℝ => (∫ s in (0:ℝ)..t, 2 * Real.sin s) / t) atTop (𝓝 0)
    apply squeeze_zero_norm' (a := fun t => 4 / t)
    · filter_upwards [eventually_gt_atTop 0] with t ht
      rw [intervalIntegral.integral_const_mul, integral_sin, Real.norm_eq_abs, abs_div,
        abs_of_pos ht, div_le_div_iff_of_pos_right ht, Real.cos_zero, abs_le]
      constructor <;> linarith [Real.cos_le_one t, Real.neg_one_le_cos t]
    · exact tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨d, hd, hH⟩ := H (fun _ => -1) (fun s => 2 * Real.sin s) continuous_const
    (by fun_prop) (-1) 0 hA hB (by norm_num)
  have he0 : (0:ℝ) < d / 2 := by positivity
  have hT : Tendsto (fun t : ℝ => ∫ s in (0:ℝ)..t, (2 * (-1:ℝ) + (2 * Real.sin (s / (d / 2))) ^ 2))
      atTop atBot := hH (d / 2) ⟨he0, by linarith⟩
  set e := d / 2
  have hF : ∀ s : ℝ, HasDerivAt (fun x => -e * Real.sin (x * (2 / e)))
      (2 * (-1:ℝ) + (2 * Real.sin (s / e)) ^ 2) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => x * (2 / e)) (2 / e) s := hasDerivAt_mul_const _
    have h2 := h1.sin.const_mul (-e)
    have hc : Real.cos (s * (2 / e)) = 1 - 2 * Real.sin (s / e) ^ 2 := by
      rw [show s * (2 / e) = 2 * (s / e) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (s / e)]
    exact h2.congr_deriv (by
      linear_combination (-2 * Real.cos (s * (2 / e))) * (mul_inv_cancel₀ he0.ne') + (-2) * hc)
  have hint : ∀ t : ℝ, ∫ s in (0:ℝ)..t, (2 * (-1:ℝ) + (2 * Real.sin (s / e)) ^ 2)
      = (fun x => -e * Real.sin (x * (2 / e))) t - (fun x => -e * Real.sin (x * (2 / e))) 0 :=
    fun t => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      ((by fun_prop : Continuous fun s : ℝ => 2 * (-1:ℝ) + (2 * Real.sin (s / e)) ^ 2).intervalIntegrable 0 t)
  obtain ⟨t, ht⟩ := (hT.eventually (eventually_le_atBot (-e - 1))).exists
  rw [hint t] at ht
  simp only [zero_mul, Real.sin_zero, mul_zero, sub_zero] at ht
  nlinarith [Real.sin_le_one (t * (2 / e))]
