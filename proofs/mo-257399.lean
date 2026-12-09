import OMAStatements.S_mo_257399
import Mathlib

open Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257399.main) := by
  intro h
  have hI : -I = exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hq : -I / exp (Real.pi / 4 * I) = exp (((-(3 * Real.pi / 4)) : ℝ) * I) := by
    rw [hI, ← exp_sub]
    congr 1
    push_cast
    ring
  have harg : arg (-I / exp (Real.pi / 4 * I)) = -(3 * Real.pi / 4) := by
    rw [hq, exp_mul_I, arg_cos_add_sin_mul_I]
    have := Real.pi_pos
    constructor <;> linarith
  unfold OMA.S_mo_257399.e at h
  rw [harg] at h
  have hp := Real.pi_gt_three
  rw [abs_of_neg (by linarith), div_eq_iff (by positivity)] at h
  nlinarith
