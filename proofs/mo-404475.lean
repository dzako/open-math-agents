import OMAStatements.S_mo_404475
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_404475.main := by
  intro d
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  have e1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((1 : ℕ) : ℂ) ^ 2 / (2 * 2))) = Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (((1 : ℕ) : ℂ) ^ 2 / (2 * 2)) = (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
  have e2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 : ℕ) : ℂ) ^ 2 / (2 * 2))) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (((2 : ℕ) : ℂ) ^ 2 / (2 * 2)) = 2 * Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  rw [e1, e2]
  push_cast
  ring
