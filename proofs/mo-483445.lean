import OMAStatements.S_mo_483445
import Mathlib
open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_483445.main := by
  intro h
  have h1 := h 2 ![3, 2] ![2, 1] ![1, 0] 1
    (by intro j; fin_cases j <;> norm_num) (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    OMA.S_mo_483445.localC, OMA.S_mo_483445.localD, OMA.S_mo_483445.primePower] at h1
  norm_num at h1
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 : (2 * Real.pi * I) * ((n : ℂ) - 1 / 3) = 0 := by
    linear_combination -hn
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact Complex.two_pi_I_ne_zero (by simpa using h3)
  · have h4 : ((n : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by push_cast; linear_combination h3
    have h5 : (n : ℝ) = 1 / 3 := by exact_mod_cast h4
    have h6 : (3 * n : ℝ) = 1 := by rw [h5]; norm_num
    have h7 : 3 * n = 1 := by exact_mod_cast h6
    omega
