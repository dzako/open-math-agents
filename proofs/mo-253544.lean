import OMAStatements.S_mo_253544
import Mathlib

open OMA.S_mo_253544


theorem OMA.solution : type_of% @OMA.S_mo_253544.main := by
  intro a
  have h := integral_cexp_quadratic (b := -1) (by norm_num) (Complex.I * a) 0
  have e : ∀ t : ℝ, Complex.exp (Complex.I * a * t) * Complex.exp (-(t:ℂ)^2) =
      Complex.exp (-1 * (t:ℂ)^2 + Complex.I * a * t + 0) := by
    intro t; rw [← Complex.exp_add]; congr 1; ring
  simp_rw [e]
  rw [h, show (Real.pi:ℂ) / -(-1) = Real.pi by ring,
    show (0:ℂ) - (Complex.I * a)^2/(4*(-1)) = -(a:ℂ)^2/4 by linear_combination ((a:ℂ)^2/4) * Complex.I_sq]
