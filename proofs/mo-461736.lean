import OMAStatements.S_mo_461736
import Mathlib

/-!
Clearing the nonzero denominator (2y)^2, the equation reads 9x^4 = 12x y^2, and substituting
y^2 = x^3 + B turns the difference into 3x(x^3 + 4B).
-/

theorem OMA.solution : type_of% @OMA.S_mo_461736.main := by
  intro K _ _ x y B hy hcurve
  have h2 : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hy)
  rw [div_pow, div_eq_iff h2]
  constructor
  · intro h
    linear_combination -h - 12 * x * hcurve
  · intro h
    linear_combination -h - 12 * x * hcurve
