import OMAStatements.S_mo_410494
import Mathlib

/-!
cosh u > 0, so a = 1/cosh^2 u > 0 and r = 1/cosh u > 0. Using cosh^2 = sinh^2 + 1,
r^2 + h^2 = (1 + sinh^2 u)/cosh^2 u = 1 and h/r = sinh u. The derivative of
a cosh(x/a) is sinh(x/a), equal to sinh u at x = a u.
-/

theorem OMA.solution : type_of% @OMA.S_mo_410494.main := by
  intro u a r h
  have hC : 0 < Real.cosh u := Real.cosh_pos u
  have hCi : Real.cosh u * (Real.cosh u)⁻¹ = 1 := mul_inv_cancel₀ hC.ne'
  have ha : 0 < a := div_pos one_pos (pow_pos hC 2)
  have hr : 0 < r := mul_pos ha hC
  have e1 := Real.cosh_sq u
  refine ⟨ha, hr, ?_, ?_, ?_⟩
  · show (1 / (Real.cosh u) ^ 2 * Real.cosh u) ^ 2
      + (1 / (Real.cosh u) ^ 2 * Real.cosh u * Real.sinh u) ^ 2 = 1
    linear_combination (-((Real.cosh u)⁻¹ ^ 4 * Real.cosh u ^ 2)) * e1
      + ((Real.cosh u * (Real.cosh u)⁻¹) ^ 3 + (Real.cosh u * (Real.cosh u)⁻¹) ^ 2
        + Real.cosh u * (Real.cosh u)⁻¹ + 1) * hCi
  · rw [div_eq_iff hr.ne']
    ring
  · have hd := ((hasDerivAt_id' (a * u)).div_const a).cosh.const_mul a
    refine hd.congr_deriv ?_
    show a * (Real.sinh (a * u / a) * (1 / a)) = Real.sinh u
    rw [mul_div_cancel_left₀ u ha.ne']
    linear_combination Real.sinh u * (mul_inv_cancel₀ ha.ne')
