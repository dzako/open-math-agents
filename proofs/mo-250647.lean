import OMAStatements.S_mo_250647
import Mathlib

/-!
The inner integral is computed by the substitution y ↦ x - y and the power rule:
it equals x^2 - x + 1/3. The outer integral of that polynomial is 1/6 by the
fundamental theorem of calculus with antiderivative x^3/3 - x^2/2 + x/3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  have h : ∀ x : ℝ, ∫ y in (0:ℝ)..1, (x - y) ^ 2 = x ^ 2 - x + 1 / 3 := by
    intro x
    rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ 2) x, integral_pow]
    ring
  simp_rw [h]
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 3 / 3 - x ^ 2 / 2 + x / 3)
      (x ^ 2 - x + 1 / 3) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x ^ 3 / 3 - x ^ 2 / 2 + x / 3)
        ((3 : ℕ) * x ^ (3 - 1) / 3 - (2 : ℕ) * x ^ (2 - 1) / 2 + 1 / 3) x :=
      (((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_id' x).div_const 3)
    refine h1.congr_deriv ?_
    rw [show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous fun x : ℝ => x ^ 2 - x + 1 / 3).intervalIntegrable 0 1)]
  norm_num
