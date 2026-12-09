import OMAStatements.S_arxiv_2108_11612
import Mathlib

namespace OMA.P_arxiv_2108_11612

open MeasureTheory ProbabilityTheory Real Set

theorem const_eq (q : ℝ) :
    2 * ((√(2 * π))⁻¹ * ((1 / 2 : ℝ) ^ (-(q + 1) / 2) * (1 / 2))) =
      (2 : ℝ) ^ (q / 2) / √π := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hs2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr h2
  have e1 : (1 / 2 : ℝ) ^ (-(q + 1) / 2) = (2 : ℝ) ^ (q / 2) * √2 := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      Real.sqrt_eq_rpow, ← Real.rpow_add h2]
    congr 1
    ring
  rw [e1, Real.sqrt_mul (by norm_num)]
  field_simp

theorem solution_main : type_of% @OMA.S_arxiv_2108_11612.main := by
  intro q hq
  have hq' : (-1 : ℝ) < q := by linarith
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have hfun : (fun x : ℝ => gaussianPDFReal 0 1 x • |x| ^ q) =
      fun x : ℝ => (fun y : ℝ => (√(2 * π))⁻¹ * (y ^ q * rexp (-(1 / 2) * y ^ (2 : ℝ)))) |x| := by
    funext x
    rw [gaussianPDFReal_def, smul_eq_mul]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [Real.rpow_two, sq_abs]
    rw [mul_assoc, mul_comm (rexp _)]
    congr 3
    ring
  rw [hfun, integral_comp_abs
    (f := fun y : ℝ => (√(2 * π))⁻¹ * (y ^ q * rexp (-(1 / 2) * y ^ (2 : ℝ)))),
    integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hq' (by norm_num)]
  rw [← const_eq q]
  ring

end OMA.P_arxiv_2108_11612

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_11612.main :=
  OMA.P_arxiv_2108_11612.solution_main
