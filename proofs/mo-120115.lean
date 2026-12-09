import OMAStatements.S_mo_120115
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_120115.main := by
  constructor
  · simp
  · have hfun : (fun t : ℝ => 1 / t ^ 2) = fun t : ℝ => t ^ (-2 : ℝ) := by
      ext t
      rw [Real.rpow_neg_eq_inv_rpow, one_div]
      norm_cast
      rw [inv_pow]
    rw [hfun, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
