import OMAStatements.S_mo_273641
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273641.main := by
  intro x y _ _ h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
  · linear_combination (-Complex.I) * (y 1 0 * h01 - y 0 1 * h10)
  · linear_combination (-Complex.I) * (y 0 1 * h00 + (y 1 1 - y 0 0) * h01 - y 0 1 * h11)
  · linear_combination (-Complex.I) * (-(y 1 0) * h00 + (y 0 0 - y 1 1) * h10 + y 1 0 * h11)
  · linear_combination (-Complex.I) * (-(y 1 0) * h01 + y 0 1 * h10)
  · linear_combination (-Complex.I) * (-(x 1 0) * h01 + x 0 1 * h10)
  · linear_combination (-Complex.I) * (-(x 0 1) * h00 + (x 0 0 - x 1 1) * h01 + x 0 1 * h11)
  · linear_combination (-Complex.I) * (x 1 0 * h00 + (x 1 1 - x 0 0) * h10 - x 1 0 * h11)
  · linear_combination (-Complex.I) * (x 1 0 * h01 - x 0 1 * h10)
