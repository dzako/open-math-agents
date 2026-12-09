import OMAStatements.S_mo_401288
import Mathlib

open OMA.S_mo_401288 in
theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, fun A hA => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [Matrix.trace_fin_two] at hA
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F, H]
    linear_combination hA
