import OMAStatements.S_mo_416719
import Mathlib

open OMA.S_mo_416719

theorem OMA.solution : type_of% @OMA.S_mo_416719.main := by
  intro R _ q i j h
  rw [Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> first
    | exact (h rfl).elim
    | change _ = (0 : R)
      simp only [a, T, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_zero',
        Matrix.cons_val_succ, Matrix.cons_val_succ', Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
      ring
