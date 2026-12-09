import OMAStatements.S_mo_230929
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_230929.main := by
  intro R _ f
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X, one_mul]
  ring
