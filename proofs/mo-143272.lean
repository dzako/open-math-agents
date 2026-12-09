import OMAStatements.S_mo_143272
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_143272.main := by
  intro F _ a b
  constructor
  · rw [Matrix.charpoly_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.C_add, Polynomial.C_mul]
    ring
  · simp only [discrim]; ring
