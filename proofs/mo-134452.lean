import OMAStatements.S_mo_134452
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_134452.main := by
  intro n A B e h
  calc ∏ i, e i
      = (Matrix.diagonal e).det := Matrix.det_diagonal.symm
    _ = ((↑(A * B * A⁻¹ * B⁻¹) : Matrix (Fin n) (Fin n) ℂ)).det := congrArg Matrix.det h.symm
    _ = ((A : Matrix (Fin n) (Fin n) ℂ).det * (↑A⁻¹ : Matrix (Fin n) (Fin n) ℂ).det) *
        ((B : Matrix (Fin n) (Fin n) ℂ).det * (↑B⁻¹ : Matrix (Fin n) (Fin n) ℂ).det) := by
          simp only [Units.val_mul, Matrix.det_mul]; ring
    _ = ((↑(A * A⁻¹) : Matrix (Fin n) (Fin n) ℂ)).det *
        ((↑(B * B⁻¹) : Matrix (Fin n) (Fin n) ℂ)).det := by
          simp only [Units.val_mul, Matrix.det_mul]
    _ = 1 := by simp
