import OMAStatements.S_mo_371583
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_371583.main := by
  intro n A B C hA hB hBC hCB
  have hCT : C.transpose = C := by
    have h1 : B * C.transpose = 1 := by
      have := congr_arg Matrix.transpose hCB
      rw [Matrix.transpose_mul, Matrix.transpose_one, hB] at this
      exact this
    calc C.transpose = (C * B) * C.transpose := by rw [hCB, Matrix.one_mul]
      _ = C * (B * C.transpose) := by rw [Matrix.mul_assoc]
      _ = C * 1 := by rw [h1]
      _ = C := Matrix.mul_one C
  calc (C * A).transpose * B = (A.transpose * C.transpose) * B := by rw [Matrix.transpose_mul]
    _ = A * C * B := by rw [hA, hCT]
    _ = A * (C * B) := by rw [Matrix.mul_assoc]
    _ = A := by rw [hCB, Matrix.mul_one]
    _ = (B * C) * A := by rw [hBC, Matrix.one_mul]
    _ = B * (C * A) := by rw [Matrix.mul_assoc]
