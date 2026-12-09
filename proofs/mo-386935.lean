import OMAStatements.S_mo_386935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386935.main := by
  intro n _ _ P Q a b ha hb hA hB
  set A : Matrix n n ℝ := P - a • (1 : Matrix n n ℝ)
  set B : Matrix n n ℝ := Q - b • (1 : Matrix n n ℝ)
  have hdecomp : Matrix.hadamard P Q - (a * b) • (1 : Matrix n n ℝ) =
      Matrix.hadamard A B + a • Matrix.hadamard (1 : Matrix n n ℝ) B +
        b • Matrix.hadamard A (1 : Matrix n n ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [A, B, Matrix.hadamard_apply]
      ring
    · simp [A, B, Matrix.hadamard_apply, hij]
  rw [hdecomp]
  have h1 : (1 : Matrix n n ℝ).PosSemidef := Matrix.PosSemidef.one
  exact ((hA.hadamard hB).add ((h1.hadamard hB).smul ha)).add ((hA.hadamard h1).smul hb)
