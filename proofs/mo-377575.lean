import OMAStatements.S_mo_377575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377575.main := by
  rintro ⟨Q, U, hQ, hU, hA⟩
  set A : Matrix (Fin 2) (Fin 2) ℂ := !![2 * Complex.I, 1; 1, 0] with hAdef
  have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.mp hQ
  have hUA : U = Q.transpose * A * Q := by
    rw [hA]
    calc U = (Q.transpose * Q) * U * (Q.transpose * Q) := by rw [hQ']; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have hAT : A.transpose = A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hAdef]
  have hUT : U.transpose = U := by
    rw [hUA]; simp [Matrix.transpose_mul, hAT, Matrix.mul_assoc]
  have h10 : U 1 0 = 0 := hU 1 0 (by decide)
  have h01 : U 0 1 = 0 := by
    have := congrFun (congrFun hUT 1) 0
    simp at this; rw [this]; exact h10
  have htr : A.trace = U.trace := by
    rw [hA, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ', Matrix.one_mul]
  have hdet : A.det = U.det := by
    have h1 : Q.det * Q.det = 1 := by
      have := congrArg Matrix.det hQ
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    rw [hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    linear_combination U.det * h1
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at htr
  rw [Matrix.det_fin_two, Matrix.det_fin_two, h01, h10] at hdet
  simp [hAdef] at htr hdet
  have hd0 : U 0 0 = Complex.I := by
    have : (U 0 0 - Complex.I) ^ 2 = 0 := by
      linear_combination (-U 0 0) * htr + hdet + Complex.I_sq
    simpa [sub_eq_zero] using this
  have hd1 : U 1 1 = Complex.I := by
    linear_combination -htr - hd0
  have hUi : U = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hd0, hd1, h01, h10]
  have : A = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hA, hUi, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQ]
  have := congrFun (congrFun this 0) 1
  simp [hAdef] at this

