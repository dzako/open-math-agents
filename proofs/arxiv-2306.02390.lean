import OMAStatements.S_arxiv_2306_02390
import Mathlib

namespace OMA.P_arxiv_2306_02390
open OMA.S_arxiv_2306_02390

theorem hX2 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    xbar F a ^ 2 = 1 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, xbar] <;> field_simp

theorem hYY (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    ybar F * ybar F =
    (!![0, 1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, -1, 0, 0, -2;
      0, 0, 0, 0, 0, 0, 0, 0, -2;
      0, 0, 0, 1, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 1, -1 / 2, 0, 1] : Matrix (Fin 9) (Fin 9) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, ybar] <;> field_simp <;> ring

theorem hY3 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    ybar F ^ 3 = 1 := by
  rw [pow_succ, pow_two, hYY F h2 a ha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, ybar] <;> field_simp <;> ring

theorem hYJ (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (ybar F).transpose * J F =
    (!![0, 1, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, -1, 0, 0, -2;
      0, 0, 0, 0, 0, 1, -1 / 2, 0, 1;
      0, 0, 0, 1, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0, 0, -2] : Matrix (Fin 9) (Fin 9) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, ybar, J]

theorem hYJY (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (ybar F).transpose * J F * ybar F = J F := by
  rw [hYJ F h2 a ha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, ybar, J] <;> field_simp <;> ring

theorem hXJ (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a).transpose * J F =
      (!![1, 0, 0, 0, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 1, 0, 0, 0, 0, 0;
        0, 0, 1, 0, 0, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 1, 0, 0, 0;
        0, 0, 0, 0, 1, 0, 0, 0, 0;
        0, 0, 0, 0, 0, 0, a / 2, 0, 0;
        0, 0, 0, 0, 0, 0, 0, -1, 0;
        0, 0, 0, 0, 0, 0, 0, 0, 2 / a] : Matrix (Fin 9) (Fin 9) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, xbar, J]

theorem hXJX (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a).transpose * J F * xbar F a = J F := by
  rw [hXJ F h2 a ha]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, xbar, J] <;> field_simp

theorem hJJ (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    J F * J F = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, J]

theorem htr (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (xbar F a * ybar F).trace = -(a + a⁻¹) := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, xbar, ybar]
  field_simp

end OMA.P_arxiv_2306_02390

open OMA.S_arxiv_2306_02390 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  have hX2 := OMA.P_arxiv_2306_02390.hX2 F h2 a ha
  have hYY := OMA.P_arxiv_2306_02390.hYY F h2 a ha
  have hY3 := OMA.P_arxiv_2306_02390.hY3 F h2 a ha
  have hYJ := OMA.P_arxiv_2306_02390.hYJ F h2 a ha
  have hYJY := OMA.P_arxiv_2306_02390.hYJY F h2 a ha
  have hXJX := OMA.P_arxiv_2306_02390.hXJX F h2 a ha
  have hJJ := OMA.P_arxiv_2306_02390.hJJ F h2 a ha
  have htr := OMA.P_arxiv_2306_02390.htr F h2 a ha
  have hdet : (ybar F).det = 1 := by
    have d3 : (ybar F).det ^ 3 = 1 := by
      rw [← Matrix.det_pow, hY3, Matrix.det_one]
    have dJ : (J F).det ≠ 0 := by
      intro h
      have := congrArg Matrix.det hJJ
      rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
      exact zero_ne_one this
    have d2 : (ybar F).det ^ 2 = 1 := by
      have := congrArg Matrix.det hYJY
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at this
      have e : ((ybar F).det ^ 2 - 1) * (J F).det = 0 := by linear_combination this
      rcases mul_eq_zero.1 e with h | h
      · linear_combination h
      · exact absurd h dJ
    linear_combination d3 - (ybar F).det * d2
  exact ⟨hX2, hY3, hdet, hXJX, hYJY, htr⟩
