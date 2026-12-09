import OMAStatements.S_mo_376639
import Mathlib

open Polynomial

theorem mo376639_cm : Matrix.charmatrix OMA.S_mo_376639.cartanE6 =
    !![X - 2, 1, 0, 0, 0, 0;
      1, X - 2, 1, 0, 0, 0;
      0, 1, X - 2, 1, 0, 1;
      0, 0, 1, X - 2, 1, 0;
      0, 0, 0, 1, X - 2, 0;
      0, 0, 1, 0, 0, X - 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.charmatrix_apply, OMA.S_mo_376639.cartanE6, Matrix.diagonal_apply]

theorem mo376639_part1 : OMA.S_mo_376639.cartanE6.charpoly =
    (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by
  rw [Matrix.charpoly, mo376639_cm]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_succAbove_zero,
    Fin.succ_succAbove_succ, Fin.succAbove_zero, Fin.zero_succAbove, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.of_apply, Fin.val_zero, Fin.val_succ,
    Matrix.det_isEmpty, Matrix.cons_val', Matrix.cons_val_fin_one]
  ring

theorem mo376639_quartic :
    ((X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
      (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) : ℝ[X]) =
      X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1 := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have hs0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hss : √3 ^ 2 = 3 := Real.sq_sqrt h3
  have hsle : √3 ≤ 2 := by nlinarith
  have ha : √(2 + √3) ^ 2 = 2 + √3 := Real.sq_sqrt (by linarith)
  have hb : √(2 - √3) ^ 2 = 2 - √3 := Real.sq_sqrt (by linarith)
  have hA : (C (√(2 + √3)) : ℝ[X]) ^ 2 = 2 + C √3 := by
    rw [← C_pow, ha, C_add]; rfl
  have hB : (C (√(2 - √3)) : ℝ[X]) ^ 2 = 2 - C √3 := by
    rw [← C_pow, hb, C_sub]; rfl
  have hS : (C √3 : ℝ[X]) ^ 2 = 3 := by
    rw [← C_pow, hss]; rfl
  simp only [C_sub, C_add]
  have e2 : (C 2 : ℝ[X]) = 2 := rfl
  rw [e2]
  linear_combination (C (√(2 - √3)) ^ 2 - (X - 2) ^ 2) * hA - ((X - 2) ^ 2 - 2 - C √3) * hB - hS

theorem mo376639_part2 : (OMA.S_mo_376639.cartanE6.map (Int.castRingHom ℝ)).charpoly =
        (X - C 1) * (X - C 3) *
          (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
          (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) := by
  rw [Matrix.charpoly_map, mo376639_part1]
  have hq := mo376639_quartic
  have e1 : (C 1 : ℝ[X]) = 1 := C_1
  have e3 : (C 3 : ℝ[X]) = 3 := rfl
  rw [e1, e3]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  rw [mul_assoc (X - 1) (X - 3), mul_assoc ((X - 1) * (X - 3)), mul_assoc ((X - 1) * (X - 3)),
    mul_assoc ((X - 1) * (X - 3))]
  rw [hq]; ring

theorem OMA.solution : type_of% @OMA.S_mo_376639.main := ⟨mo376639_part1, mo376639_part2⟩
