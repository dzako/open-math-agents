import OMAStatements.S_mo_385665
import Mathlib

namespace P385665
open OMA.S_mo_385665 Polynomial

theorem cp (A : Matrix (Fin 4) (Fin 4) ℝ) : A.charpoly =
    Matrix.det (Matrix.of fun i j => (if i = j then (X : ℝ[X]) else 0) - C (A i j)) := by
  rw [Matrix.charpoly]
  congr 1

theorem cpG0 : G0.charpoly = (X - 3) * (X + 1) * (X + 1) * (X + 1) := by
  rw [cp, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, G0, Fin.succAbove]
  ring

theorem cpG1 : G1.charpoly = X * (X + 1) * (X ^ 2 - X - 4) := by
  rw [cp, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, G1, Fin.succAbove]
  ring

theorem cpG2 : G2.charpoly = X ^ 2 * (X ^ 2 - 4) := by
  rw [cp, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, G2, Fin.succAbove]
  ring

theorem cpG3 : G3.charpoly = (X ^ 2 - X - 1) * (X ^ 2 + X - 1) := by
  rw [cp, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, G3, Fin.succAbove]
  ring

theorem cpG4 : G4.charpoly = X ^ 2 * (X ^ 2 - 2) := by
  rw [cp, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, G4, Fin.succAbove]
  ring

theorem cpG5 : G5.charpoly = X ^ 2 * (X ^ 2 - 1) := by
  rw [cp, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, G5, Fin.succAbove]
  ring

theorem quad (a b : ℝ) : (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  simp only [map_add, map_mul]; ring

theorem energy_of (A : Matrix (Fin 4) (Fin 4) ℝ) (s : Multiset ℝ)
    (h : A.charpoly = (s.map fun a => X - C a).prod) : energy A = (s.map abs).sum := by
  unfold energy; rw [h, roots_multiset_prod_X_sub_C]

end P385665

open OMA.S_mo_385665 P385665 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_385665.main := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have g17 : 1 < Real.sqrt 17 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have g5 : 1 < Real.sqrt 5 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have g2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [energy_of G0 {3, -1, -1, -1} (by
      rw [cpG0]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_singleton, Multiset.prod_singleton]
      simp only [map_neg, map_one, map_ofNat]
      ring)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num
  · rw [energy_of G1 {0, -1, (1 + Real.sqrt 17) / 2, (1 - Real.sqrt 17) / 2} (by
      rw [cpG1]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_singleton, Multiset.prod_singleton]
      rw [quad, show (1 + Real.sqrt 17) / 2 + (1 - Real.sqrt 17) / 2 = 1 by ring,
        show (1 + Real.sqrt 17) / 2 * ((1 - Real.sqrt 17) / 2) = -4 by nlinarith]
      simp only [map_neg, map_one, map_zero, map_ofNat]
      ring)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    rw [abs_of_pos (by linarith : (0:ℝ) < (1 + Real.sqrt 17) / 2),
      abs_of_neg (by linarith : (1 - Real.sqrt 17) / 2 < 0)]
    norm_num
    ring
  · rw [energy_of G2 {0, 0, 2, -2} (by
      rw [cpG2]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_singleton, Multiset.prod_singleton]
      simp only [map_neg, map_zero, map_ofNat]
      ring)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num
  · rw [energy_of G3 {(1 + Real.sqrt 5) / 2, (1 - Real.sqrt 5) / 2, (-1 + Real.sqrt 5) / 2,
        (-1 - Real.sqrt 5) / 2} (by
      rw [cpG3]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_singleton, Multiset.prod_singleton]
      rw [← mul_assoc, quad, quad,
        show (1 + Real.sqrt 5) / 2 + (1 - Real.sqrt 5) / 2 = 1 by ring,
        show (1 + Real.sqrt 5) / 2 * ((1 - Real.sqrt 5) / 2) = -1 by nlinarith,
        show (-1 + Real.sqrt 5) / 2 + (-1 - Real.sqrt 5) / 2 = -1 by ring,
        show (-1 + Real.sqrt 5) / 2 * ((-1 - Real.sqrt 5) / 2) = -1 by nlinarith]
      simp only [map_neg, map_one]
      ring)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    rw [abs_of_pos (by linarith : (0:ℝ) < (1 + Real.sqrt 5) / 2),
      abs_of_neg (by linarith : (1 - Real.sqrt 5) / 2 < 0),
      abs_of_pos (by linarith : (0:ℝ) < (-1 + Real.sqrt 5) / 2),
      abs_of_neg (by linarith : (-1 - Real.sqrt 5) / 2 < 0)]
    ring
  · rw [energy_of G4 {0, 0, Real.sqrt 2, -Real.sqrt 2} (by
      rw [cpG4]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_singleton, Multiset.prod_singleton]
      rw [quad, show Real.sqrt 2 + -Real.sqrt 2 = 0 by ring,
        show Real.sqrt 2 * -Real.sqrt 2 = -2 by nlinarith]
      simp only [map_neg, map_zero, map_ofNat]
      ring)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    rw [abs_of_pos g2, abs_of_neg (by linarith : -Real.sqrt 2 < 0)]
    norm_num
    ring
  · rw [energy_of G5 {0, 0, 1, -1} (by
      rw [cpG5]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_singleton, Multiset.prod_singleton]
      simp only [map_neg, map_zero, map_one]
      ring)]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    norm_num
