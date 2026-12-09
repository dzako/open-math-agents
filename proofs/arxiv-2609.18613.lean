import OMAStatements.S_arxiv_2609_18613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613.main := by
  intro b1 b2 h1 h12
  refine ⟨max 1 (max ((40:ℝ) ^ (b1 - 1)⁻¹) ((20:ℝ) ^ (b2 - b1)⁻¹)), le_max_left _ _, ?_⟩
  intro N hN a ha
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN0 : 0 < N := by linarith
  have hx : 40 ≤ N ^ (b1 - 1) := by
    have : (40:ℝ) ^ (b1 - 1)⁻¹ ≤ N :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    calc (40:ℝ) = ((40:ℝ) ^ (b1 - 1)⁻¹) ^ (b1 - 1) :=
          (Real.rpow_inv_rpow (by norm_num) (by linarith)).symm
      _ ≤ N ^ (b1 - 1) := Real.rpow_le_rpow (by positivity) this (by linarith)
  have hz : 20 ≤ N ^ (b2 - b1) := by
    have : (20:ℝ) ^ (b2 - b1)⁻¹ ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    calc (20:ℝ) = ((20:ℝ) ^ (b2 - b1)⁻¹) ^ (b2 - b1) :=
          (Real.rpow_inv_rpow (by norm_num) (by linarith)).symm
      _ ≤ N ^ (b2 - b1) := Real.rpow_le_rpow (by positivity) this (by linarith)
  have hy : N ^ (b2 - 1) = N ^ (b1 - 1) * N ^ (b2 - b1) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have e1 : (N * a) ^ (b1 - 1) = N ^ (b1 - 1) * a ^ (b1 - 1) := Real.mul_rpow hN0.le ha.le
  have e2 : (N * a) ^ (b2 - 1) = N ^ (b2 - 1) * a ^ (b2 - 1) := Real.mul_rpow hN0.le ha.le
  have e3 : (N * N * a) ^ (b1 - 1) = N ^ (b1 - 1) * N ^ (b1 - 1) * a ^ (b1 - 1) := by
    rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hN0.le hN0.le]
  have e4 : (N * N * a) ^ (b2 - 1) = N ^ (b2 - 1) * N ^ (b2 - 1) * a ^ (b2 - 1) := by
    rw [Real.mul_rpow (by positivity) ha.le, Real.mul_rpow hN0.le hN0.le]
  have hA : 0 < a ^ (b1 - 1) := Real.rpow_pos_of_pos ha _
  have hB : 0 < a ^ (b2 - 1) := Real.rpow_pos_of_pos ha _
  rw [Matrix.det_fin_three]
  simp only [OMA.S_arxiv_2609_18613.linearization, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
  rw [e1, e2, e3, e4]
  generalize N ^ (b1 - 1) = x at *
  generalize N ^ (b2 - b1) = z at *
  rw [hy]
  generalize a ^ (b1 - 1) = A at *
  generalize a ^ (b2 - 1) = B at *
  have hP : 0 ≤ b1 * b2 * A * B := by
    have : 0 < b1 := by linarith
    have : 0 < b2 := by linarith
    positivity
  have key : x * x * (x * z) + (x * z) * (x * z) + x ≤ x * (x * z) * (x * z) / 10 := by
    have hxz : 0 ≤ x * z := by positivity
    have k1 : x * x * (x * z) * 20 ≤ x * (x * z) * (x * z) := by
      have := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ x * x * x)
      nlinarith
    have k2 : (x * z) * (x * z) * 40 ≤ x * (x * z) * (x * z) := by
      have := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (x * z) * (x * z))
      nlinarith
    have k3 : x * 40 ≤ x * (x * z) * (x * z) := by
      have h800 : 800 ≤ x * z := by nlinarith
      have : 40 ≤ (x * z) * (x * z) := by nlinarith
      nlinarith
    nlinarith
  have hK := mul_le_mul_of_nonneg_left key hP
  have hpos := mul_nonneg hP (by positivity : 0 ≤ x * x + x * z)
  nlinarith
