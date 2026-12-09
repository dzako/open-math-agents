import OMAStatements.S_mo_236606
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_236606.main := by
  intro m r Q a d₁ d₂ t hQtQ hQQt ha hd hl A D U W l
  set L : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ :=
    Matrix.diagonal l with hLdef
  set Li : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ :=
    Matrix.diagonal (fun i => (l i)⁻¹) with hLi
  have hLLi : L * Li = 1 := by
    rw [hLdef, hLi, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hl i)
  have hUU : D = d₁ • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) +
      (d₂ - d₁) • (U * Uᵀ) := by
    ext (i|i) (j|j)
    · by_cases h : i = j <;> simp [D, U, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Finset.sum_ite_eq, Finset.sum_ite_eq', h] <;> first | ring1 | (intro h'; exact absurd h'.symm h)
    · simp [D, U, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Finset.sum_ite_eq, Finset.sum_ite_eq']
    · simp [D, U, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Finset.sum_ite_eq, Finset.sum_ite_eq']
    · by_cases h : i = j <;> simp [D, U, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Finset.sum_ite_eq, Finset.sum_ite_eq', h] <;> first | ring1 | (intro h'; exact absurd h'.symm h)
  have hLsplit : L = (t - d₁) • (1 : Matrix (OMA.S_mo_236606.Index m r)
      (OMA.S_mo_236606.Index m r) ℝ) - Matrix.diagonal a := by
    ext i j; by_cases h : i = j
    · subst h; simp [hLdef, l]
    · simp [hLdef, Matrix.diagonal_apply, Matrix.one_apply, h]
  have hQLQ : Q * L * Qᵀ = (t - d₁) • (1 : Matrix (OMA.S_mo_236606.Index m r)
      (OMA.S_mo_236606.Index m r) ℝ) - A := by
    rw [hLsplit, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hQQt]
  have hk : Q * L * Qᵀ * ((d₂ - d₁) • (Q * Li * Qᵀ * U) * Uᵀ) = (d₂ - d₁) • (U * Uᵀ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, hQtQ, Matrix.one_mul, ← Matrix.mul_assoc L Li, hLLi,
      Matrix.one_mul, ← Matrix.mul_assoc Q Qᵀ, hQQt, Matrix.one_mul]
  have hsc : Matrix.scalar (OMA.S_mo_236606.Index m r) t =
      t • (1 : Matrix (OMA.S_mo_236606.Index m r) (OMA.S_mo_236606.Index m r) ℝ) := by
    simp [Matrix.smul_one_eq_diagonal]
  have hfac : Matrix.scalar (OMA.S_mo_236606.Index m r) t - (A + D) =
      (Q * L * Qᵀ) * (1 - ((d₂ - d₁) • (Q * Li * Qᵀ * U)) * Uᵀ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hk, hQLQ, hUU, hsc]
    simp only [sub_smul]
    abel
  have h1 : Q.det * Q.det = 1 := by
    have h0 := congrArg Matrix.det hQtQ
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h0
  have hdetQLQ : (Q * L * Qᵀ).det = ∏ i, l i := by
    rw [Matrix.det_mul, Matrix.det_mul, hLdef, Matrix.det_diagonal, Matrix.det_transpose]
    linear_combination (∏ i, l i) * h1
  have hX : Uᵀ * ((d₂ - d₁) • (Q * Li * Qᵀ * U)) = (d₂ - d₁) • (Wᵀ * Li * W) := by
    rw [Matrix.mul_smul]
    congr 1
    simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.eval_charpoly, hfac, Matrix.det_mul, Matrix.det_one_sub_mul_comm, hX, hdetQLQ]
