import OMAStatements.S_mo_164933
import Mathlib
open scoped Matrix Kronecker
open Matrix

theorem OMA.key1 {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X)ᵀ * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
      * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X) = S⁻¹ ⊗ₖ (Xᵀ * X) := by
  rw [Matrix.inv_kronecker, inv_one, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

theorem OMA.key2 {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : IsUnit S.det) :
    (S⁻¹ ⊗ₖ (Xᵀ * X))⁻¹ * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X)ᵀ * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
      = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ ((Xᵀ * X)⁻¹ * Xᵀ) := by
  rw [Matrix.inv_kronecker, Matrix.inv_kronecker, inv_one, Matrix.nonsing_inv_nonsing_inv _ hS,
    ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp [Matrix.mul_nonsing_inv _ hS]

theorem OMA.solution : type_of% @OMA.S_mo_164933.main := by
  intro n p X S y _hX hS
  have hcov : OMA.S_mo_164933.glsCov X S = S ⊗ₖ (Xᵀ * X)⁻¹ := by
    show (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X)ᵀ * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
      * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X))⁻¹ = _
    rw [OMA.key1, Matrix.inv_kronecker, Matrix.nonsing_inv_nonsing_inv _ hS]
  refine ⟨fun k j => ?_, fun k j₁ j₂ => ?_⟩
  · show ((((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X)ᵀ * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
      * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X))⁻¹ * ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ X)ᵀ
      * (S ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).mulVec y (k, j) = _
    rw [OMA.key1, OMA.key2 X S hS]
    unfold OMA.S_mo_164933.olsEstimate
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    fin_cases k <;> simp [Fin.sum_univ_two]
  · rw [hcov, Matrix.kroneckerMap_apply]
