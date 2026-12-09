import OMAStatements.S_mo_41808
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_41808.main := by
  intro n M hM
  set h := hM.isHermitian with hh
  set U := h.eigenvectorUnitary with hU
  have hspec : M = (U : Matrix (Fin n) (Fin n) ℝ) *
      diagonal (RCLike.ofReal ∘ h.eigenvalues) * (star U : Matrix (Fin n) (Fin n) ℝ) := by
    have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hnn : ∀ i, 0 ≤ h.eigenvalues i := fun i => hM.eigenvalues_nonneg i
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal (Real.sqrt ∘ h.eigenvalues) with hD
  have hDD : D * D = diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    rw [hD, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Real.mul_self_sqrt (hnn i)]
  have hDt : Dᵀ = D := by rw [hD, diagonal_transpose]
  have hstarU : (star U : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hUU : (star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hDpsd : D.PosSemidef := by
    rw [hD, posSemidef_diagonal_iff]
    intro i; exact Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · show (U : Matrix (Fin n) (Fin n) ℝ) * D * ((U : Matrix (Fin n) (Fin n) ℝ) * D)ᵀ = M
    rw [transpose_mul, hDt, ← hstarU, hspec, ← hDD]
    simp only [Matrix.mul_assoc]
  · show ((U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ)).PosSemidef
    have := hDpsd.mul_mul_conjTranspose_same (U : Matrix (Fin n) (Fin n) ℝ)
    rwa [← star_eq_conjTranspose] at this
  · show (U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ) *
      ((U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ)) = M
    rw [hspec, ← hDD]
    calc (U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ) *
          ((U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ))
        = (U : Matrix (Fin n) (Fin n) ℝ) * D * ((star U : Matrix (Fin n) (Fin n) ℝ) *
          (U : Matrix (Fin n) (Fin n) ℝ)) * D * (star U : Matrix (Fin n) (Fin n) ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
