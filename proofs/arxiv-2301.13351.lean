import OMAStatements.S_arxiv_2301_13351
import Mathlib

namespace OMA.P_arxiv_2301_13351

open Matrix
open scoped MatrixOrder

theorem solution_main : type_of% @OMA.S_arxiv_2301_13351.main := by
  intro n _ _ M G Δt κ hM hG hΔt hκ S c A B
  have hM0 : (0 : Matrix n n ℝ) ≤ M := hM.posSemidef.nonneg
  have hSS : S * S = M := CFC.sqrt_mul_sqrt_self M hM0
  have hS0 : (0 : Matrix n n ℝ) ≤ S := CFC.sqrt_nonneg M
  have hSsa : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg hS0
  have hSH : Sᴴ = S := hSsa
  have hSU : IsUnit S := by
    have h1 : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    rw [← hSS, Matrix.det_mul] at h1
    exact (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_of_mul_isUnit_left h1)
  have hc : 0 < c := inv_pos.mpr (mul_pos hΔt hκ)
  have hGi : IsUnit G⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hG
  have hK : ((G⁻¹)ᵀ * M * G⁻¹).PosDef := by
    have := hM.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hGi)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  refine ⟨hSU, ?_, ?_⟩
  · have hMS : M * S⁻¹ = S := by
      rw [← hSS, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).mp hSU),
        Matrix.mul_one]
    have hSSi : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det S).mp hSU)
    show S * (1 + c • ((G⁻¹)ᵀ * M * G⁻¹ * M)) * S⁻¹ = 1 + c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S)
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSSi, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    simp only [Matrix.mul_assoc]
    rw [hMS]
  · have hP : (S * (G⁻¹)ᵀ * M * G⁻¹ * S).PosDef := by
      have := hK.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hSU)
      rw [hSH] at this
      simpa only [Matrix.mul_assoc] using this
    exact Matrix.PosDef.one.add (hP.smul hc)

end OMA.P_arxiv_2301_13351

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_13351.main :=
  OMA.P_arxiv_2301_13351.solution_main
