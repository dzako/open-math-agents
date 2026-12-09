import OMAStatements.S_arxiv_2405_00947
import Mathlib

namespace OMA.P_arxiv_2405_00947

open scoped InnerProductSpace Matrix
open OMA.S_arxiv_2405_00947

theorem transpose_inner {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪Mᵀ.toEuclideanLin y, x⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ := by
  have h : Mᵀ = Mᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial M).symm
  rw [h, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

theorem quad_hasFDerivAt {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : Mᵀ = M)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun b : EuclideanSpace ℝ (Fin m) => ⟪b, M.toEuclideanLin b⟫_ℝ)
      (InnerProductSpace.toDual ℝ _ ((2 : ℝ) • M.toEuclideanLin x)) x := by
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.toContinuousLinearMap M.toEuclideanLin
  have hT : ∀ v, T v = M.toEuclideanLin v := fun v => rfl
  have h1 := (hasFDerivAt_id x).inner ℝ (T.hasFDerivAt (x := x))
  refine h1.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, hT,
    id]
  have hs : ⟪x, M.toEuclideanLin h⟫_ℝ = ⟪M.toEuclideanLin x, h⟫_ℝ := by
    rw [← transpose_inner, hM]
  rw [hs, real_inner_comm h, inner_smul_left]
  simp only [RCLike.conj_to_real]
  ring_nf
  linarith [real_inner_comm (M.toEuclideanLin x) h, real_inner_comm h (M.toEuclideanLin x)]

theorem solution_main : type_of% @OMA.S_arxiv_2405_00947.main := by
  intro m n L B₁ B₂ β demand current hL
  have hLt : Lᵀ = L := by
    have := hL.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    exact this
  constructor
  · rw [hasGradientAt_iff_hasFDerivAt]
    let S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      LinearMap.toContinuousLinearMap B₂.toEuclideanLin
    have hS : ∀ v, S v = B₂.toEuclideanLin v := fun v => rfl
    have ha : HasFDerivAt (fun ε => B₁ + S ε) S 0 := S.hasFDerivAt.const_add B₁
    have hq := quad_hasFDerivAt L hLt B₁
    have h0 : B₁ + S 0 = B₁ := by simp
    rw [← h0] at hq
    have hc := hq.comp (0 : EuclideanSpace ℝ (Fin n)) ha
    rw [h0] at hc
    have hfun : gramianObjective L B₁ B₂ =
        (fun b : EuclideanSpace ℝ (Fin m) => ⟪b, L.toEuclideanLin b⟫_ℝ) ∘
          (fun ε => B₁ + S ε) := by
      funext ε
      simp only [gramianObjective, Function.comp_apply, hS]
    rw [hfun]
    refine hc.congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, hS,
      inner_smul_left, RCLike.conj_to_real]
    rw [transpose_inner]
  · rw [hasGradientAt_iff_hasFDerivAt]
    have hD : (Matrix.diagonal β)ᵀ = Matrix.diagonal β := Matrix.diagonal_transpose β
    have hq := quad_hasFDerivAt (Matrix.diagonal β) hD (current - demand)
    have ha : HasFDerivAt (fun c : EuclideanSpace ℝ (Fin n) => c - demand)
        (ContinuousLinearMap.id ℝ _) current := (hasFDerivAt_id current).sub_const demand
    have hc := hq.comp current ha
    exact hc
end OMA.P_arxiv_2405_00947

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_00947.main :=
  OMA.P_arxiv_2405_00947.solution_main
