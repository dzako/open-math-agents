import OMAStatements.S_mo_211274
import Mathlib

open scoped ComplexOrder BigOperators Matrix

namespace OMA.P_mo_211274

private def nonlinMap (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A.transpose + A.transpose + 1

private lemma one_hermitian :
    (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian :=
  Matrix.isHermitian_one

private lemma one_psd :
    (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self (1 : Matrix (Fin 2) (Fin 2) ℂ)

private lemma transpose_hermitian {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    A.transpose.IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
    congr_fun (congr_fun hA.eq j) i

private lemma transpose_psd {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) :
    A.transpose.PosSemidef := by
  refine ⟨transpose_hermitian hA.isHermitian, ?_⟩
  intro x
  have hy := hA.dotProduct_mulVec_nonneg (star (x : Fin 2 → ℂ))
  have hEq :
      (x.sum fun i xi => x.sum fun j xj => star xi * A.transpose i j * xj) =
        star (star (x : Fin 2 → ℂ)) ⬝ᵥ A *ᵥ star (x : Fin 2 → ℂ) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    have hinner : ∀ i : Fin 2,
        (x.sum fun j xj => star (x i) * A.transpose i j * xj) =
          ∑ j : Fin 2, star (x i) * A.transpose i j * x j :=
      fun i => Finsupp.sum_fintype _ _ (fun _ => by simp)
    simp_rw [hinner]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_star,
      Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hEq]
  exact hy

private def matB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p = (0, 0) ∧ q.1 = q.2 then 1 else 0

private def matA : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  matB.conjTranspose * matB

private lemma matA_eq (p q : Fin 2 × Fin 2) :
    matA p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by
  rw [matA, Matrix.mul_apply, Finset.sum_eq_single (0, 0)]
  · simp only [matB, Matrix.conjTranspose_apply]
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq]
  · intro r _ hr
    simp [matB, Matrix.conjTranspose_apply, hr]
  · intro hr
    simp at hr

end OMA.P_mo_211274

theorem OMA.solution : type_of% @OMA.S_mo_211274.main := by
  refine ⟨2, 2, OMA.P_mo_211274.nonlinMap, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    have hT := OMA.P_mo_211274.transpose_psd hA
    exact (hT.add hT).add OMA.P_mo_211274.one_psd
  · intro A hA
    have hT := OMA.P_mo_211274.transpose_hermitian hA
    exact (hT.add hT).add OMA.P_mo_211274.one_hermitian
  · intro hCP
    have hA_psd : OMA.P_mo_211274.matA.PosSemidef :=
      Matrix.posSemidef_conjTranspose_mul_self OMA.P_mo_211274.matB
    have hAmp := hCP 2 OMA.P_mo_211274.matA hA_psd
    let w : Fin 2 × Fin 2 → ℂ := fun p =>
      if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
    have hw := hAmp.dotProduct_mulVec_nonneg w
    have hval :
        star w ⬝ᵥ OMA.S_mo_211274.amplify OMA.P_mo_211274.nonlinMap
          OMA.P_mo_211274.matA *ᵥ w = -2 := by
      simp [OMA.S_mo_211274.amplify, OMA.P_mo_211274.nonlinMap, OMA.P_mo_211274.matA_eq,
        Matrix.transpose, dotProduct, Matrix.mulVec, Matrix.one_apply, w,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    rw [hval] at hw
    norm_num at hw
  · rintro ⟨L, hL⟩
    have h0 := hL 0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [OMA.P_mo_211274.nonlinMap, Matrix.transpose, map_zero, Matrix.one_apply] at h00
  · refine ⟨fun i j => if i = 0 ∧ j = 0 then 1 else 0, ?_⟩
    intro c hc
    have h00 := congr_fun (congr_fun hc 0) 0
    have h11 := congr_fun (congr_fun hc 1) 1
    simp [OMA.P_mo_211274.nonlinMap, Matrix.transpose, Matrix.one_apply] at h00 h11
    norm_num at h00 h11
    have hEq : (3 : ℂ) = 1 := by rw [h00, ← h11]
    norm_num at hEq
