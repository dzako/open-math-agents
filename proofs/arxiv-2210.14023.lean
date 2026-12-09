import OMAStatements.S_arxiv_2210_14023
import Mathlib

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
theorem OMA.sqfacts_2210 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.PosDef) :
    star (CFC.sqrt A) = CFC.sqrt A ∧ CFC.sqrt A * CFC.sqrt A = A ∧
      CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 ∧ (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A h0
  have hu : IsUnit (CFC.sqrt A) := by
    have := hA.isUnit
    rw [← hsq] at this
    exact isUnit_of_mul_isUnit_left this
  have hd : IsUnit (CFC.sqrt A).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  exact ⟨(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq, hsq,
    Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd⟩

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14023.main := by
  intro ι _ _ A B hA hB
  obtain ⟨hPs, hPP, hPPi, hPiP⟩ := OMA.sqfacts_2210 A hA
  obtain ⟨hQs, hQQ, hQQi, hQiQ⟩ := OMA.sqfacts_2210 B hB
  set P := CFC.sqrt A with hP
  set Q := CFC.sqrt B with hQ
  have hPis : star P⁻¹ = P⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv, ← Matrix.star_eq_conjTranspose, hPs]
  have hQis : star Q⁻¹ = Q⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv, ← Matrix.star_eq_conjTranspose, hQs]
  have hB0 : (0 : Matrix ι ι ℂ) ≤ B := Matrix.nonneg_iff_posSemidef.mpr hB.posSemidef
  have hC0 : (0 : Matrix ι ι ℂ) ≤ P⁻¹ * B * P⁻¹ := by
    have := star_left_conjugate_nonneg hB0 P⁻¹
    rwa [hPis] at this
  set M := CFC.sqrt (P⁻¹ * B * P⁻¹) with hMdef
  have hMM : M * M = P⁻¹ * B * P⁻¹ := CFC.sqrt_mul_sqrt_self _ hC0
  have hMs : star M = M := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hM' : ∀ X, M * (M * X) = P⁻¹ * (B * (P⁻¹ * X)) := by
    intro X; rw [← mul_assoc, hMM]; simp only [mul_assoc]
  have hPPi' : ∀ X, P * (P⁻¹ * X) = X := by intro X; rw [← mul_assoc, hPPi, one_mul]
  have hPiP' : ∀ X, P⁻¹ * (P * X) = X := by intro X; rw [← mul_assoc, hPiP, one_mul]
  have hQiQ' : ∀ X, Q⁻¹ * (Q * X) = X := by intro X; rw [← mul_assoc, hQiQ, one_mul]
  have hB' : ∀ X, B * X = Q * (Q * X) := by intro X; rw [← mul_assoc, hQQ]
  refine ⟨M * P * Q⁻¹, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    rw [star_mul, star_mul, hQis, hPs, hMs]
    simp only [mul_assoc, hM', hPPi', hB', hPiP', hQiQ', hQQi]
  · show P * M * P = P * (M * P * Q⁻¹) * Q
    simp only [mul_assoc, hQiQ, mul_one]
