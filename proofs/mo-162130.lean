import OMAStatements.S_mo_162130
import Mathlib

namespace MO162130

open Matrix

section Algebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real spectral theorem for a positive definite matrix, in transpose form. -/
theorem spectral_pd (M : Matrix n n ℝ) (hM : M.PosDef) :
    ∃ (U : Matrix n n ℝ) (d : n → ℝ), U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ i, 0 < d i) ∧
      M = U * diagonal d * Uᵀ := by
  have hU := hM.1.eigenvectorUnitary.2
  have h1 : (hM.1.eigenvectorUnitary : Matrix n n ℝ) *
      (hM.1.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
    have h := mem_unitaryGroup_iff.1 hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have h2 : (hM.1.eigenvectorUnitary : Matrix n n ℝ)ᵀ *
      (hM.1.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
    have h := mem_unitaryGroup_iff'.1 hU
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  refine ⟨_, hM.1.eigenvalues, h1, h2, hM.eigenvalues_pos, ?_⟩
  have h3 := hM.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at h3
  simpa [RCLike.ofReal_real_eq_id] using h3

/-- A positive definite real matrix has a positive definite square root. -/
theorem exists_pd_sqrt (M : Matrix n n ℝ) (hM : M.PosDef) :
    ∃ R : Matrix n n ℝ, R.PosDef ∧ R * R = M := by
  obtain ⟨U, d, hU1, hU2, hd, rfl⟩ := spectral_pd M hM
  have hUu : IsUnit U := ⟨⟨U, Uᵀ, hU1, hU2⟩, rfl⟩
  refine ⟨U * diagonal (fun i => Real.sqrt (d i)) * Uᵀ, ?_, ?_⟩
  · have h := (hUu.posDef_star_right_conjugate_iff
      (x := diagonal (fun i => Real.sqrt (d i)))).2
      (PosDef.diagonal (fun i => Real.sqrt_pos.2 (hd i)))
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  · have hs : (fun i => Real.sqrt (d i) * Real.sqrt (d i)) = d :=
      funext fun i => Real.mul_self_sqrt (hd i).le
    calc U * diagonal (fun i => Real.sqrt (d i)) * Uᵀ *
          (U * diagonal (fun i => Real.sqrt (d i)) * Uᵀ)
        = U * (diagonal (fun i => Real.sqrt (d i)) * ((Uᵀ * U) *
            diagonal (fun i => Real.sqrt (d i)))) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * diagonal d * Uᵀ := by
          rw [hU2, Matrix.one_mul, diagonal_mul_diagonal, hs]

/-- For positive definite `A`, `B` there is a positive definite `S` with `S * B * S = A`. -/
theorem exists_pd_riccati (A B : Matrix n n ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    ∃ S : Matrix n n ℝ, S.PosDef ∧ S * B * S = A := by
  obtain ⟨Q, hQ, rfl⟩ := exists_pd_sqrt B hB
  have hQu : IsUnit Q := hQ.isUnit
  have hQt : star Q = Q := by
    rw [star_eq_conjTranspose]
    exact hQ.1.eq
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQu
  have h1 : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hdet
  have h2 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  have hM : (Q * A * Q).PosDef := by
    have h := (hQu.posDef_star_right_conjugate_iff (x := A)).2 hA
    rwa [hQt] at h
  obtain ⟨R, hR, hRR⟩ := exists_pd_sqrt _ hM
  have hQi : Q⁻¹.PosDef := hQ.inv
  have hQit : star Q⁻¹ = Q⁻¹ := by
    rw [star_eq_conjTranspose]
    exact hQi.1.eq
  refine ⟨Q⁻¹ * R * Q⁻¹, ?_, ?_⟩
  · have h := (hQi.isUnit.posDef_star_right_conjugate_iff (x := R)).2 hR
    rwa [hQit] at h
  · calc Q⁻¹ * R * Q⁻¹ * (Q * Q) * (Q⁻¹ * R * Q⁻¹)
        = Q⁻¹ * (R * ((Q⁻¹ * Q) * ((Q * Q⁻¹) * R))) * Q⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * (R * R) * Q⁻¹ := by
          rw [h1, h2, Matrix.one_mul, Matrix.one_mul]
      _ = (Q⁻¹ * Q) * A * (Q * Q⁻¹) := by
          rw [hRR]
          simp only [Matrix.mul_assoc]
      _ = A := by
          rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- A positive definite real matrix is `Oᵀ * D * O` with `O` special orthogonal and `D` a
positive diagonal matrix. -/
theorem exists_SO_diag (S : Matrix n n ℝ) (hS : S.PosDef) :
    ∃ (O : Matrix n n ℝ) (d : n → ℝ), O ∈ specialOrthogonalGroup n ℝ ∧ (∀ i, 0 < d i) ∧
      S = Oᵀ * diagonal d * O := by
  obtain ⟨U, d, hU1, hU2, hd, rfl⟩ := spectral_pd S hS
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i0⟩⟩
  · refine ⟨1, d, one_mem _, hd, ?_⟩
    ext i j
    exact isEmptyElim i
  · have hdet : U.det * U.det = 1 := by
      have h := congrArg det hU1
      rwa [det_mul, det_transpose, det_one] at h
    obtain ⟨e, he0, hene⟩ : ∃ e : n → ℝ, e i0 = U.det ∧ ∀ i, i ≠ i0 → e i = 1 :=
      ⟨Function.update (fun _ => (1 : ℝ)) i0 U.det, by simp, fun i hi => by simp [hi]⟩
    have hee : ∀ i, e i * e i = 1 := by
      intro i
      by_cases h : i = i0
      · rw [h, he0, hdet]
      · rw [hene i h, mul_one]
    have hEE : diagonal e * diagonal e = 1 := by
      rw [diagonal_mul_diagonal]
      have h : (fun i => e i * e i) = fun _ => (1 : ℝ) := funext hee
      rw [h, diagonal_one]
    have hEdet : (diagonal e).det = U.det := by
      rw [det_diagonal, ← he0]
      exact Finset.prod_eq_single i0 (fun b _ hb => hene b hb)
        (fun h => absurd (Finset.mem_univ i0) h)
    have hEDE : diagonal e * diagonal d * diagonal e = diagonal d := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      have h : (fun i => e i * d i * e i) = d := by
        funext i
        calc e i * d i * e i = (e i * e i) * d i := by ring
          _ = d i := by rw [hee i, one_mul]
      rw [h]
    refine ⟨diagonal e * Uᵀ, d, ?_, hd, ?_⟩
    · rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
      constructor
      · rw [transpose_mul, transpose_transpose, diagonal_transpose]
        calc diagonal e * Uᵀ * (U * diagonal e)
            = diagonal e * ((Uᵀ * U) * diagonal e) := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hU2, Matrix.one_mul, hEE]
      · rw [det_mul, hEdet, det_transpose, hdet]
    · rw [transpose_mul, transpose_transpose, diagonal_transpose]
      calc U * diagonal d * Uᵀ
          = U * (diagonal e * diagonal d * diagonal e) * Uᵀ := by rw [hEDE]
        _ = U * diagonal e * diagonal d * (diagonal e * Uᵀ) := by
            simp only [Matrix.mul_assoc]

end Algebra

/-- The Gram matrix of the family `aᵢ = ∑ₖ Oᵢₖ vₖ` is `O * gram v * Oᵀ`. -/
theorem inner_rot {m : ℕ} (O : Matrix (Fin m) (Fin m) ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    inner ℝ (∑ k, O i k • v k) (∑ k, O j k • v k) = (O * gram ℝ v * Oᵀ) i j := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.mul_apply, Matrix.transpose_apply, gram_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem main_aux (m : ℕ) (a' b' : Fin m → EuclideanSpace ℝ (Fin m))
    (ha : LinearIndependent ℝ a') (hb : LinearIndependent ℝ b') :
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin m) ℝ, ∀ i j : Fin m,
      InnerProductGeometry.angle (∑ k, O i k • a' k) (∑ k, O j k • a' k) =
        InnerProductGeometry.angle (∑ k, O i k • b' k) (∑ k, O j k • b' k) := by
  have hA : (gram ℝ a').PosDef := posDef_gram_of_linearIndependent ha
  have hB : (gram ℝ b').PosDef := posDef_gram_of_linearIndependent hb
  obtain ⟨S, hS, hSBS⟩ := exists_pd_riccati _ _ hA hB
  obtain ⟨O, d, hO, hd, rfl⟩ := exists_SO_diag S hS
  have hOO : O * Oᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin m) ℝ).1 (mem_specialOrthogonalGroup_iff.1 hO).1
  have key : O * gram ℝ a' * Oᵀ = diagonal d * (O * gram ℝ b' * Oᵀ) * diagonal d := by
    rw [← hSBS]
    calc O * (Oᵀ * diagonal d * O * gram ℝ b' * (Oᵀ * diagonal d * O)) * Oᵀ
        = (O * Oᵀ) * diagonal d * (O * gram ℝ b' * Oᵀ) * diagonal d * (O * Oᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal d * (O * gram ℝ b' * Oᵀ) * diagonal d := by
          rw [hOO, Matrix.one_mul, Matrix.mul_one]
  have hin : ∀ i j, inner ℝ (∑ k, O i k • a' k) (∑ k, O j k • a' k) =
      d i * d j * inner ℝ (∑ k, O i k • b' k) (∑ k, O j k • b' k) := by
    intro i j
    rw [inner_rot, inner_rot, key, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hnorm : ∀ i, ‖∑ k, O i k • a' k‖ = d i * ‖∑ k, O i k • b' k‖ := by
    intro i
    rw [norm_eq_sqrt_real_inner, hin i i, Real.sqrt_mul (mul_self_nonneg (d i)),
      Real.sqrt_mul_self (hd i).le, ← norm_eq_sqrt_real_inner]
  refine ⟨O, hO, fun i j => ?_⟩
  unfold InnerProductGeometry.angle
  rw [hin i j, hnorm i, hnorm j]
  congr 1
  rw [show d i * ‖∑ k, O i k • b' k‖ * (d j * ‖∑ k, O j k • b' k‖) =
      d i * d j * (‖∑ k, O i k • b' k‖ * ‖∑ k, O j k • b' k‖) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero (hd i).ne' (hd j).ne')

end MO162130

theorem OMA.solution : type_of% @OMA.S_mo_162130.main := by
  intro n a' b' ha hb
  exact MO162130.main_aux n a' b' ha hb
