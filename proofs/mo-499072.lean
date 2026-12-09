import OMAStatements.S_mo_499072
import Mathlib

namespace OMA.Aux499072

open Matrix

variable {R : Type} [CommRing R]

theorem sq_A (q : R) :
    (!![0, q; 1, 0] : Matrix (Fin 2) (Fin 2) R) * !![0, q; 1, 0] = q • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem blk (q : R) (A B C : Matrix (Fin 2) (Fin 2) R) (hA : A * A = q • 1)
    (hBC : A * C + B * A = 0) :
    Matrix.fromBlocks A B 0 A * Matrix.fromBlocks A C 0 A =
      q • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := by
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
  simp [hA, hBC]

theorem pow4 (q : R) (A B : Matrix (Fin 2) (Fin 2) R) (hA : A * A = q • 1) :
    ∃ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R, (Matrix.fromBlocks A B 0 A) ^ 4 = q • M := by
  refine ⟨Matrix.fromBlocks (q • 1) ((A * B + B * A) + (A * B + B * A)) 0 (q • 1), ?_⟩
  have h2 : (Matrix.fromBlocks A B 0 A) ^ 2 =
      Matrix.fromBlocks (q • 1) (A * B + B * A) 0 (q • 1) := by
    rw [pow_two, Matrix.fromBlocks_multiply]
    simp [hA]
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, pow_two, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_smul]
  simp [smul_add]

theorem dvd_of_eq_smul (q : R) (F M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)
    (h : F = q • M) (i j : Fin 2 ⊕ Fin 2) : q ∣ F i j := by
  rw [h]
  exact ⟨M i j, by simp⟩

theorem noconj (q : R) (A : Matrix (Fin 2) (Fin 2) R) (hA : A * A = q • 1)
    (h2 : (2 : R) ≠ 0) (hA10 : A 1 0 = 1) :
    ¬ ∃ U : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)ˣ,
      (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) * Matrix.fromBlocks A 0 0 A =
        Matrix.fromBlocks A 1 0 A * (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := by
  rintro ⟨U, hU⟩
  have h0 : Matrix.fromBlocks A 0 0 A * Matrix.fromBlocks A 0 0 A =
      q • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := blk q A 0 0 hA (by simp)
  have h1 : Matrix.fromBlocks A 1 0 A * Matrix.fromBlocks A 1 0 A =
      Matrix.fromBlocks (q • 1) (A + A) 0 (q • 1) := by
    rw [Matrix.fromBlocks_multiply]
    simp [hA]
  have h3 : (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) *
      (Matrix.fromBlocks A 0 0 A * Matrix.fromBlocks A 0 0 A) =
      (Matrix.fromBlocks A 1 0 A * Matrix.fromBlocks A 1 0 A) *
        (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := by
    rw [← mul_assoc, hU, mul_assoc, hU, mul_assoc]
  rw [h0, h1] at h3
  have h4 : Matrix.fromBlocks (q • 1) (A + A) 0 (q • 1) =
      q • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := by
    calc Matrix.fromBlocks (q • 1) (A + A) 0 (q • 1)
        = Matrix.fromBlocks (q • 1) (A + A) 0 (q • 1) *
            (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) *
            ((U⁻¹ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)ˣ) :
              Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := by
          rw [Units.mul_inv_cancel_right]
      _ = (U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) *
            (q • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)) *
            ((U⁻¹ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)ˣ) :
              Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := by
          rw [← h3]
      _ = q • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := by
          rw [mul_smul_comm, mul_one, smul_mul_assoc, Units.mul_inv]
  have h5 := congrFun (congrFun h4 (Sum.inl 1)) (Sum.inr 0)
  have h6 : (1 : R) + 1 = 0 := by simpa [hA10] using h5
  exact h2 (by linear_combination h6)

end OMA.Aux499072

theorem OMA.solution : type_of% @OMA.S_mo_499072.main := by
  intro p _
  have hA := OMA.Aux499072.sq_A (p : ℤ_[p])
  refine ⟨?_, ?_⟩
  · intro n F F' U h
    have h' : F' = (U : Matrix (Fin n) (Fin n) ℤ_[p]) * F *
        ((U⁻¹ : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ) : Matrix (Fin n) (Fin n) ℤ_[p]) := by
      rw [h, Units.mul_inv_cancel_right]
    rw [h', Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  · intro A F₀ F₁ V₁
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨OMA.Aux499072.blk _ _ _ _ hA (by simp), OMA.Aux499072.blk _ _ _ _ hA (by simp),
        4, fun i j => ?_⟩
      obtain ⟨M, hM⟩ := OMA.Aux499072.pow4 (p : ℤ_[p]) A 0 hA
      exact ⟨OMA.Aux499072.dvd_of_eq_smul _ _ M hM i j, OMA.Aux499072.dvd_of_eq_smul _ _ M hM i j⟩
    · refine ⟨OMA.Aux499072.blk _ _ _ _ hA (by simp), OMA.Aux499072.blk _ _ _ _ hA (by simp),
        4, fun i j => ?_⟩
      obtain ⟨M, hM⟩ := OMA.Aux499072.pow4 (p : ℤ_[p]) A 1 hA
      obtain ⟨M', hM'⟩ := OMA.Aux499072.pow4 (p : ℤ_[p]) A (-1) hA
      exact ⟨OMA.Aux499072.dvd_of_eq_smul _ _ M hM i j,
        OMA.Aux499072.dvd_of_eq_smul _ _ M' hM' i j⟩
    · show (Matrix.fromBlocks A 0 0 A).charpoly = (Matrix.fromBlocks A 1 0 A).charpoly
      rw [Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_fromBlocks_zero₂₁]
    · exact OMA.Aux499072.noconj (p : ℤ_[p]) A hA two_ne_zero rfl
