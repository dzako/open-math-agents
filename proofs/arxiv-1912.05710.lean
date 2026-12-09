import OMAStatements.S_arxiv_1912_05710
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05710.main := by
  intro n A B d hd hAs hBs
  have hDA : Matrix.diagonal d * A.transpose = A * Matrix.diagonal d := by
    calc
      Matrix.diagonal d * A.transpose
          = (Matrix.diagonal d).transpose * A.transpose := by rw [Matrix.diagonal_transpose]
      _ = (A * Matrix.diagonal d).transpose := by rw [Matrix.transpose_mul]
      _ = A * Matrix.diagonal d := hAs.eq
  have hDB : Matrix.diagonal d * B.transpose = B * Matrix.diagonal d := by
    calc
      Matrix.diagonal d * B.transpose
          = (Matrix.diagonal d).transpose * B.transpose := by rw [Matrix.diagonal_transpose]
      _ = (B * Matrix.diagonal d).transpose := by rw [Matrix.transpose_mul]
      _ = B * Matrix.diagonal d := hBs.eq
  have hnorm_one : ∀ M : Matrix (Fin n) (Fin n) ℚ,
      OMA.S_arxiv_1912_05710.normalized M 1 = M := by
    intro M
    unfold OMA.S_arxiv_1912_05710.normalized OMA.S_arxiv_1912_05710.interior
    norm_num
  have hnorm_eq : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (z : ℚ),
      OMA.S_arxiv_1912_05710.normalized M z = (z + z⁻¹ - 2) • (1 : Matrix (Fin n) (Fin n) ℚ) + M := by
    intro M z
    unfold OMA.S_arxiv_1912_05710.normalized OMA.S_arxiv_1912_05710.interior
    ext i j
    simp [sub_smul]
    ring
  constructor
  · rintro ⟨hnorm, hdisj⟩
    refine ⟨?_, hdisj⟩
    have h1 := hnorm 1 one_ne_zero
    rw [hnorm_one A, hnorm_one B] at h1
    have hABD : A * B * Matrix.diagonal d = B * A * Matrix.diagonal d := by
      calc
        A * B * Matrix.diagonal d = A * (B * Matrix.diagonal d) := by rw [Matrix.mul_assoc]
        _ = A * (Matrix.diagonal d * B.transpose) := by rw [hDB]
        _ = A * Matrix.diagonal d * B.transpose := by rw [Matrix.mul_assoc]
        _ = B * Matrix.diagonal d * A.transpose := h1
        _ = B * (Matrix.diagonal d * A.transpose) := by rw [Matrix.mul_assoc]
        _ = B * (A * Matrix.diagonal d) := by rw [hDA]
        _ = B * A * Matrix.diagonal d := by rw [Matrix.mul_assoc]
    ext i j
    have hij := congr_fun (congr_fun hABD i) j
    simp only [Matrix.mul_diagonal] at hij
    exact mul_right_cancel₀ (hd j).ne' hij
  · rintro ⟨hcomm, hdisj⟩
    refine ⟨?_, hdisj⟩
    intro z _
    rw [hnorm_eq A z, hnorm_eq B z]
    set c : ℚ := z + z⁻¹ - 2
    have hT : ∀ M : Matrix (Fin n) (Fin n) ℚ,
        (c • (1 : Matrix (Fin n) (Fin n) ℚ) + M).transpose = c • 1 + M.transpose := by
      intro M
      simp [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
    rw [hT B, hT A]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, smul_add]
    rw [hDB, hDA]
    simp only [← Matrix.mul_assoc, hcomm, smul_add]
    abel
