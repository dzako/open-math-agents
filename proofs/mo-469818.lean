import OMAStatements.S_mo_469818
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_469818.main := by
  constructor
  · intro n hn P hP U₁ hU₁ U₂ hU₂ h
    have h1 : U₁.conjTranspose * P * U₁ = -(U₂.conjTranspose * P * U₂) :=
      eq_neg_of_add_eq_zero_left h
    have hdet := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_neg, Matrix.det_mul, Matrix.det_mul,
      Fintype.card_fin, hn.neg_one_pow] at hdet
    have d1 : U₁.conjTranspose.det * U₁.det = 1 := by
      rw [← Matrix.det_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU₁,
        Matrix.det_one]
    have d2 : U₂.conjTranspose.det * U₂.det = 1 := by
      rw [← Matrix.det_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU₂,
        Matrix.det_one]
    have h2 : P.det = -P.det := by
      linear_combination hdet - P.det * d1 - P.det * d2
    apply hP
    linear_combination (1 / 2 : ℂ) * h2
  · intro U₁ hU₁ U₂ hU₂ h
    obtain ⟨X, hXdef⟩ : ∃ X : Matrix (Fin 2) (Fin 2) ℂ, X = !![0, 1; 1, 0] := ⟨_, rfl⟩
    obtain ⟨Z, hZdef⟩ : ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, Z = !![1, 0; 0, -1] := ⟨_, rfl⟩
    obtain ⟨W, hWdef⟩ : ∃ W : Matrix (Fin 2) (Fin 2) ℂ, W = !![0, -1; 1, 0] := ⟨_, rfl⟩
    have hW3 : W = X * Z := by
      rw [hWdef, hXdef, hZdef]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hX := h X (by rw [hXdef]; exact Set.mem_insert _ _)
    have hZ := h Z (by rw [hZdef]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hW := h W (by rw [hWdef]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have hU1 : U₁ * U₁.conjTranspose = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU₁
    have hU2 : U₂ * U₂.conjTranspose = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU₂
    have m1 : U₁.conjTranspose * (X * Z) * U₁ =
        (U₁.conjTranspose * X * U₁) * (U₁.conjTranspose * Z * U₁) := by
      calc U₁.conjTranspose * (X * Z) * U₁
          = U₁.conjTranspose * X * 1 * Z * U₁ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U₁.conjTranspose * X * (U₁ * U₁.conjTranspose) * Z * U₁ := by rw [hU1]
        _ = (U₁.conjTranspose * X * U₁) * (U₁.conjTranspose * Z * U₁) := by
          simp only [Matrix.mul_assoc]
    have m2 : U₂.conjTranspose * (X * Z) * U₂ =
        (U₂.conjTranspose * X * U₂) * (U₂.conjTranspose * Z * U₂) := by
      calc U₂.conjTranspose * (X * Z) * U₂
          = U₂.conjTranspose * X * 1 * Z * U₂ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = U₂.conjTranspose * X * (U₂ * U₂.conjTranspose) * Z * U₂ := by rw [hU2]
        _ = (U₂.conjTranspose * X * U₂) * (U₂.conjTranspose * Z * U₂) := by
          simp only [Matrix.mul_assoc]
    have a1 : U₁.conjTranspose * X * U₁ = -(U₂.conjTranspose * X * U₂) :=
      eq_neg_of_add_eq_zero_left hX
    have a2 : U₁.conjTranspose * Z * U₁ = -(U₂.conjTranspose * Z * U₂) :=
      eq_neg_of_add_eq_zero_left hZ
    rw [hW3, m1, a1, a2, neg_mul_neg, ← m2] at hW
    have hbd : U₂.conjTranspose * (X * Z) * U₂ = 0 := by
      have h2 : (2 : ℂ) • (U₂.conjTranspose * (X * Z) * U₂) = 0 := by
        rw [two_smul]; exact hW
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hXZ : X * Z = 0 := by
      calc X * Z = 1 * (X * Z) * 1 := by simp
        _ = (U₂ * U₂.conjTranspose) * (X * Z) * (U₂ * U₂.conjTranspose) := by rw [hU2]
        _ = U₂ * (U₂.conjTranspose * (X * Z) * U₂) * U₂.conjTranspose := by
          simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hbd]; simp
    rw [← hW3, hWdef] at hXZ
    have h10 := congrFun (congrFun hXZ 1) 0
    simp at h10
