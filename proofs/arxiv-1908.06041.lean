import OMAStatements.S_arxiv_1908_06041

open scoped Matrix
open Complex

private lemma mem_spectrum_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) (α : ℂ) :
    α ∈ spectrum ℂ M ↔ (α - M 0 0) * (α - M 1 1) - M 0 1 * M 1 0 = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hmat : algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) α - M =
      !![α - M 0 0, - M 0 1; - M 1 0, α - M 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]
  have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) α - M).det =
      (α - M 0 0) * (α - M 1 1) - M 0 1 * M 1 0 := by
    rw [hmat, Matrix.det_fin_two]
    change (α - M 0 0) * (α - M 1 1) - (-M 0 1) * (-M 1 0) =
      (α - M 0 0) * (α - M 1 1) - M 0 1 * M 1 0
    ring
  rw [hdet]

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_06041.main := by
  intro a ha k h α
  let z : ℂ := 2 * (a : ℂ) * k
  let d : ℂ := k * (-Complex.cot z)
  let b : ℂ := k * (Complex.sin z)⁻¹
  have hM : OMA.S_arxiv_1908_06041.intervalDtN a k = !![d, b; b, d] := by
    simp [OMA.S_arxiv_1908_06041.intervalDtN, d, b, z]
  have hspec : α ∈ spectrum ℂ (OMA.S_arxiv_1908_06041.intervalDtN a k) ↔
      (α - d)^2 - b^2 = 0 := by
    rw [hM, mem_spectrum_fin_two]
    change (α - d) * (α - d) - b * b = 0 ↔ (α - d)^2 - b^2 = 0
    have h1 : (α - d) * (α - d) - b * b = (α - d)^2 - b^2 := by ring
    simpa [h1]
  rw [hspec]
  have hdet : (α - d)^2 - b^2 = (α - (d + b)) * (α - (d - b)) := by ring
  rw [hdet, mul_eq_zero]
  constructor
  · intro h
    rcases h with h | h
    · left
      have hα : α = d + b := sub_eq_zero.mp h
      rw [hα]
      simp [d, b, z]
      ring
    · right
      have hα : α = d - b := sub_eq_zero.mp h
      rw [hα]
      simp [d, b, z]
      ring
  · intro h
    rcases h with h | h
    · left
      rw [h]
      simp [d, b, z]
      ring
    · right
      rw [h]
      simp [d, b, z]
      ring
