import OMAStatements.S_arxiv_2210_09051
import Mathlib

open OMA.S_arxiv_2210_09051 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09051.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro A ⟨h0, h1, hd⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [twist, corner, h0]
    · simp [twist, corner, h1]; norm_num
    · rw [Matrix.det_fin_two] at hd ⊢
      simp [twist, corner, h0, h1] at hd ⊢
      linear_combination hd
  · rintro A ⟨h0, h1, hd⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [untwist, corner, h0]
    · simp [untwist, corner, h1]; norm_num
    · rw [Matrix.det_fin_two] at hd ⊢
      simp [untwist, corner, h0, h1] at hd ⊢
      linear_combination hd
  · intro A _
    simp [twist, untwist]
  · intro A _
    simp [twist, untwist]
  · rintro b x ⟨h0, _, _⟩
    have h0' : 1 + b * x = 0 := by
      simpa [upper, lower, Matrix.mul_apply, Fin.sum_univ_two] using h0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [twist, corner, upper, lower, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      first
        | ring1
        | linear_combination h0'
        | linear_combination (-b) * h0'
        | linear_combination (-1 : ℂ) * h0'
        | linear_combination b * h0'
