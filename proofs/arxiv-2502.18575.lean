import OMAStatements.S_arxiv_2502_18575
import Mathlib

open OMA.S_arxiv_2502_18575 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_18575.main := by
  intro s q H₂ H₃
  have h1 : (1 + q) ≠ 0 := by positivity
  have h2 : (1 + q + q^2) ≠ 0 := by positivity
  constructor
  · rw [div_eq_iff h1]
    simp [H₂, q, Matrix.trace, Fin.sum_univ_succ, pow_three, Matrix.mul_apply, fundamentalGenerator, Matrix.diagonal]
    ring
  · rw [div_eq_iff h2]
    simp [H₃, q, Matrix.trace, Fin.sum_univ_succ, pow_three, Matrix.mul_apply, adjointGenerator, Matrix.diagonal]
    ring
