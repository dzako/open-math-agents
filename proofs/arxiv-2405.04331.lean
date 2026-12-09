import OMAStatements.S_arxiv_2405_04331
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04331.main := by
  intro Y hY
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Matrix.trace_fin_two] at hY
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_arxiv_2405_04331.J, OMA.S_arxiv_2405_04331.rotTwo,
      OMA.S_arxiv_2405_04331.rotFour, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.trace_fin_two, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> simp only [h3] <;> linarith
