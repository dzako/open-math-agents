import OMAStatements.S_arxiv_1907_01594

open OMA.S_arxiv_1907_01594

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_01594.main := by
  intro t row ht hrow
  constructor
  · ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, basisOperator, Matrix.add_apply,
      Matrix.kronecker_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.zero_apply]
    fin_cases i <;> fin_cases j <;>
      simp [e0, e1, e2, e3, ht] <;> ring
  · ext ⟨i, j⟩
    simp only [Matrix.vecMul, dotProduct, basisOperator, Matrix.add_apply,
      Matrix.kronecker_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.zero_apply]
    fin_cases i <;> fin_cases j <;>
      simp [e0, e1, e2, e3, hrow] <;> ring
