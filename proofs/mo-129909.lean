import OMAStatements.S_mo_129909

open OMA.S_mo_129909

theorem OMA.solution : type_of% @OMA.S_mo_129909.main := by
  intro R _ k m v j
  constructor
  · let coeff : Fin (k + 1) → R := fun r =>
      (-1 : R) ^ (r : ℕ) * Matrix.det (Matrix.of fun r' c' : Fin k => v (r.succAbove r') (j c'))
    have hvec : detVec v j = ∑ r : Fin (k + 1), coeff r • v r := by
      ext i
      simp only [detVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Matrix.det_succ_column_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsub : (Matrix.of fun r c => v r ((Fin.cons i j : Fin (k + 1) → Fin m) c)).submatrix
          r.succAbove Fin.succ = Matrix.of fun r' c' : Fin k => v (r.succAbove r') (j c') := by
        ext r' c'
        simp
      rw [hsub]
      simp only [coeff, Matrix.of_apply, Fin.cons_zero]
      ring
    rw [hvec]
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · intro l
    dsimp [detVec]
    exact Matrix.det_zero_of_column_eq (Fin.succ_ne_zero l).symm fun r => by
      simp
