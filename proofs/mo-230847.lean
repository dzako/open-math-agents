import OMAStatements.S_mo_230847

open OMA.S_mo_230847

theorem OMA.solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have hd : (Q z w).det = ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) := by
    rw [Q, Matrix.det_fin_two_of, mul_neg, sub_neg_eq_add,
      Complex.mul_conj z, Complex.mul_conj w, Complex.ofReal_add]
  refine ⟨hd, ?_⟩
  intro h
  have hpos : 0 < Complex.normSq z + Complex.normSq w := by
    rcases h with hz | hw
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hz) (Complex.normSq_nonneg w)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (Complex.normSq_pos.mpr hw)
  rw [hd]
  exact_mod_cast hpos.ne'
