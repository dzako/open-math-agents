import OMAStatements.S_mo_421235

open OMA.S_mo_421235

theorem OMA.solution : type_of% @OMA.S_mo_421235.main := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_succ, sample]
  · norm_num [Fin.sum_univ_succ, sample]
  · intro n w
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hmean : (∑ _i : Fin (n + 1), (sample w)^2) / ((n : ℝ) + 1) = (sample w)^2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [hmean]
    fin_cases w <;> norm_num [sample]
