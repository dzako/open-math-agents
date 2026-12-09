import OMAStatements.S_mo_429175

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  have hw (u v : ℤ) (h : u * A 0 0 - v * B 0 0 = 0) :
      ∃ x : Fin 3 → ℚ, x ≠ 0 ∧ (∑ i : Fin 3, ∑ j : Fin 3, x i * ((u : ℚ) * (A i j : ℚ) - (v : ℚ) * (B i j : ℚ)) * x j) = 0 := by
    refine ⟨![1,0,0], ?_, ?_⟩
    · intro he
      have hh := congrFun he 0
      norm_num at hh
    · simp [Fin.sum_univ_three]
      exact_mod_cast h
  by_cases h : A 0 0 = 0 ∧ B 0 0 = 0
  · exact ⟨1,0,Or.inl one_ne_zero,hw 1 0 (by simp [h.1])⟩
  · have hn : B 0 0 ≠ 0 ∨ A 0 0 ≠ 0 := by tauto
    exact ⟨B 0 0,A 0 0,hn,hw _ _ (by ring)⟩
