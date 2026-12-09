import OMAStatements.S_mo_198156

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  refine ⟨fun p q h => ?_, fun x y hxy => ⟨by rw [neg_sq]; exact hxy, ?_⟩⟩
  · simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · constructor
    · intro h
      have hy : y = 0 := by linarith
      subst hy
      refine ⟨?_, rfl⟩
      have h2 : (x-1)*(x+1) = 0 := by linear_combination hxy
      rcases mul_eq_zero.mp h2 with h3 | h3
      · left; linarith
      · right; linarith
    · rintro ⟨_, rfl⟩
      simp
