import OMAStatements.S_mo_150708

theorem OMA.solution : type_of% @OMA.S_mo_150708.main := by
  refine ⟨fun z => ?_, fun x => ?_⟩
  · have h1 : deriv (fun w : ℂ => w ^ 4) = fun w => 4 * w ^ 3 := by
      ext w
      simp
    rw [h1]
    simp
    ring
  · rw [Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow]
