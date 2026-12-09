import OMAStatements.S_mo_272626

theorem OMA.solution : type_of% @OMA.S_mo_272626.main := by
  refine ⟨fun V _ H e => Set.ext fun v => Iff.rfl, ?_⟩
  refine ⟨{{0, 1, 2}}, {{0, 1}, {1, 2}, {0, 2}}, by decide, ?_⟩
  ext a b
  simp only [OMA.S_mo_272626.twoSection]
  revert a b
  decide
