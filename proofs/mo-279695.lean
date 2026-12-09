import OMAStatements.S_mo_279695

theorem OMA.solution : type_of% @OMA.S_mo_279695.main := by
  intro x y P Q h1 h2 c
  simp only [c]
  field_simp
  ring
