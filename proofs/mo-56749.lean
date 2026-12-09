import OMAStatements.S_mo_56749

theorem OMA.solution : type_of% @OMA.S_mo_56749.main := by
  intro m n t
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩; omega
  · intro ht
    by_cases h : t ≤ m
    · exact ⟨t, 0, h, Nat.zero_le n, by omega⟩
    · exact ⟨m, t - m, le_rfl, by omega, by omega⟩
