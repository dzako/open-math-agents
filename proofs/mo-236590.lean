import OMAStatements.S_mo_236590

theorem OMA.solution : type_of% @OMA.S_mo_236590.main := by
  intro K _ c₀ c₁ c₂ c₃ u v hu
  have key : (v / u ^ 2) ^ 2 - (1 / u) * (c₀ + c₁ / u + c₂ / u ^ 2 + c₃ / u ^ 3) =
      (v ^ 2 - (c₀ * u ^ 3 + c₁ * u ^ 2 + c₂ * u + c₃)) / u ^ 4 := by
    field_simp
  rw [← sub_eq_zero, key, div_eq_zero_iff, sub_eq_zero]
  simp [hu]
