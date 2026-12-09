import OMAStatements.S_mo_145331

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_145331.main := by
  intro H _ _ D E C spans u f represents
  suffices h : ∀ v : D, E u v = ⟪f, (v : H)⟫_ℝ from ⟨⟨f, h⟩, h⟩
  intro v
  obtain ⟨p, q, hp, hq, rfl⟩ := spans v
  rw [map_sub, represents p hp, represents q hq, Submodule.coe_sub, inner_sub_right]
