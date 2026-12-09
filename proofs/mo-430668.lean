import OMAStatements.S_mo_430668

theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  constructor
  · intro a b c d ha h₁ h₂
    have hc : c = a*(b/a)^2 := by
      field_simp [ha]
      linear_combination h₁
    refine ⟨hc, ?_⟩
    rw [hc] at h₂
    field_simp [ha] at h₂ ⊢
    linear_combination h₂
  · intro a t
    exact ⟨by ring, by ring, by ring⟩
