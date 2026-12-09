import OMAStatements.S_mo_110960

theorem OMA.solution : type_of% @OMA.S_mo_110960.main := by
  intro F G δ h a b c d
  have h1 := h b d
  have h2 := h a d
  have h3 := h b c
  have h4 := h a c
  rw [abs_le] at h1 h2 h3 h4
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
