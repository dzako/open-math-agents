import OMAStatements.S_mo_342379

theorem OMA.solution : type_of% @OMA.S_mo_342379.main := by
  intro ε a b c d h0 h1 hac had hbc hbd
  have q := mul_le_mul had hbc (abs_nonneg _) h0
  rw [← abs_mul] at q
  have q2 := le_abs_self (a*d*(b*c))
  rw [abs_le] at hac hbd
  obtain ⟨hac1, hac2⟩ := hac
  obtain ⟨hbd1, hbd2⟩ := hbd
  have p1 : (1-ε)*(1-ε) ≤ (a*c)*(b*d) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith
