import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1.H2 := by
  intro u v hv h
  rcases le_or_gt u v with hle | hlt
  · have := Nat.pow_le_pow_left hle 3
    omega
  · have h1 : (v + 1) ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left hlt 3
    have h2 : (v + 1) ^ 3 = v ^ 3 + 3 * v ^ 2 + 3 * v + 1 := by ring
    omega
