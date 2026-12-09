import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R3

-- A prime that does not divide m has p-adic valuation zero (Mathlib padicValNat.eq_zero_iff).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R3_H3_R3.H3 := by
  intro p m _hp h
  exact (padicValNat.eq_zero_iff (n := m)).2 (Or.inr (Or.inr h))
