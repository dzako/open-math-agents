import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R3.H1 := by
  intro n hn
  have h : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  exact ⟨h, Nat.le_of_dvd hn h⟩
