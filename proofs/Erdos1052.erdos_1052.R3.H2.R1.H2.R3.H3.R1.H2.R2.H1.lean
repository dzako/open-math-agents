import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R2
import Mathlib

-- READY step Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R2.H1 | PR 96484 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R2.H1 :=
by
  intro p e
  rw [Nat.coprime_add_self_left]
  exact Nat.coprime_one_left _
