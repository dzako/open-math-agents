import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H2_R2.H3 := by
  intro h1 h2 h3 s1 t e1 e2
  linarith [e1, e2]
