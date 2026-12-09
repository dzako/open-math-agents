import OMAReductions.R_oeis_a354532_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a354532_R1_H1_R1.H1 := by
  intro k hodd h3 hk _
  obtain ⟨b, hb⟩ := hodd
  obtain ⟨a, ha⟩ := h3
  omega
