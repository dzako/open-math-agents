import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1
import Mathlib

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R1_H1_R1.H2 := by
  intro n F _ u v
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp
