import OMAReductions.R_oeis_a090530_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a090530_R1_H2_R1.H1 := by
  intro p hn hN hp
  exact OMA.R_oeis_a090530_R1_H2_R1.H1_holds p hn hN hp
