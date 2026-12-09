import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R2.H1 := by
  classical
  intro W1 W2 W3 h12 h13 h23
  have h : Disjoint (W1 ∪ W2) W3 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
  rw [Finset.card_union_of_disjoint h, Finset.card_union_of_disjoint h12]
