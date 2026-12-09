import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H3_R2.H1 := by
  intro W1 W2 W3 h12 h13 h23
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint h12]
  exact Finset.disjoint_union_left.mpr ⟨h13, h23⟩
