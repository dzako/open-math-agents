import OMAReductions.R_arxiv_1812_05930_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_1812_05930_R1_H2_R1.H2 := by
  intro n G _ a b adj
  exact OMA.R_arxiv_1812_05930_R1.incident_card_succ G adj
