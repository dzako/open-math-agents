import OMAReductions.R_OeisA261307_conjecture_R1_H1_R3

theorem OMA.solution : OMA.R_OeisA261307_conjecture_R1_H1_R3.H2 := by
  intro m hm3 _ hmuf
  have hPpos : 0 < 7*m + 6 + 7*(OeisA261307.a m) := by omega
  have hlt : Nat.minFac (7*m + 6 + 7*(OeisA261307.a m)) < 7*m + 6 + 7*(OeisA261307.a m) :=
    lt_of_le_of_lt hmuf (by omega)
  have hnp : ¬ (7*m + 6 + 7*(OeisA261307.a m)).Prime := by
    intro hp
    rw [hp.minFac_eq] at hlt
    omega
  exact Nat.le_sqrt'.2 (Nat.minFac_sq_le_self hPpos hnp)
