import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2

/-! In this branch the window restricts `z` to 31734 or 31735, ruling out residue 2 modulo 3. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2.H2 := by
  have impossible {q z : ℕ} (hz : 31734 ≤ z) (hq : q < 126943)
      (heq : q + 1 = 4 * z) (hmod : z % 3 = 2) : False := by
    have hcases : z = 31734 ∨ z = 31735 := by omega
    rcases hcases with rfl | rfl <;> norm_num at hmod
  intro z hz
  refine ⟨0, ?_⟩
  intros
  rename_i q hwindow _ _ _ heq hmod
  exact (impossible hz hwindow.2 heq hmod).elim
