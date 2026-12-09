import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3.H3 := by
  intro F
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hF : m + Finsupp.single 1 1 ∈ F.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    apply hm
    rw [h0, zero_mul]
  have hle : (m.sum fun _ e => e) ≤ (m + Finsupp.single 1 1).sum fun _ e => e := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_right _ _
  exact hle.trans (MvPolynomial.le_totalDegree hF)
