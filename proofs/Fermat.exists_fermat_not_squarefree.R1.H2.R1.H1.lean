import OMAReductions.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1

theorem OMA.solution :
    OMA.R_Fermat_exists_fermat_not_squarefree_R1_H2_R1.H1 := by
  rintro ⟨n, m, _hn, _hm, hp, hdiv, hsq⟩
  refine ⟨n, m * 2 ^ (n + 2) + 1, hp, hdiv, ?_⟩
  have hexp : m * 2 ^ (n + 2) + 1 - 1 = 2 * (m * 2 ^ (n + 1)) := by
    rw [Nat.add_sub_cancel]
    ring
  rw [hexp, mul_comm 2, pow_mul]
  have h1 : 1 ≤ 2 ^ (m * 2 ^ (n + 1)) := Nat.one_le_pow _ _ (by omega)
  have hfac : (2 ^ (m * 2 ^ (n + 1))) ^ 2 - 1 =
      (2 ^ (m * 2 ^ (n + 1)) - 1) * (2 ^ (m * 2 ^ (n + 1)) + 1) := by
    zify [h1, (by nlinarith : 1 ≤ (2 ^ (m * 2 ^ (n + 1))) ^ 2)]
    ring
  rw [hfac]
  exact dvd_mul_of_dvd_left hsq _
