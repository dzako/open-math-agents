import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3

/-! Residue-to-divisibility bridge: if `n % p = i` with `i < p` and `i ≤ n`, then `p ∣ n - i`. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H3 := by
  intro n p i _ _ hmod
  refine ⟨n / p, ?_⟩
  have hdiv := Nat.div_add_mod n p
  omega
