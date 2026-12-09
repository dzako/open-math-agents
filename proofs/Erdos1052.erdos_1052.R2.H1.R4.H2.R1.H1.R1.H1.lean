import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H1.R1.H1

For any `q ≥ 2` and odd `e ≥ 3` with `(1 + q ^ e) / (1 + q) ≤ K`, we have
`1 + q ^ e ≤ (1 + q) * (K + 1) - 1`, hence `q ^ e ≤ (1 + q) * K + q`. Also
`q ^ 2 - q + 1 = (1 + q ^ 3) / (1 + q) ≤ (1 + q ^ e) / (1 + q) ≤ K`, so `q ≤ K + 1`.
Therefore `T ⊆ Finset.Icc 2 (K + 1)` and each factor `q ^ e q ≤ (K + 2) * (K + 1)`,
bounding the product by `((K + 2) * (K + 1)) ^ (K + 1)`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1.H1 := by
  intro K
  refine ⟨((K + 2) * (K + 1)) ^ (K + 1), fun T e hT => ?_⟩
  have hq_bound : ∀ q ∈ T, q ≤ K + 1 ∧ q ^ e q ≤ (K + 2) * (K + 1) := by
    intro q hq
    obtain ⟨hq2, he3, _, hdiv⟩ := hT q hq
    have hmul : 1 + q ^ e q < (K + 1) * (1 + q) := by
      have hlt : (1 + q ^ e q) / (1 + q) < K + 1 := by omega
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 1 + q)).mp hlt
    have hq3_le : q ^ 3 ≤ q ^ e q := Nat.pow_le_pow_right (by omega) he3
    have hq3_div : q * (q - 1) + 1 ≤ (1 + q ^ 3) / (1 + q) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 1 + q)]
      zify [show 1 ≤ q by omega]
      nlinarith
    have hq_le_K : q ≤ K + 1 := by
      have h1 : (1 + q ^ 3) / (1 + q) ≤ (1 + q ^ e q) / (1 + q) :=
        Nat.div_le_div_right (by omega)
      have h2 : q * (q - 1) + 1 ≤ K := by omega
      have h3 : q ≤ q * (q - 1) + 1 := by
        have hq1 : 1 ≤ q - 1 := by omega
        nlinarith
      omega
    have hpow_le : q ^ e q ≤ (K + 2) * (K + 1) := by
      have : (K + 1) * (1 + q) ≤ (K + 1) * (K + 2) := Nat.mul_le_mul_left _ (by omega)
      nlinarith
    exact ⟨hq_le_K, hpow_le⟩
  have hsub : T ⊆ Finset.Icc 2 (K + 1) := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨(hT q hq).1, (hq_bound q hq).1⟩
  calc ∏ q ∈ T, q ^ e q
      ≤ ∏ _q ∈ T, ((K + 2) * (K + 1)) :=
        Finset.prod_le_prod' fun q hq => (hq_bound q hq).2
    _ = ((K + 2) * (K + 1)) ^ T.card := by rw [Finset.prod_const]
    _ ≤ ((K + 2) * (K + 1)) ^ (K + 1) := by
        apply Nat.pow_le_pow_right (by nlinarith)
        calc T.card ≤ (Finset.Icc 2 (K + 1)).card := Finset.card_le_card hsub
          _ ≤ K + 1 := by rw [Nat.card_Icc]; omega
