import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2.H1 := by
  intro P D
  apply (Set.finite_Iic (((P + 1) ^ D) ^ (P + 1))).subset
  rintro a ⟨ha, hD, hP⟩
  have supportBound : a.primeFactors ⊆ Finset.range (P + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hP p hp))
  have cardBound := Finset.card_le_card supportBound
  simp only [Finset.card_range] at cardBound
  change a ≤ _
  calc
    a = ∏ p ∈ a.primeFactors, p ^ a.factorization p :=
      Nat.prod_primeFactors_pow_factorization ha.ne'
    _ ≤ ∏ _p ∈ a.primeFactors, (P + 1) ^ D := by
      apply Finset.prod_le_prod'
      intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      have sub : (p ^ a.factorization p).divisors ⊆ a.divisors :=
        Nat.divisors_subset_of_dvd ha.ne' (Nat.ordProj_dvd a p)
      have count := (Finset.card_le_card sub).trans hD
      simp only [Nat.divisors_prime_pow prime, Finset.card_map, Finset.card_range] at count
      exact (Nat.pow_le_pow_left (by have := hP p hp; omega) _).trans
        (Nat.pow_le_pow_right (by omega : 0 < P + 1) (by omega))
    _ = ((P + 1) ^ D) ^ a.primeFactors.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) cardBound
