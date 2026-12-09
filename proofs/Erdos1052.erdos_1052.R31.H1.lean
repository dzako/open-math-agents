import OMAReductions.R_Erdos1052_erdos_1052_R31

private lemma r31_pow_mod_seven (a : ℕ) : (2 ^ a) % 7 = 1 ∨ (2 ^ a) % 7 = 2 ∨ (2 ^ a) % 7 = 4 := by
  induction a with
  | zero => left; decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h <;> rw [h] <;> decide

private lemma r31_mod_seven_of_dvd (p e : ℕ) (h7 : 7 ∣ 1 + p ^ e) :
    (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) ∧ Odd e := by
  have hpe : (p ^ e) % 7 = 6 := by omega
  have hp_cases : p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨ p % 7 = 4 ∨ p % 7 = 5 ∨ p % 7 = 6 := by omega
  have hpow_mod : ∀ (b k : ℕ), (b ^ k) % 7 = ((b % 7) ^ k) % 7 := fun b k => Nat.pow_mod b k 7
  rw [hpow_mod] at hpe
  have hmod_cycle : ∀ r : ℕ, r < 7 →
      (r = 0 → (r ^ e) % 7 = 0 ∨ (r ^ e) % 7 = 1) ∧
      (r = 1 → (r ^ e) % 7 = 1) ∧
      (r = 2 → (r ^ e) % 7 = 1 ∨ (r ^ e) % 7 = 2 ∨ (r ^ e) % 7 = 4) ∧
      (r = 4 → (r ^ e) % 7 = 1 ∨ (r ^ e) % 7 = 2 ∨ (r ^ e) % 7 = 4) := by
    intro r _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; cases e <;> simp
    · rintro rfl; simp
    · rintro rfl; exact r31_pow_mod_seven e
    · rintro rfl
      have : 4 ^ e = 2 ^ (2 * e) := by rw [pow_mul]; norm_num
      rw [this]; exact r31_pow_mod_seven (2 * e)
  have hp356 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6 := by
    rcases hp_cases with h | h | h | h | h | h | h
    · have := (hmod_cycle 0 (by decide)).1 rfl; rw [h] at hpe; omega
    · have := (hmod_cycle 1 (by decide)).2.1 rfl; rw [h] at hpe; omega
    · have := (hmod_cycle 2 (by decide)).2.2.1 rfl; rw [h] at hpe; omega
    · exact Or.inl h
    · have := (hmod_cycle 4 (by decide)).2.2.2 rfl; rw [h] at hpe; omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hodd : Odd e := by
    by_contra hne
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hne
    have he2 : e = 2 * k := by omega
    rw [he2, pow_mul] at hpe
    have hsq : ∀ m : ℕ, (m ^ 2) % 7 = 0 ∨ (m ^ 2) % 7 = 1 ∨ (m ^ 2) % 7 = 2 ∨ (m ^ 2) % 7 = 4 := by
      intro m
      rw [sq, Nat.mul_mod]
      have hm : m % 7 < 7 := Nat.mod_lt m (by decide)
      interval_cases (m % 7) <;> decide
    have h2 : (((p % 7) ^ 2) ^ k) % 7 = (((p % 7) ^ 2 % 7) ^ k) % 7 := hpow_mod _ k
    rw [h2] at hpe
    rcases hsq (p % 7) with hs | hs | hs | hs
    · rw [hs] at hpe; cases k <;> simp at hpe
    · rw [hs] at hpe; simp at hpe
    · rw [hs] at hpe; have := r31_pow_mod_seven k; omega
    · rw [hs] at hpe
      have h4k : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
      rw [h4k] at hpe; have := r31_pow_mod_seven (2 * k); omega
  exact ⟨hp356, hodd⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R31.H1 := by
  intro n hn ha hfac hprod
  have hn0 : n ≠ 0 := hn.ne'
  have hnot7_2 : ¬ 7 ∣ 1 + 2 ^ n.factorization 2 := by
    intro hdiv
    have := r31_pow_mod_seven (n.factorization 2)
    omega
  have hv7 : n.factorization 7 =
      ∑ p ∈ (n.primeFactors.erase 2).erase 7, (1 + p ^ n.factorization p).factorization 7 := by
    have hprod_ne : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by positivity
    have h2n_v7 : (2 * n).factorization 7 = n.factorization 7 := by
      rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply]
      have h27 : (2 : ℕ).factorization 7 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by decide)
      omega
    have hsum_all : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 7 =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 7 := by
      rw [Nat.factorization_prod hprod_ne, Finsupp.finset_sum_apply]
    rw [hprod, h2n_v7] at hsum_all
    rw [hsum_all]
    have hzero2 : (1 + 2 ^ n.factorization 2).factorization 7 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnot7_2
    have hzero7 : (1 + 7 ^ n.factorization 7).factorization 7 = 0 := by
      by_cases h7m : 7 ∈ n.primeFactors
      · have h7pos : 1 ≤ n.factorization 7 :=
          Nat.Prime.factorization_pos_of_dvd (by decide) hn0 (Nat.dvd_of_mem_primeFactors h7m)
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdiv
        have h7p : 7 ∣ 7 ^ n.factorization 7 := dvd_pow_self 7 (by omega)
        have : 7 ∣ 1 := (Nat.dvd_add_left h7p).mp hdiv
        exact absurd this (by decide)
      · exact Nat.factorization_eq_zero_of_not_dvd (by
          rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => h7m (Nat.mem_primeFactors.mpr ⟨by decide, hd, hn0⟩))]
          decide)
    have hs1 : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 7 =
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 7 := by
      by_cases h2m : 2 ∈ n.primeFactors
      · rw [← Finset.add_sum_erase _ _ h2m, hzero2, zero_add]
      · rw [Finset.erase_eq_of_notMem h2m]
    have hs2 : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 7 =
        ∑ p ∈ (n.primeFactors.erase 2).erase 7, (1 + p ^ n.factorization p).factorization 7 := by
      by_cases h7m : 7 ∈ n.primeFactors.erase 2
      · rw [← Finset.add_sum_erase _ _ h7m, hzero7, zero_add]
      · rw [Finset.erase_eq_of_notMem h7m]
    rw [hs1, hs2]
  have hcond : ∀ p ∈ (n.primeFactors.erase 2).erase 7,
      7 ∣ 1 + p ^ n.factorization p →
      (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) ∧ Odd (n.factorization p) :=
    fun p _ h7 => r31_mod_seven_of_dvd p (n.factorization p) h7
  refine ⟨hnot7_2, hv7, hcond, fun h7n => ?_⟩
  have hvpos : 0 < n.factorization 7 :=
    Nat.Prime.factorization_pos_of_dvd (by decide) hn0 h7n
  rw [hv7] at hvpos
  obtain ⟨q, hqmem, hqpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvpos.ne'
  have hq7 : 7 ∣ 1 + q ^ n.factorization q :=
    Nat.dvd_of_factorization_pos hqpos
  obtain ⟨hqmod, hqodd⟩ := hcond q hqmem hq7
  exact ⟨q, hqmem, hqmod, hqodd, hq7⟩
