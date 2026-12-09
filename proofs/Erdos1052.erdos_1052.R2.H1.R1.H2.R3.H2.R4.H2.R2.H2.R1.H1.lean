import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2_H2_R1

theorem L1 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → 0 < n ∧ (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n := by
  intro n hn
  obtain ⟨hpos, hbal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hbal
  exact ⟨hpos, hbal⟩

theorem L2 : ∀ (p k : ℕ), p.Prime → p ≠ 2 → 2 ∣ 1 + p ^ k := by
  intro p k hp hp2
  have hndvd : ¬ 2 ∣ p := by
    intro hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  have hmod : p % 2 = 1 := by omega
  have hpow : p ^ k % 2 = 1 := by
    rw [Nat.pow_mod, hmod, one_pow] <;> decide
  omega

theorem L3 : ∀ (s : Finset ℕ) (f : ℕ → ℕ), (∀ p ∈ s, 2 ∣ f p) → (∃ p ∈ s, ∃ q ∈ s, q ≠ p) → 4 ∣ ∏ r ∈ s, f r := by
  intro s f h ⟨p, hp, q, hq, hqp⟩
  have hqe : q ∈ s.erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
  have hd : f q ∣ ∏ r ∈ s.erase p, f r := by
    apply Finset.dvd_prod_of_mem
    exact hqe
  have he : f p * (∏ r ∈ s.erase p, f r) = ∏ r ∈ s, f r := by
    apply Finset.mul_prod_erase
    exact hp
  rw [← he]
  change (2 * 2) ∣ f p * (∏ r ∈ s.erase p, f r)
  exact mul_dvd_mul (h p hp) (dvd_trans (h q hq) hd)

theorem L4 : ∀ (n : ℕ), n ≠ 0 → (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
  intro n hn
  simpa only [Finsupp.prod, Nat.support_factorization] using
    Nat.prod_factorization_pow_eq_self hn

theorem L5 : ∀ (n : ℕ), 0 < n → (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n → 2 ∣ n := by
  intro n hn hbalance
  by_contra hodd
  have hdiv : ∀ p ∈ n.primeFactors, p ∣ n := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    tauto
  have heven : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    apply L2 p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)
    intro hp2
    exact hodd (by simpa only [hp2] using hdiv p hp)
  by_cases htwo : ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, q ≠ p
  · have hfour := L3 n.primeFactors (fun p => 1 + p ^ n.factorization p) heven htwo
    rw [hbalance] at hfour
    obtain ⟨k, hk⟩ := hfour
    apply hodd
    refine ⟨k, ?_⟩
    omega
  · by_cases hempty : n.primeFactors = ∅
    · rw [hempty, Finset.prod_empty] at hbalance
      omega
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hsingle : n.primeFactors = {p} := by
        apply Finset.ext
        intro q
        rw [Finset.mem_singleton]
        constructor
        · intro hq
          by_contra hne
          exact htwo ⟨p, hp, q, hq, hne⟩
        · intro hqp
          simpa only [hqp] using hp
      have hfact := L4 n (Nat.ne_of_gt hn)
      rw [hsingle, Finset.prod_singleton] at hfact hbalance
      have hn1 : n = 1 := by omega
      have hp1 : p ∣ 1 := by simpa only [hn1] using hdiv p hp
      exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.dvd_one.mp hp1)

theorem L6 : ∀ (a m : ℕ), 0 < a → 2 ^ a + 1 ∣ 2 * (2 ^ a * m) → 2 ^ a + 1 ∣ m := by
  intro a m ha h
  have hd : 2 ∣ (2 : ℕ) ^ a := by
    first
    | exact dvd_pow_self 2 (Nat.ne_of_gt ha)
    | exact dvd_pow_self 2 ha
    | cases a with
      | zero => omega
      | succ k => exact ⟨2 ^ k, by rw [pow_succ, Nat.mul_comm]⟩
  have hn : ¬ 2 ∣ (2 : ℕ) ^ a + 1 := by
    intro hs
    have hone : (2 : ℕ) ∣ 1 := by
      first
      | exact (Nat.dvd_add_right hd).mp hs
      | omega
    exact (by decide : ¬ (2 : ℕ) ∣ 1) hone
  have hc : (2 ^ a + 1).Coprime 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr hn).symm
  have hp : (2 ^ a + 1).Coprime (2 ^ (a + 1)) := hc.pow_right _
  have h' : 2 ^ a + 1 ∣ 2 ^ (a + 1) * m := by
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  first
  | exact hp.dvd_of_dvd_mul_left h'
  | exact hp.dvd_of_dvd_mul_right (by simpa only [Nat.mul_comm] using h')

theorem L7 : ∀ (n : ℕ), 0 < n → n.factorization 2 = padicValNat 2 n := by
  intro n hn
  have hn0 : n ≠ 0 := hn.ne'
  have hp : Nat.Prime 2 := Nat.prime_two
  letI : Fact (Nat.Prime 2) := ⟨hp⟩
  first
  | exact Nat.factorization_def n hp
  | exact Nat.factorization_def hp
  | simpa [Nat.factorization_def, hp, hn0]
  | exact?
  | symm
    exact?

theorem L8 : ∀ (n : ℕ), 0 < n → 2 ∣ n → (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n → 0 < n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  intro n hn hd hbal
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hmem : 2 ∈ n.primeFactors := by
    simp [Nat.mem_primeFactors, Nat.prime_two, hd, hn0]
  have hsupp : 2 ∈ n.factorization.support := by
    rw [Nat.support_factorization]
    exact hmem
  let a := n.factorization 2
  change 0 < a ∧ 2 ^ a + 1 ∣ n / 2 ^ a
  have ha : 0 < a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hsupp)
  have hpow : 2 ^ a ∣ n := by
    have h := Finset.dvd_prod_of_mem (fun p : ℕ => p ^ n.factorization p) hmem
    rw [L4 n hn0] at h
    exact h
  have hshift : 2 ^ a + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) hmem
    rw [hbal] at h
    rw [Nat.add_comm (2 ^ a) 1]
    exact h
  have hm : 2 ^ a * (n / 2 ^ a) = n :=
    (Nat.mul_comm _ _).trans (Nat.div_mul_cancel hpow)
  refine ⟨ha, L6 a (n / 2 ^ a) ha ?_⟩
  rw [hm]
  exact hshift

theorem L9 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  intro n hn
  obtain ⟨hpos, hbal⟩ := L1 n hn
  have heven : 2 ∣ n := L5 n hpos hbal
  simpa only [L7 n hpos] using (L8 n hpos heven hbal)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R2_H2_R1.H1 := by
  intro n hn
  exact L9 n hn
