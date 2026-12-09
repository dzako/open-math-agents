import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3

/-! Proof of `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H3.R1.H2.R3.H2`. -/

-- Credit: @Lexovian

private lemma unitary_prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  set U : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))
  have hmem_n : n ∈ U := by
    simp [U, Nat.mem_divisors, hn0, Nat.div_self hpos]
  have hproper : Erdos1052.properUnitaryDivisors n = U.erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, U, Finset.mem_erase, Finset.mem_filter,
      Finset.mem_Ico, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, hdlt⟩, hdvd, hcop⟩
      exact ⟨hdlt.ne, ⟨hdvd, hn0⟩, hcop⟩
    · rintro ⟨hdne, ⟨hdvd, _⟩, hcop⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hpos, lt_of_le_of_ne (Nat.le_of_dvd hpos hdvd) hdne⟩,
        hdvd, hcop⟩
  have hsumU : ∑ d ∈ U, d = 2 * n := by
    have h1 := Finset.add_sum_erase U (fun d => d) hmem_n
    rw [← hproper, hn.1] at h1
    omega
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p
  have hf_mem : ∀ S ∈ n.primeFactors.powerset, f S ∈ U := by
    intro S hS
    have hSsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hfac : f S * f (n.primeFactors \ S) = n := by
      dsimp only [f]
      rw [mul_comm, Finset.prod_sdiff hSsub]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hdvd : f S ∣ n := ⟨f (n.primeFactors \ S), hfac.symm⟩
    have hfpos : 0 < f S := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hSsub hp)).pos _
    have hdiv : n / f S = f (n.primeFactors \ S) := by
      conv_lhs => rw [← hfac]
      exact Nat.mul_div_cancel_left _ hfpos
    have hcop : (f S).Coprime (n / f S) := by
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hp' := Nat.prime_of_mem_primeFactors (hSsub hp)
      have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
      have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
      exact ((hp'.coprime_iff_not_dvd).mpr fun h => hne ((hq'.dvd_iff_eq hp'.ne_one).mp h).symm).pow _ _
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, hcop⟩
  have hf_pf : ∀ S, S ⊆ n.primeFactors → (f S).primeFactors = S := by
    intro S hS
    ext p
    have hf0 : f S ≠ 0 := (Finset.prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (hS hq)).pos _).ne'
    simp only [Nat.mem_primeFactors, ne_eq, hf0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      obtain ⟨q, hqS, hq⟩ := hp.prime.exists_mem_finset_dvd hdvd
      have hqp : p ∣ q := hp.dvd_of_dvd_pow hq
      have hqprime := Nat.prime_of_mem_primeFactors (hS hqS)
      exact ((hqprime.dvd_iff_eq hp.ne_one).mp hqp) ▸ hqS
    · intro hpS
      have hp := Nat.prime_of_mem_primeFactors (hS hpS)
      have hpos_e : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn0
        (Nat.dvd_of_mem_primeFactors (hS hpS))
      exact ⟨hp, dvd_trans (dvd_pow_self p hpos_e.ne') (Finset.dvd_prod_of_mem _ hpS)⟩
  have hf_inj : ∀ S₁ ∈ n.primeFactors.powerset, ∀ S₂ ∈ n.primeFactors.powerset,
      f S₁ = f S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ h
    rw [← hf_pf S₁ (Finset.mem_powerset.mp hS₁), ← hf_pf S₂ (Finset.mem_powerset.mp hS₂), h]
  have hf_surj : ∀ d ∈ U, ∃ S ∈ n.primeFactors.powerset, f S = d := by
    intro d hd
    simp only [U, Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdvd, _⟩, hcop⟩
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hpos)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0), ?_⟩
    dsimp only [f]
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hq0 : n / d ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hn0 hmul.symm
    have hcongr : ∀ p ∈ d.primeFactors, p ^ n.factorization p = p ^ d.factorization p := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpnd : ¬ p ∣ n / d := fun h => hp'.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      have hfeq : n.factorization p = d.factorization p := by
        rw [← hmul, Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero]
      rw [hfeq]
    rw [Finset.prod_congr rfl hcongr]
    exact Nat.prod_factorization_pow_eq_self hd0
  have hbij : ∑ S ∈ n.primeFactors.powerset, f S = ∑ d ∈ U, d :=
    Finset.sum_nbij f hf_mem hf_inj hf_surj (fun _ _ => rfl)
  rw [← hsumU, ← hbij]
  have hpoa := Finset.prod_one_add (s := n.primeFactors) (f := fun p => p ^ n.factorization p)
  simpa [f, add_comm] using hpoa

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3.H2 := by
  intro n hn hpadic hdvd_fermat p hp hpfermat q hq hpq
  have hn0 : n ≠ 0 := hn.2.ne'
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn0⟩
    exact Nat.dvd_of_factorization_pos (by omega)
  have hqmem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have h2neq : 2 ≠ q := (Finset.ne_of_mem_erase hq).symm
  have hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n :=
    unitary_prod_eq_two_mul hn
  have hsub : ({2, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpair : (1 + 2 ^ n.factorization 2) * (1 + q ^ n.factorization q) ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_pair (f := fun r => 1 + r ^ n.factorization r) h2neq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hdvd_prod : (2 ^ padicValNat 2 n + 1) * p ∣ 2 * n := by
    have h1 : (2 ^ padicValNat 2 n + 1) * p ∣
        (1 + 2 ^ n.factorization 2) * (1 + q ^ n.factorization q) := by
      rw [hfac2, add_comm 1]
      exact mul_dvd_mul_left _ hpq
    exact dvd_trans h1 hpair
  have h2pow_dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← hfac2]; exact Nat.ordProj_dvd n 2
  have hmul_eq : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow_dvd]
  rw [hmul_eq] at hdvd_prod
  have hodd1 : Odd (2 ^ padicValNat 2 n + 1) :=
    (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))).add_one
  have hodd_ferm : Odd (2 ^ (2 ^ (n.factorization 2).factorization 2) + 1) :=
    (even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.pos_of_ne_zero (by positivity)).ne')).add_one
  have hp_odd : Odd p := by
    refine hp.odd_of_ne_two ?_
    intro h2
    rw [h2] at hpfermat
    obtain ⟨k, hk⟩ := hodd_ferm
    obtain ⟨m, hm⟩ := hpfermat
    omega
  have hodd_prod : Odd ((2 ^ padicValNat 2 n + 1) * p) := hodd1.mul hp_odd
  have hnot2 : ¬ 2 ∣ (2 ^ padicValNat 2 n + 1) * p := by
    intro h
    obtain ⟨k, hk⟩ := hodd_prod
    obtain ⟨m, hm⟩ := h
    omega
  have hcop : ((2 ^ padicValNat 2 n + 1) * p).Coprime (2 ^ (padicValNat 2 n + 1)) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).symm.pow_right _
  have hdvd_odd : (2 ^ padicValNat 2 n + 1) * p ∣ n / 2 ^ padicValNat 2 n :=
    hcop.dvd_of_dvd_mul_left hdvd_prod
  have hdiv_eq : n / 2 ^ padicValNat 2 n =
      (2 ^ padicValNat 2 n + 1) * ((n / 2 ^ padicValNat 2 n) / (2 ^ padicValNat 2 n + 1)) :=
    (Nat.mul_div_cancel' hdvd_fermat).symm
  rw [hdiv_eq] at hdvd_odd
  exact (mul_dvd_mul_iff_left (by positivity : 2 ^ padicValNat 2 n + 1 ≠ 0)).mp hdvd_odd
