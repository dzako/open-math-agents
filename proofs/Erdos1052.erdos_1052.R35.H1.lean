import OMAReductions.R_Erdos1052_erdos_1052_R35

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R35.H1 := by
  intro n hn ha hunit hfac hprod
  have hn0 : n ≠ 0 := hn.ne'
  have hsplit : ∑ d ∈ n.divisors, d =
      2 * n + ∑ d ∈ n.divisors.filter (fun d => ¬ Nat.Coprime d (n / d)), d := by
    have hsum := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => Nat.Coprime d (n / d)) (fun d => d)
    omega
  have hsq_iff_noncop : Squarefree n ↔
      ∀ d ∈ n.divisors, Nat.Coprime d (n / d) := by
    constructor
    · intro hsq d hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      rw [← hmul] at hsq
      exact Nat.coprime_of_squarefree_mul hsq
    · intro hall
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hpdvd : p ∣ n := (dvd_mul_left p p).trans (by simpa [sq] using hp2)
      have hpmem : p ∈ n.divisors := Nat.mem_divisors.mpr ⟨hpdvd, hn0⟩
      have hcop : Nat.Coprime p (n / p) := hall p hpmem
      obtain ⟨k, hk⟩ := hp2
      have hdiv_eq : n / p = p * k := by
        have h1 : p * (n / p) = p * (p * k) := by
          rw [Nat.mul_div_cancel' hpdvd, hk]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos h1
      have hp_dvd_div : p ∣ n / p := ⟨k, hdiv_eq⟩
      have hp_dvd_one : p ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl p) hp_dvd_div
        rwa [hcop.gcd_eq_one] at this
      exact hp.not_dvd_one hp_dvd_one
  have hsum_iff_sq : ∑ d ∈ n.divisors, d = 2 * n ↔ Squarefree n := by
    rw [hsplit, hsq_iff_noncop]
    constructor
    · intro heq d hd
      have hzero : ∑ x ∈ n.divisors.filter (fun x => ¬ Nat.Coprime x (n / x)), x = 0 := by omega
      rw [Finset.sum_eq_zero_iff] at hzero
      by_contra hnc
      have hmem : d ∈ n.divisors.filter (fun x => ¬ Nat.Coprime x (n / x)) :=
        Finset.mem_filter.mpr ⟨hd, hnc⟩
      have hd0 : d = 0 := hzero d hmem
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      omega
    · intro hall
      have hemp : n.divisors.filter (fun x => ¬ Nat.Coprime x (n / x)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd
        exact not_not.mpr (hall d hd)
      rw [hemp, Finset.sum_empty, add_zero]
  have hsq_iff_6 : Squarefree n ↔ n = 6 := by
    constructor
    · intro hsq
      have hfp1 : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hge : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
        have hle : n.factorization p ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ n.factorization p := by omega
          have hp2 : p ^ 2 ∣ n := (Nat.pow_dvd_pow p h2).trans (Nat.ordProj_dvd n p)
          exact hpp.not_isUnit (hsq p (by simpa [sq] using hp2))
        omega
      have h2mem : 2 ∈ n.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact ⟨Nat.prime_two, (by simpa using Nat.pow_dvd_pow 2 ha : 2 ∣ 2 ^ n.factorization 2).trans (Nat.ordProj_dvd n 2), hn0⟩
      have hfac1 : ∏ p ∈ n.primeFactors, p = n := by
        calc ∏ p ∈ n.primeFactors, p = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
              refine Finset.prod_congr rfl fun p hp => by rw [hfp1 p hp, pow_one]
          _ = n := hfac
      have hprod1 : ∏ p ∈ n.primeFactors, (1 + p) = 2 * n := by
        calc ∏ p ∈ n.primeFactors, (1 + p) = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
              refine Finset.prod_congr rfl fun p hp => by rw [hfp1 p hp, pow_one]
          _ = 2 * n := hprod
      set S := n.primeFactors.erase 2
      have hS_prod : 2 * ∏ p ∈ S, p = n := by
        rw [← hfac1]
        exact Finset.mul_prod_erase n.primeFactors (fun p => p) h2mem
      have hS_add : 3 * ∏ p ∈ S, (1 + p) = 4 * ∏ p ∈ S, p := by
        have h1 : (1 + 2) * ∏ p ∈ S, (1 + p) = ∏ p ∈ n.primeFactors, (1 + p) :=
          Finset.mul_prod_erase n.primeFactors (fun p => 1 + p) h2mem
        rw [hprod1, ← hS_prod] at h1
        linarith
      have h3_dvd : 3 ∣ ∏ p ∈ S, p := by
        have hcop34 : Nat.Coprime 3 4 := by decide
        exact hcop34.dvd_of_dvd_mul_left ⟨∏ p ∈ S, (1 + p), by linarith⟩
      have h3mem : 3 ∈ S := by
        obtain ⟨p, hpS, hp3⟩ := ((Nat.Prime.prime Nat.prime_three).dvd_finset_prod_iff (fun p => p)).mp h3_dvd
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hpS)
        have hpeq : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp hp3).symm
        rwa [← hpeq]
      set T := S.erase 3
      have hT_eq : ∏ p ∈ T, (1 + p) = ∏ p ∈ T, p := by
        have h1 : (1 + 3) * ∏ p ∈ T, (1 + p) = ∏ p ∈ S, (1 + p) :=
          Finset.mul_prod_erase S (fun p => 1 + p) h3mem
        have h2 : 3 * ∏ p ∈ T, p = ∏ p ∈ S, p :=
          Finset.mul_prod_erase S (fun p => p) h3mem
        have h3 : 12 * ∏ p ∈ T, (1 + p) = 12 * ∏ p ∈ T, p := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) h3
      have hT_emp : T = ∅ := by
        by_contra hne
        obtain ⟨q, hqT⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hlt : ∏ p ∈ T, p < ∏ p ∈ T, (1 + p) := by
          apply Finset.prod_lt_prod_of_nonempty
          · intro p hp
            exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).pos
          · intro p _
            omega
          · exact ⟨q, hqT⟩
        omega
      have hS_eq : S = {3} := by
        ext p
        rw [Finset.mem_singleton]
        constructor
        · intro hpS
          by_contra hpne
          have : p ∈ T := Finset.mem_erase.mpr ⟨hpne, hpS⟩
          rw [hT_emp] at this
          exact Finset.notMem_empty p this
        · rintro rfl
          exact h3mem
      rw [hS_eq, Finset.prod_singleton] at hS_prod
      omega
    · rintro rfl
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hle : p * p ≤ 6 := Nat.le_of_dvd (by decide) hp2
      have hp2' : 2 ≤ p := hp.two_le
      have hpeq : p = 2 := by nlinarith
      subst hpeq
      norm_num at hp2
  have hne6 : n ≠ 6 → ¬ Squarefree n ∧ 2 * n + 2 ≤ ∑ d ∈ n.divisors, d := by
    intro hne
    have hnsq : ¬ Squarefree n := fun h => hne (hsq_iff_6.mp h)
    refine ⟨hnsq, ?_⟩
    have hex : ∃ p : ℕ, p.Prime ∧ p * p ∣ n := by
      by_contra hall
      push_neg at hall
      exact hnsq (Nat.squarefree_iff_prime_squarefree.mpr hall)
    obtain ⟨p, hp, hp2⟩ := hex
    have hpdvd : p ∣ n := (dvd_mul_left p p).trans hp2
    have hpmem : p ∈ n.divisors := Nat.mem_divisors.mpr ⟨hpdvd, hn0⟩
    have hncop : ¬ Nat.Coprime p (n / p) := by
      intro hcop
      obtain ⟨k, hk⟩ := hp2
      have hdiv_eq : n / p = p * k := by
        have h1 : p * (n / p) = p * (p * k) := by rw [Nat.mul_div_cancel' hpdvd, hk]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos h1
      have hp_dvd_one : p ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl p) ⟨k, hdiv_eq⟩
        rwa [hcop.gcd_eq_one] at this
      exact hp.not_dvd_one hp_dvd_one
    have hp_filt : p ∈ n.divisors.filter (fun d => ¬ Nat.Coprime d (n / d)) :=
      Finset.mem_filter.mpr ⟨hpmem, hncop⟩
    have hple : p ≤ ∑ d ∈ n.divisors.filter (fun d => ¬ Nat.Coprime d (n / d)), d :=
      Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hp_filt
    have hp2_ge : 2 ≤ p := hp.two_le
    omega
  exact ⟨hsplit, hsum_iff_sq, hsq_iff_6, hne6⟩
