import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-! Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1`. -/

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

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n a q H ha hn h3 hq_prime hq_dvd hq_mod m p h hreach hstep
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n :=
    unitary_prod_eq_two_mul hn
  have hfac_one : ∀ r : ℕ, r.Prime → 3 < r → r ∣ n → n.factorization r = 1 := by
    intro r hr hgt hdvd
    have hpos_e : 0 < n.factorization r := Nat.Prime.factorization_pos_of_dvd hr hn0 hdvd
    have hlt2 : n.factorization r < 2 := by
      by_contra hge
      push Not at hge
      have hr2 : r ^ 2 ∣ n := dvd_trans (pow_dvd_pow r hge) (Nat.ordProj_dvd n r)
      have heq3 : r = 3 := (h3 r).mp ⟨hr, by omega, hr2⟩
      omega
    omega
  have hsucc_dvd : ∀ r : ℕ, r.Prime → 3 < r → r ∣ n → r + 1 ∣ 2 * n := by
    intro r hr hgt hdvd
    have hfeq := hfac_one r hr hgt hdvd
    have hmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hdvd, hn0⟩
    have h1 := Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hmem
    rw [hprod, hfeq, pow_one, add_comm] at h1
    exact h1
  have hq3 : 3 < q := by
    have := hq_prime.two_le
    omega
  have hpm_info : (p m).Prime ∧ 3 < p m ∧ p m ∣ n := by
    have hbase : q.Prime ∧ 3 < q ∧ q ∣ n := ⟨hq_prime, hq3, hq_dvd⟩
    have hgen : ∀ v : ℕ,
        Relation.ReflTransGen (fun u w => w ∈ (u + 1).primeFactors.filter (fun x => 3 < x)) q v →
        v.Prime ∧ 3 < v ∧ v ∣ n := by
      intro v hv
      induction hv with
      | refl => exact hbase
      | @tail u w _ hxy ih =>
        rcases ih with ⟨hu_prime, hu3, hu_dvd⟩
        simp only [Finset.mem_filter, Nat.mem_primeFactors] at hxy
        rcases hxy with ⟨⟨hv_prime, hv_dvd_succ, _⟩, hv3⟩
        have hu_succ : u + 1 ∣ 2 * n := hsucc_dvd u hu_prime hu3 hu_dvd
        have hv_2n : w ∣ 2 * n := dvd_trans hv_dvd_succ hu_succ
        have hv_ne2 : w ≠ 2 := by omega
        have hv_n : w ∣ n :=
          (hv_prime.dvd_mul.mp hv_2n).resolve_left
            (fun h => hv_ne2 ((Nat.prime_two.dvd_iff_eq hv_prime.ne_one).mp h).symm)
        exact ⟨hv_prime, hv3, hv_n⟩
    exact hgen (p m) hreach
  have hback : ∀ d ≤ m, p (m - d) ∣ n ∧ p (m - d) + 1 ∣ 2 * n := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      exact ⟨hpm_info.2.2, hsucc_dvd (p m) hpm_info.1 hpm_info.2.1 hpm_info.2.2⟩
    | succ d ih =>
      intro hdm
      have hdm' : d ≤ m := by omega
      have hcur := ih hdm'
      set i := m - (d + 1)
      have hi_lt : i < m := by omega
      have hi_succ : i + 1 = m - d := by omega
      have hst := hstep i hi_lt
      rcases hst with ⟨hpi_prime, _, hpi_mod, _, _, _, _, heq⟩
      rw [hi_succ] at heq
      have hpi_2n : p i ∣ 2 * n := by
        refine dvd_trans ?_ hcur.2
        exact ⟨2 ^ h i, by rw [heq, mul_comm]⟩
      have hpi_gt3 : 3 < p i := by
        have := hpi_prime.two_le
        omega
      have hpi_n : p i ∣ n :=
        (hpi_prime.dvd_mul.mp hpi_2n).resolve_left
          (fun h2 => (by omega : p i ≠ 2) ((Nat.prime_two.dvd_iff_eq hpi_prime.ne_one).mp h2).symm)
      exact ⟨hpi_n, hsucc_dvd (p i) hpi_prime hpi_gt3 hpi_n⟩
  have hall : ∀ i ≤ m, p i ∣ n ∧ p i + 1 ∣ 2 * n := by
    intro i hi
    have hsub := hback (m - i) (by omega)
    have hidx : m - (m - i) = i := by omega
    rwa [hidx] at hsub
  refine ⟨hall, ?_⟩
  have hstep_lt : ∀ i < m, p i < p (i + 1) := by
    intro i hi
    rcases hstep i hi with ⟨hpi_p, _, hpi_mod, _, hh_pos, _, _, heq⟩
    have hpi_ge7 : 7 ≤ p i := by
      have h2 := hpi_p.two_le
      have hne4 : p i ≠ 4 := fun h4 => by rw [h4] at hpi_p; norm_num at hpi_p
      omega
    have h2pow : 2 ≤ 2 ^ h i := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ h i := Nat.pow_le_pow_right (by decide) hh_pos
    have hmul : 2 * p i ≤ 2 ^ h i * p i := Nat.mul_le_mul_right (p i) h2pow
    omega
  have hmono : ∀ i j, i < j → j ≤ m → p i < p j := by
    intro i j hij hjm
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : i = j
      · subst h
        exact hstep_lt i (by omega)
      · exact lt_trans (ih (by omega) (by omega)) (hstep_lt j (by omega))
  let f : ℕ → ℕ := fun i => p (i + 1)
  have hf_inj : Set.InjOn f (Finset.range m : Set ℕ) := by
    intro i hi j hj heq
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt (hmono (i + 1) (j + 1) (by omega) (by omega))) heq
    · exact (ne_of_gt (hmono (j + 1) (i + 1) (by omega) (by omega))) heq
  have hf_sub : (Finset.range m).image f ⊆ n.primeFactors := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    have hi' : i < m := Finset.mem_range.mp hi
    have hst := hstep i hi'
    exact Nat.mem_primeFactors.mpr ⟨hst.2.1, (hall (i + 1) (by omega)).1, hn0⟩
  have hsum_eq : ∑ i ∈ Finset.range m, h i =
      ∑ r ∈ (Finset.range m).image f, (1 + r ^ n.factorization r).factorization 2 := by
    rw [Finset.sum_image (fun i hi j hj heq => hf_inj hi hj heq)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < m := Finset.mem_range.mp hi
    rcases hstep i hi' with ⟨hpi_p, hpi1_p, hpi_mod, hpi1_mod, _, _, _, heq⟩
    have hpi1_gt3 : 3 < p (i + 1) := by
      have := hpi1_p.two_le
      omega
    have hfeq : n.factorization (p (i + 1)) = 1 :=
      hfac_one (p (i + 1)) hpi1_p hpi1_gt3 (hall (i + 1) (by omega)).1
    dsimp only [f]
    rw [hfeq, pow_one, add_comm, heq]
    have hpi_ne2 : p i ≠ 2 := by omega
    have hpi_ndvd2 : ¬ 2 ∣ p i := fun h2 =>
      hpi_ne2 ((hpi_p.dvd_iff_eq (by decide)).mp h2)
    rw [Nat.factorization_mul (by positivity) hpi_p.ne_zero, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one,
      Nat.factorization_eq_zero_of_not_dvd hpi_ndvd2, add_zero]
  have hsum_le : ∑ r ∈ (Finset.range m).image f, (1 + r ^ n.factorization r).factorization 2 ≤
      ∑ r ∈ n.primeFactors, (1 + r ^ n.factorization r).factorization 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hf_sub (fun _ _ _ => Nat.zero_le _)
  have hprod_fac : ∑ r ∈ n.primeFactors, (1 + r ^ n.factorization r).factorization 2 = a + 1 := by
    have h1 := congrArg (fun x => x.factorization 2) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two,
      ← ha, add_comm] at h1
    exact h1
  omega
