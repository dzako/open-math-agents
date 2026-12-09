import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2

/-! Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H2.R1.H1.R1.H2.R2.H1`. -/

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

private lemma prime_mod_four_of_dvd_sq_add_one {q m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : q ∣ 1 + m ^ 2) : q % 4 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hz : ((1 + m ^ 2 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hsq : (m : ZMod q) ^ 2 = -1 := by
    push_cast at hz
    linear_combination hz
  have hne3 : q % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp ⟨(m : ZMod q), by simpa [sq] using hsq.symm⟩
  have hodd : q % 2 = 1 := Nat.Prime.eq_two_or_odd hq |>.resolve_left hq2
  omega

private lemma odd_half_sq_add_one {p e : ℕ} (hp : Odd p) (he : Even e) :
    2 ∣ 1 + p ^ e ∧ Odd ((1 + p ^ e) / 2) ∧
      ∀ q : ℕ, q.Prime → q ∣ (1 + p ^ e) / 2 → q % 4 = 1 := by
  obtain ⟨r, rfl⟩ := he
  have hsq : p ^ (r + r) = (p ^ r) ^ 2 := by rw [← two_mul, pow_mul']
  have hpr : Odd (p ^ r) := hp.pow
  obtain ⟨t, ht⟩ := hpr
  have hval : 1 + p ^ (r + r) = 2 * (2 * t ^ 2 + 2 * t + 1) := by
    rw [hsq, ht]; ring
  have h2dvd : 2 ∣ 1 + p ^ (r + r) := ⟨2 * t ^ 2 + 2 * t + 1, hval⟩
  have hdiv : (1 + p ^ (r + r)) / 2 = 2 * t ^ 2 + 2 * t + 1 := by
    rw [hval, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hodd : Odd ((1 + p ^ (r + r)) / 2) := by
    rw [hdiv]
    exact ⟨t ^ 2 + t, by ring⟩
  refine ⟨h2dvd, hodd, fun q hq hqdvd => ?_⟩
  have hq2 : q ≠ 2 := by
    intro h2
    subst h2
    obtain ⟨u, hu⟩ := hodd
    obtain ⟨v, hv⟩ := hqdvd
    omega
  have hqdvd2 : q ∣ 1 + (p ^ r) ^ 2 := by
    rw [← hsq]
    exact dvd_trans hqdvd (Nat.div_dvd_of_dvd h2dvd)
  exact prime_mod_four_of_dvd_sq_add_one hq hq2 hqdvd2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2.H1 := by
  intro n hn ha24 he3 _ ha4 hS
  dsimp only
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    unitary_prod_eq_two_mul hn
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  set a := padicValNat 2 n
  set A := n.primeFactors.filter (fun p => p % 4 = 1 ∧ Even (n.factorization p))
  set B := n.primeFactors.filter (fun p => p % 4 = 1 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p))
  set C := n.primeFactors.filter (fun p => p % 4 = 3 ∧ Even (n.factorization p))
  set D := ∏ p ∈ C, (1 + p ^ n.factorization p) / 2
  set E := ∏ p ∈ A, (1 + p ^ n.factorization p) / 2
  set PA := ∏ p ∈ A, p ^ n.factorization p
  set M := ∏ p ∈ B, p ^ n.factorization p
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have h19fac : n.factorization 19 = 1 := ((hS 19).mpr (by decide)).2.2
  have h19mem : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  -- Build disjoint union S5 = {2, 3, 19} ∪ C ∪ A inside n.primeFactors
  have hsubCA : C ∪ A ⊆ n.primeFactors := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdisjCA : Disjoint C A := Finset.disjoint_left.mpr fun p hpC hpA => by
    have h1 := (Finset.mem_filter.mp hpC).2.1
    have h2 := (Finset.mem_filter.mp hpA).2.1
    omega
  have h2_nCA : 2 ∉ C ∪ A := by
    intro h
    rcases Finset.mem_union.mp h with hC | hA
    · have := (Finset.mem_filter.mp hC).2.1; omega
    · have := (Finset.mem_filter.mp hA).2.1; omega
  have h3_nCA : 3 ∉ C ∪ A := by
    intro h
    rcases Finset.mem_union.mp h with hC | hA
    · have := (Finset.mem_filter.mp hC).2.2; rw [he3] at this; obtain ⟨t, ht⟩ := this; omega
    · have := (Finset.mem_filter.mp hA).2.1; omega
  have h19_nCA : 19 ∉ C ∪ A := by
    intro h
    rcases Finset.mem_union.mp h with hC | hA
    · have := (Finset.mem_filter.mp hC).2.2; rw [h19fac] at this; obtain ⟨t, ht⟩ := this; omega
    · have := (Finset.mem_filter.mp hA).2.1; omega
  set S5 : Finset ℕ := insert 2 (insert 3 (insert 19 (C ∪ A)))
  have hS5_sub : S5 ⊆ n.primeFactors := by
    intro p hp
    simp only [S5, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hpCA
    · exact h2mem
    · exact h3mem
    · exact h19mem
    · exact hsubCA hpCA
  have hS5_prod : ∏ p ∈ S5, (1 + p ^ n.factorization p) =
      (1 + 2 ^ a) * 244 * 20 * (∏ p ∈ C, (1 + p ^ n.factorization p)) *
        (∏ p ∈ A, (1 + p ^ n.factorization p)) := by
    dsimp only [S5]
    rw [Finset.prod_insert (by simp [h2_nCA]), Finset.prod_insert (by simp [h3_nCA]),
      Finset.prod_insert (by simp [h19_nCA]), Finset.prod_union hdisjCA,
      hf2, he3, h19fac]
    norm_num
    ring
  have hC_dvd : D ∣ ∏ p ∈ C, (1 + p ^ n.factorization p) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by have := (Finset.mem_filter.mp hp).2.1; omega)
    exact Nat.div_dvd_of_dvd (odd_half_sq_add_one hp_odd (Finset.mem_filter.mp hp).2.2).1
  have hA_dvd : E ∣ ∏ p ∈ A, (1 + p ^ n.factorization p) := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by have := (Finset.mem_filter.mp hp).2.1; omega)
    exact Nat.div_dvd_of_dvd (odd_half_sq_add_one hp_odd (Finset.mem_filter.mp hp).2.2).1
  set L : ℕ := 305 * (2 ^ a + 1) * D * E
  have hL_dvd_2n : L ∣ 2 * n := by
    rw [← hprod]
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset S5 n.primeFactors _ hS5_sub)
    rw [hS5_prod]
    have hconst : 305 * (2 ^ a + 1) ∣ (1 + 2 ^ a) * 244 * 20 := by
      refine ⟨16, ?_⟩
      ring
    calc
      305 * (2 ^ a + 1) * D * E = (305 * (2 ^ a + 1)) * (D * E) := by ring
      _ ∣ ((1 + 2 ^ a) * 244 * 20) * ((∏ p ∈ C, (1 + p ^ n.factorization p)) *
            (∏ p ∈ A, (1 + p ^ n.factorization p))) :=
          mul_dvd_mul hconst (mul_dvd_mul hC_dvd hA_dvd)
      _ = (1 + 2 ^ a) * 244 * 20 * (∏ p ∈ C, (1 + p ^ n.factorization p)) *
            (∏ p ∈ A, (1 + p ^ n.factorization p)) := by ring
  -- Every prime dividing L is ≡ 1 (mod 4)
  have hL_mod4 : ∀ q : ℕ, q.Prime → q ∣ L → q % 4 = 1 := by
    intro q hq hqdvd
    have hq1 : q ∣ 305 ∨ q ∣ (2 ^ a + 1) ∨ q ∣ D ∨ q ∣ E := by
      dsimp only [L] at hqdvd
      rcases hq.dvd_mul.mp hqdvd with h123 | hE
      · rcases hq.dvd_mul.mp h123 with h12 | hD
        · rcases hq.dvd_mul.mp h12 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl hD))
      · exact Or.inr (Or.inr (Or.inr hE))
    rcases hq1 with h305 | h2a | hD | hE
    · have h561 : 305 = 5 * 61 := by norm_num
      rw [h561] at h305
      rcases hq.dvd_mul.mp h305 with h5 | h61
      · have := ((by decide : Nat.Prime 5).dvd_iff_eq hq.ne_one).mp h5; omega
      · have := ((by decide : Nat.Prime 61).dvd_iff_eq hq.ne_one).mp h61; omega
    · have hq2 : q ≠ 2 := by
        intro h2; subst h2
        have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
        have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp h2a
        omega
      obtain ⟨r, hr⟩ := ha4
      have hsq : 2 ^ a + 1 = 1 + (2 ^ (2 * r)) ^ 2 := by
        rw [hr, ← pow_mul, add_comm]
        congr 2
        ring
      rw [hsq] at h2a
      exact prime_mod_four_of_dvd_sq_add_one hq hq2 h2a
    · obtain ⟨p, hpC, hqp⟩ := hq.prime.exists_mem_finset_dvd hD
      have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpC).1
      have hp_odd : Odd p := hp_prime.odd_of_ne_two (by have := (Finset.mem_filter.mp hpC).2.1; omega)
      exact (odd_half_sq_add_one hp_odd (Finset.mem_filter.mp hpC).2.2).2.2 q hq hqp
    · obtain ⟨p, hpA, hqp⟩ := hq.prime.exists_mem_finset_dvd hE
      have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpA).1
      have hp_odd : Odd p := hp_prime.odd_of_ne_two (by have := (Finset.mem_filter.mp hpA).2.1; omega)
      exact (odd_half_sq_add_one hp_odd (Finset.mem_filter.mp hpA).2.2).2.2 q hq hqp
  -- Define R1 = ∏_{p ∈ n.primeFactors, p % 4 = 1} p^(e_p)
  set P1 := n.primeFactors.filter (fun p => p % 4 = 1)
  set R1 := ∏ p ∈ P1, p ^ n.factorization p
  have hR1_pos : 0 < R1 := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hL_pos : 0 < L := by
    have hDpos : 0 < D := Finset.prod_pos fun p hp => by
      have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hge1 : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ hp_prime.pos
      omega
    have hEpos : 0 < E := Finset.prod_pos fun p hp => by
      have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hge1 : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ hp_prime.pos
      omega
    positivity
  have hL_dvd_R1 : L ∣ R1 := by
    rw [← Nat.factorization_le_iff_dvd hL_pos.ne' hR1_pos.ne']
    intro q
    by_cases hqL : q ∣ L
    · by_cases hq : q.Prime
      · have hq4 : q % 4 = 1 := hL_mod4 q hq hqL
        have hq2 : q ≠ 2 := by omega
        have hqn : q ∣ n :=
          (hq.dvd_mul.mp (dvd_trans hqL hL_dvd_2n)).resolve_left
            (fun h => hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h).symm)
        have hqP1 : q ∈ P1 := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩, hq4⟩
        have hR1_fac : R1.factorization q = n.factorization q := by
          dsimp only [R1]
          rw [Nat.factorization_prod (fun p hp =>
            (pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _).ne'),
            Finsupp.finsetSum_apply]
          rw [Finset.sum_eq_single q]
          · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.Prime.factorization_self hq, mul_one]
          · intro p hp hpq
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).factorization,
              Finsupp.single_eq_of_ne hpq.symm, mul_zero]
          · intro hnq; exact absurd hqP1 hnq
        have hL_le : L.factorization q ≤ (2 * n).factorization q :=
          (Nat.factorization_le_iff_dvd hL_pos.ne' (by omega)).mpr hL_dvd_2n q
        rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
          Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add] at hL_le
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime L hq]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_dvd hqL]; exact Nat.zero_le _
  -- Decompose P1 = {5, 13, 17, 37} ∪ A ∪ B
  set S1 : Finset ℕ := {5, 13, 17, 37}
  have hP1_eq : P1 = S1 ∪ (A ∪ B) := by
    ext p
    simp only [P1, S1, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hpdvd, _⟩, hp4⟩
      have hepos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn0 hpdvd
      by_cases he1 : n.factorization p = 1
      · left
        have hp5 : 5 ≤ p := by have := hp.two_le; omega
        have hmemS := (hS p).mp ⟨hp, hp5, he1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmemS
        rcases hmemS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · right
        rcases Nat.even_or_odd (n.factorization p) with hev | hodd
        · exact Or.inl ⟨⟨hp, hpdvd, hn0⟩, hp4, hev⟩
        · have hge3 : 3 ≤ n.factorization p := by
            obtain ⟨t, ht⟩ := hodd; omega
          exact Or.inr ⟨⟨hp, hpdvd, hn0⟩, hp4, hge3, hodd⟩
    · rintro ((rfl | rfl | rfl | rfl) | ⟨⟨hp, hpdvd, _⟩, hp4, _⟩ | ⟨⟨hp, hpdvd, _⟩, hp4, _, _⟩)
      · have h := (hS 5).mpr (by decide)
        exact ⟨⟨h.1, Nat.dvd_of_factorization_pos (by omega), hn0⟩, by decide⟩
      · have h := (hS 13).mpr (by decide)
        exact ⟨⟨h.1, Nat.dvd_of_factorization_pos (by omega), hn0⟩, by decide⟩
      · have h := (hS 17).mpr (by decide)
        exact ⟨⟨h.1, Nat.dvd_of_factorization_pos (by omega), hn0⟩, by decide⟩
      · have h := (hS 37).mpr (by decide)
        exact ⟨⟨h.1, Nat.dvd_of_factorization_pos (by omega), hn0⟩, by decide⟩
      · exact ⟨⟨hp, hpdvd, hn0⟩, hp4⟩
      · exact ⟨⟨hp, hpdvd, hn0⟩, hp4⟩
  have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun p hpA hpB => by
    have h1 := (Finset.mem_filter.mp hpA).2.2
    have h2 := (Finset.mem_filter.mp hpB).2.2.2
    exact (Nat.not_even_iff_odd.mpr h2) h1
  have hdisjS1 : Disjoint S1 (A ∪ B) := Finset.disjoint_left.mpr fun p hpS hpAB => by
    have he1 : n.factorization p = 1 := by
      simp only [S1, Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl
      · exact ((hS 5).mpr (by decide)).2.2
      · exact ((hS 13).mpr (by decide)).2.2
      · exact ((hS 17).mpr (by decide)).2.2
      · exact ((hS 37).mpr (by decide)).2.2
    rcases Finset.mem_union.mp hpAB with hpA | hpB
    · have := (Finset.mem_filter.mp hpA).2.2; rw [he1] at this; obtain ⟨t, ht⟩ := this; omega
    · have := (Finset.mem_filter.mp hpB).2.2.1; omega
  have hS1_prod : ∏ p ∈ S1, p ^ n.factorization p = 40885 := by
    have hf5 : n.factorization 5 = 1 := ((hS 5).mpr (by decide)).2.2
    have hf13 : n.factorization 13 = 1 := ((hS 13).mpr (by decide)).2.2
    have hf17 : n.factorization 17 = 1 := ((hS 17).mpr (by decide)).2.2
    have hf37 : n.factorization 37 = 1 := ((hS 37).mpr (by decide)).2.2
    dsimp only [S1]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, hf5, hf13, hf17, hf37]
    norm_num
  have hR1_eq : R1 = 40885 * PA * M := by
    dsimp only [R1]
    rw [hP1_eq, Finset.prod_union hdisjS1, Finset.prod_union hdisjAB, hS1_prod, mul_assoc]
  have hL_le_R1 : L ≤ 40885 * PA * M := by
    rw [← hR1_eq]
    exact Nat.le_of_dvd hR1_pos hL_dvd_R1
  have h2kE_ge : PA ≤ 2 ^ A.card * E := by
    have h2k : 2 ^ A.card = ∏ _p ∈ A, 2 := by rw [Finset.prod_const]
    rw [h2k]
    dsimp only [PA, E]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' fun p hp => ?_
    have hp_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by have := (Finset.mem_filter.mp hp).2.1; omega)
    have h2dvd := (odd_half_sq_add_one hp_odd (Finset.mem_filter.mp hp).2.2).1
    rw [Nat.mul_div_cancel' h2dvd]
    omega
  have hPA_pos : 0 < PA := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hstep1 : 305 * (2 ^ a + 1) * D * PA ≤ 40885 * 2 ^ A.card * M * PA := by
    calc
      305 * (2 ^ a + 1) * D * PA
          ≤ 305 * (2 ^ a + 1) * D * (2 ^ A.card * E) := Nat.mul_le_mul_left _ h2kE_ge
      _ = 2 ^ A.card * L := by dsimp only [L]; ring
      _ ≤ 2 ^ A.card * (40885 * PA * M) := Nat.mul_le_mul_left _ hL_le_R1
      _ = 40885 * 2 ^ A.card * M * PA := by ring
  exact Nat.le_of_mul_le_mul_right hstep1 hPA_pos
