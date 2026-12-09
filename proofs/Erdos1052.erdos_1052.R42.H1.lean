import OMAReductions.R_Erdos1052_erdos_1052_R42

private lemma r42_telescope (M : ℕ) (hM : 2 ≤ M) :
    ∏ k ∈ Finset.Icc 3 M, ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) =
      (3 : ℝ) * (M : ℝ) / (2 * ((M : ℝ) + 1)) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : m = 1
    · subst hm2; simp; norm_num
    · have hm : 2 ≤ m := by omega
      have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 3 m := by simp
      rw [hIcc, Finset.prod_insert hnot, ih hm]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by linarith
      have hm2' : ((m : ℝ) + 2) ≠ 0 := by linarith
      have hsq : ((m : ℝ) + 1) ^ 2 - 1 ≠ 0 := by nlinarith
      push_cast; field_simp [hm_pos.ne', hm1, hm2', hsq]; ring

private lemma r42_unitary_bij (n : ℕ) (hn : 0 < n) :
    Finset.image (fun S : Finset ℕ => ∏ p ∈ S, p ^ n.factorization p) n.primeFactors.powerset =
      n.divisors.filter (fun d => Nat.Coprime d (n / d)) ∧
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p ^ n.factorization p)
      (n.primeFactors.powerset : Set (Finset ℕ)) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.factorization_prod_pow_eq_self hn0
    rwa [Finsupp.prod, Nat.support_factorization] at this
  have hpf_eq : ∀ S : Finset ℕ, S ⊆ n.primeFactors →
      (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_pf : a ∈ n.primeFactors := hS (Finset.mem_insert_self a s)
      have hap : a.Prime := Nat.prime_of_mem_primeFactors ha_pf
      have ha_e : 1 ≤ n.factorization a :=
        Nat.Prime.factorization_pos_of_dvd hap hn0 (Nat.dvd_of_mem_primeFactors ha_pf)
      have hs_sub : s ⊆ n.primeFactors := fun x hx => hS (Finset.mem_insert_of_mem hx)
      have hs_ne0 : ∏ p ∈ s, p ^ n.factorization p ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp =>
          pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs_sub hp)).ne_zero
      rw [Finset.prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero) hs_ne0,
        Nat.primeFactors_pow _ (by omega), hap.primeFactors, ih hs_sub, Finset.singleton_union]
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p ^ n.factorization p)
      (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    dsimp only at heq
    have h1 := hpf_eq S₁ (Finset.mem_powerset.mp hS₁)
    have h2 := hpf_eq S₂ (Finset.mem_powerset.mp hS₂)
    rw [← h1, ← h2, heq]
  refine ⟨?_, hinj⟩
  ext d
  rw [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hSub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    set d1 := ∏ p ∈ S, p ^ n.factorization p
    set d2 := ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p
    have hmul : d1 * d2 = n := by
      rw [← hfac]; exact Finset.prod_sdiff hSub |> fun h => by rw [mul_comm]; exact h
    have hd1_dvd : d1 ∣ n := ⟨d2, hmul.symm⟩
    have hd1_pos : 0 < d1 := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hSub hp)).pos _
    have hdiv_eq : n / d1 = d2 := by
      have : d1 * (n / d1) = d1 * d2 := by rw [Nat.mul_div_cancel' hd1_dvd, hmul]
      exact Nat.eq_of_mul_eq_mul_left hd1_pos this
    refine ⟨⟨hd1_dvd, hn0⟩, ?_⟩
    rw [hdiv_eq]
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg1
    let r := (Nat.gcd d1 d2).minFac
    have hrp : r.Prime := Nat.minFac_prime hg1
    have hrd1 : r ∣ d1 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hrd2 : r ∣ d2 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hrS : r ∈ S := by
      rw [← hpf_eq S hSub]; exact Nat.mem_primeFactors.mpr ⟨hrp, hrd1, hd1_pos.ne'⟩
    have hrDiff : r ∈ n.primeFactors \ S := by
      have hd2_pos : 0 < d2 := Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
      rw [← hpf_eq (n.primeFactors \ S) Finset.sdiff_subset]
      exact Nat.mem_primeFactors.mpr ⟨hrp, hrd2, hd2_pos.ne'⟩
    exact (Finset.mem_sdiff.mp hrDiff).2 hrS
  · rintro ⟨⟨hdvd, _⟩, hcop⟩
    have hd0 : d ≠ 0 := fun h0 => hn0 (eq_zero_of_zero_dvd (h0 ▸ hdvd))
    have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hdvd hn0
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, ?_⟩
    have hdfac : ∏ p ∈ d.primeFactors, p ^ d.factorization p = d := by
      have := Nat.factorization_prod_pow_eq_self hd0
      rwa [Finsupp.prod, Nat.support_factorization] at this
    conv_rhs => rw [← hdfac]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hnot : ¬ p ∣ n / d := fun hdiv => hpp.not_dvd_one (by
      have := Nat.dvd_gcd hpd hdiv; rwa [hcop.gcd_eq_one] at this)
    have hnmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hnd0 : n / d ≠ 0 := fun h0 => hn0 (by rw [← hnmul, h0, mul_zero])
    have hv : n.factorization p = d.factorization p := by
      rw [← hnmul, Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
    rw [hv]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R42.H1 := by
  intro n hn
  set U := n.divisors.filter (fun d => Nat.Coprime d (n / d))
  obtain ⟨himg, hinj⟩ := r42_unitary_bij n hn
  have hcard : U.card = 2 ^ n.primeFactors.card := by
    dsimp only [U]; rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_powerset]
  have hsum_sq : ∑ d ∈ U, d ^ 2 = ∏ p ∈ n.primeFactors, (1 + p ^ (2 * n.factorization p)) := by
    dsimp only [U]; rw [← himg, Finset.sum_image hinj]
    have heq : ∑ S ∈ n.primeFactors.powerset, (∏ p ∈ S, p ^ n.factorization p) ^ 2 =
        ∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, p ^ (2 * n.factorization p) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
    rw [heq, ← Finset.prod_one_add]
  refine ⟨hcard, hsum_sq, ?_, ?_⟩
  · intro h4 hfac
    have hn0 : n ≠ 0 := hn.ne'
    have h2mem : 2 ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨Nat.prime_two, ?_, hn0⟩
      exact (by simpa using Nat.pow_dvd_pow 2 (by omega : 1 ≤ n.factorization 2) :
        2 ∣ 2 ^ n.factorization 2).trans (Nat.ordProj_dvd n 2)
    have hratio : ((∑ d ∈ U, d ^ 2 : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ) =
        ∏ p ∈ n.primeFactors, ((1 + (p : ℝ) ^ (2 * n.factorization p)) / (p : ℝ) ^ (2 * n.factorization p)) := by
      rw [Finset.prod_div_distrib]
      have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ (2 * n.factorization p))) =
          ((∑ d ∈ U, d ^ 2 : ℕ) : ℝ) := by
        rw [hsum_sq]; push_cast; rfl
      have hden : (∏ p ∈ n.primeFactors, (p : ℝ) ^ (2 * n.factorization p)) = ((n ^ 2 : ℕ) : ℝ) := by
        have hsq_nat : ∏ p ∈ n.primeFactors, p ^ (2 * n.factorization p) = n ^ 2 := by
          conv_rhs => rw [← hfac, ← Finset.prod_pow]
          exact Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
        exact_mod_cast hsq_nat
      rw [hnum, hden]
    set S := n.primeFactors.erase 2
    have hsplit : ∏ p ∈ n.primeFactors, ((1 + (p : ℝ) ^ (2 * n.factorization p)) / (p : ℝ) ^ (2 * n.factorization p)) =
        ((1 + (2 : ℝ) ^ (2 * n.factorization 2)) / (2 : ℝ) ^ (2 * n.factorization 2)) *
        ∏ p ∈ S, ((1 + (p : ℝ) ^ (2 * n.factorization p)) / (p : ℝ) ^ (2 * n.factorization p)) := by
      dsimp only [S]
      exact (Finset.mul_prod_erase n.primeFactors
        (fun p => (1 + (p : ℝ) ^ (2 * n.factorization p)) / (p : ℝ) ^ (2 * n.factorization p)) h2mem).symm
    have h2le : (1 + (2 : ℝ) ^ (2 * n.factorization 2)) / (2 : ℝ) ^ (2 * n.factorization 2) ≤ 257 / 256 := by
      have h256 : (256 : ℝ) ≤ (2 : ℝ) ^ (2 * n.factorization 2) := by
        have : 2 ^ 8 ≤ 2 ^ (2 * n.factorization 2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * n.factorization 2) := by linarith
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 256)]; linarith
    set M := max 2 (S.sup id)
    have hM2 : 2 ≤ M := le_max_left _ _
    have hsub : S ⊆ Finset.Icc 3 M := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have hpne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      exact Finset.mem_Icc.mpr ⟨hp3, le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)⟩
    have hS_le : ∏ p ∈ S, ((1 + (p : ℝ) ^ (2 * n.factorization p)) / (p : ℝ) ^ (2 * n.factorization p)) ≤ 3 / 2 := by
      calc ∏ p ∈ S, ((1 + (p : ℝ) ^ (2 * n.factorization p)) / (p : ℝ) ^ (2 * n.factorization p))
          ≤ ∏ p ∈ S, ((p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1)) := by
            apply Finset.prod_le_prod
            · intro _ _; positivity
            · intro p hp
              have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
              have hpne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
              have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hpp.two_le; exact_mod_cast (by omega : 3 ≤ p)
              have he1 : 1 ≤ n.factorization p :=
                Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
              have hpe : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (2 * n.factorization p) := by
                have : p ^ 2 ≤ p ^ (2 * n.factorization p) := Nat.pow_le_pow_right hpp.pos (by omega)
                exact_mod_cast this
              have hpos1 : (0 : ℝ) < (p : ℝ) ^ (2 * n.factorization p) := by positivity
              have hpos2 : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
              rw [div_le_div_iff₀ hpos1 hpos2]; nlinarith
        _ ≤ ∏ k ∈ Finset.Icc 3 M, ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) := by
            rw [← Finset.prod_sdiff hsub]
            have h1 : (1 : ℝ) ≤ ∏ k ∈ Finset.Icc 3 M \ S, ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) := by
              apply Finset.one_le_prod
              intro k hk
              have hk3 : (3 : ℝ) ≤ (k : ℝ) := by
                exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).1
              have hpos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
              rw [one_le_div hpos]; linarith
            have h0 : (0 : ℝ) ≤ ∏ k ∈ S, ((k : ℝ) ^ 2 / ((k : ℝ) ^ 2 - 1)) := by
              apply Finset.prod_nonneg
              intro k hk
              have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hsub hk)).1
              have hpos : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
              positivity
            exact le_mul_of_one_le_left h0 h1
        _ ≤ 3 / 2 := by
            rw [r42_telescope M hM2]
            have hMp : (0 : ℝ) < (M : ℝ) + 1 := by positivity
            rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
    have hS_nn : 0 ≤ ∏ p ∈ S, ((1 + (p : ℝ) ^ (2 * n.factorization p)) / (p : ℝ) ^ (2 * n.factorization p)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hprod_le : ((∑ d ∈ U, d ^ 2 : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ) ≤ 771 / 512 := by
      rw [hratio, hsplit]
      have hmul := mul_le_mul h2le hS_le hS_nn (by norm_num)
      linarith
    have hn2_pos : (0 : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hn 2
    rw [div_le_div_iff₀ hn2_pos (by norm_num : (0 : ℝ) < 512)] at hprod_le
    have hreal : (512 : ℝ) * ((∑ d ∈ U, d ^ 2 : ℕ) : ℝ) ≤ (771 : ℝ) * ((n ^ 2 : ℕ) : ℝ) := by linarith
    exact_mod_cast hreal
  · intro hsum
    have hcs : (∑ d ∈ U, (d : ℤ)) ^ 2 ≤ (U.card : ℤ) * (∑ d ∈ U, (d : ℤ) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℤ)) (fun d => (d : ℤ))
      simpa using h
    have hcs_z : (((∑ d ∈ U, d) ^ 2 : ℕ) : ℤ) ≤ ((U.card * ∑ d ∈ U, d ^ 2 : ℕ) : ℤ) := by
      push_cast; exact hcs
    have hcs_nat : (∑ d ∈ U, d) ^ 2 ≤ U.card * (∑ d ∈ U, d ^ 2) := by exact_mod_cast hcs_z
    rw [hsum, hcard] at hcs_nat
    linarith
