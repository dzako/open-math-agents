import OMAReductions.R_Erdos1052_erdos_1052_R43

private lemma r43_unitary_card (n : ℕ) (hn : 0 < n) :
    (n.divisors.filter (fun d => Nat.Coprime d (n / d))).card = 2 ^ n.primeFactors.card := by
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
    rw [← hpf_eq S₁ (Finset.mem_powerset.mp hS₁), ← hpf_eq S₂ (Finset.mem_powerset.mp hS₂), heq]
  have himg : Finset.image (fun S : Finset ℕ => ∏ p ∈ S, p ^ n.factorization p) n.primeFactors.powerset =
      n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
    ext d
    rw [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨S, hS, rfl⟩
      have hSub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
      set d1 := ∏ p ∈ S, p ^ n.factorization p
      set d2 := ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p
      have hmul : d1 * d2 = n := by rw [← hfac, mul_comm]; exact Finset.prod_sdiff hSub
      have hd1_dvd : d1 ∣ n := ⟨d2, hmul.symm⟩
      have hd1_pos : 0 < d1 := Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (hSub hp)).pos _
      have hdiv_eq : n / d1 = d2 := Nat.eq_of_mul_eq_mul_left hd1_pos (by rw [Nat.mul_div_cancel' hd1_dvd, hmul])
      refine ⟨⟨hd1_dvd, hn0⟩, ?_⟩
      rw [hdiv_eq, Nat.coprime_iff_gcd_eq_one]
      by_contra hg1
      let r := (Nat.gcd d1 d2).minFac
      have hrp : r.Prime := Nat.minFac_prime hg1
      have hrd1 : r ∣ d1 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hrd2 : r ∣ d2 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hrS : r ∈ S := by rw [← hpf_eq S hSub]; exact Nat.mem_primeFactors.mpr ⟨hrp, hrd1, hd1_pos.ne'⟩
      have hd2_pos : 0 < d2 := Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
      have hrD : r ∈ n.primeFactors \ S := by
        rw [← hpf_eq (n.primeFactors \ S) Finset.sdiff_subset]
        exact Nat.mem_primeFactors.mpr ⟨hrp, hrd2, hd2_pos.ne'⟩
      exact (Finset.mem_sdiff.mp hrD).2 hrS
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
      rw [← hnmul, Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_powerset]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R43.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  set U := n.divisors.filter (fun d => Nat.Coprime d (n / d))
  set U_low := U.filter (fun d => d ^ 2 < n)
  set U_high := U.filter (fun d => ¬ d ^ 2 < n)
  have hnsq : ∀ d ∈ U, d ^ 2 ≠ n := by
    intro d hd hsq
    have hcop : Nat.Coprime d (n / d) := (Finset.mem_filter.mp hd).2
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hdiv : n / d = d := by
      have : d * (n / d) = d * d := by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1), ← hsq, sq]
      exact Nat.eq_of_mul_eq_mul_left hd_pos this
    rw [hdiv, Nat.coprime_self] at hcop
    rw [hcop] at hsq; omega
  have hinv_mem : ∀ d ∈ U, n / d ∈ U ∧ n / (n / d) = d := by
    intro d hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hcop : Nat.Coprime d (n / d) := (Finset.mem_filter.mp hd).2
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd (by omega))
    have hnd_dvd : n / d ∣ n := ⟨d, by linarith⟩
    have hnn : n / (n / d) = d := by
      have : (n / d) * (n / (n / d)) = (n / d) * d := by rw [Nat.mul_div_cancel' hnd_dvd]; linarith
      exact Nat.eq_of_mul_eq_mul_left hnd_pos this
    refine ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hnd_dvd, hn0⟩, ?_⟩, hnn⟩
    rw [hnn]; exact hcop.symm
  have hlow_high : U_low.image (fun d => n / d) = U_high := by
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨d, hd, rfl⟩
      have hdU : d ∈ U := (Finset.mem_filter.mp hd).1
      have hdlt : d ^ 2 < n := (Finset.mem_filter.mp hd).2
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hdU).1)
      refine Finset.mem_filter.mpr ⟨(hinv_mem d hdU).1, ?_⟩
      intro hlt; nlinarith
    · intro hx
      have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
      have hxge : ¬ x ^ 2 < n := (Finset.mem_filter.mp hx).2
      have hxgt : n < x ^ 2 := lt_of_le_of_ne (not_lt.mp hxge) (hnsq x hxU).symm
      have hmul : x * (n / x) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hxU).1)
      have hnx_lt : (n / x) ^ 2 < n := by nlinarith
      exact ⟨n / x, Finset.mem_filter.mpr ⟨(hinv_mem x hxU).1, hnx_lt⟩, (hinv_mem x hxU).2⟩
  have hinj_div : Set.InjOn (fun d => n / d) (U_low : Set ℕ) := by
    intro a ha b hb heq
    have haU : a ∈ U := (Finset.mem_filter.mp ha).1
    have hbU : b ∈ U := (Finset.mem_filter.mp hb).1
    dsimp only at heq
    rw [← (hinv_mem a haU).2, ← (hinv_mem b hbU).2, heq]
  have hcard_eq : U_low.card = U_high.card := by
    rw [← hlow_high, Finset.card_image_of_injOn hinj_div]
  have hcard_sum : U_low.card + U_high.card = U.card := by
    have hdisj : Disjoint U_low U_high := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq]
  have hpf_pos : 1 ≤ n.primeFactors.card := by
    have hmin : n.minFac ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, hn0⟩
    exact Finset.card_pos.mpr ⟨_, hmin⟩
  have hU_card : U.card = 2 ^ n.primeFactors.card := r43_unitary_card n (by omega)
  have hlow_card : U_low.card = 2 ^ (n.primeFactors.card - 1) := by
    have hpow : 2 ^ n.primeFactors.card = 2 * 2 ^ (n.primeFactors.card - 1) := by
      have h1 : n.primeFactors.card = (n.primeFactors.card - 1) + 1 := by omega
      conv_lhs => rw [h1]
      rw [pow_succ]; ring
    omega
  have hsum_eq : ∑ d ∈ U, d = ∑ d ∈ U_low, (d + n / d) := by
    have hdisj : Disjoint U_low U_high := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : U_low ∪ U_high = U := Finset.filter_union_filter_not_eq _ U
    rw [← hunion, Finset.sum_union hdisj, ← hlow_high, Finset.sum_image hinj_div, Finset.sum_add_distrib]
  refine ⟨hnsq, hlow_card, hsum_eq, fun h4 hsum2n => ?_⟩
  have h1mem : 1 ∈ U_low := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩, ?_⟩, by omega⟩
    simp
  have herase_sum : ∑ d ∈ U_low.erase 1, (d + n / d) = n - 1 := by
    have hsplit : (1 + n / 1) + ∑ d ∈ U_low.erase 1, (d + n / d) = ∑ d ∈ U_low, (d + n / d) :=
      Finset.add_sum_erase U_low (fun d => d + n / d) h1mem
    rw [← hsum_eq, hsum2n, Nat.div_one] at hsplit
    omega
  have hbound : ∀ k : ℕ, 1 ≤ k → (∀ d ∈ U_low.erase 1, k ≤ d) →
      k * (n - 1) ≤ (2 ^ (n.primeFactors.card - 1) - 1) * (n + k ^ 2) := by
    intro k hk hge
    have hcard_er : (U_low.erase 1).card = 2 ^ (n.primeFactors.card - 1) - 1 := by
      rw [Finset.card_erase_of_mem h1mem, hlow_card]
    have hterm : ∀ d ∈ U_low.erase 1, k * (d + n / d) ≤ n + k ^ 2 := by
      intro d hd
      have hkd : k ≤ d := hge d hd
      have hd_low : d ∈ U_low := Finset.mem_of_mem_erase hd
      have hdU : d ∈ U := (Finset.mem_filter.mp hd_low).1
      have hdlt : d ^ 2 < n := (Finset.mem_filter.mp hd_low).2
      have hd_pos : 0 < d := by omega
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hdU).1)
      have hmul_le : d * (k * (d + n / d)) ≤ d * (n + k ^ 2) := by
        have hL : d * (k * (d + n / d)) = k * d ^ 2 + k * n := by
          calc d * (k * (d + n / d)) = k * (d * d + d * (n / d)) := by ring
            _ = k * (d ^ 2 + n) := by rw [hmul, sq]
            _ = k * d ^ 2 + k * n := by ring
        rw [hL]
        have h1 : k * d ≤ d ^ 2 := by nlinarith
        have h2 : (d - k : ℤ) * ((n : ℤ) - (k : ℤ) * (d : ℤ)) ≥ 0 := by
          have : (k : ℤ) ≤ (d : ℤ) := by exact_mod_cast hkd
          have : (k : ℤ) * (d : ℤ) ≤ (n : ℤ) := by exact_mod_cast (le_trans h1 hdlt.le)
          nlinarith
        have hz : ((k * d ^ 2 + k * n : ℕ) : ℤ) ≤ ((d * (n + k ^ 2) : ℕ) : ℤ) := by
          push_cast; linarith
        exact_mod_cast hz
      exact Nat.le_of_mul_le_mul_left hmul_le hd_pos
    calc k * (n - 1) = k * ∑ d ∈ U_low.erase 1, (d + n / d) := by rw [herase_sum]
      _ = ∑ d ∈ U_low.erase 1, k * (d + n / d) := Finset.mul_sum _ _ _
      _ ≤ ∑ _d ∈ U_low.erase 1, (n + k ^ 2) := Finset.sum_le_sum hterm
      _ = (U_low.erase 1).card * (n + k ^ 2) := by simp
      _ = (2 ^ (n.primeFactors.card - 1) - 1) * (n + k ^ 2) := by rw [hcard_er]
  have hd_ge3 : ∀ d ∈ U_low.erase 1, 3 ≤ d := by
    intro d hd
    have hdne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
    have hdU : d ∈ U := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hd)).1
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hdU).1
    by_contra hlt
    have hd2 : d = 2 := by omega
    have hcop : Nat.Coprime 2 (n / 2) := hd2 ▸ (Finset.mem_filter.mp hdU).2
    have h4n : 4 ∣ n := (by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ n.factorization 2) :
      4 ∣ 2 ^ n.factorization 2).trans (Nat.ordProj_dvd n 2)
    obtain ⟨m, hm⟩ := h4n
    have h2div : 2 ∣ n / 2 := ⟨m, by omega⟩
    have h1 : 2 ∣ 1 := by have := Nat.dvd_gcd (dvd_refl 2) h2div; rwa [hcop.gcd_eq_one] at this
    exact absurd h1 (by decide)
  refine ⟨herase_sum, hbound 3 (by decide) hd_ge3, fun hnot3 => ?_⟩
  apply hbound 5 (by decide)
  intro d hd
  have h3 : 3 ≤ d := hd_ge3 d hd
  have hdU : d ∈ U := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hd)).1
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hdU).1
  have hdne3 : d ≠ 3 := fun h3d => hnot3 (h3d ▸ hd_dvd)
  have hdne4 : d ≠ 4 := by
    intro h4d
    have hcop : Nat.Coprime 4 (n / 4) := h4d ▸ (Finset.mem_filter.mp hdU).2
    have h8n : 8 ∣ n := (by simpa using Nat.pow_dvd_pow 2 (by omega : 3 ≤ n.factorization 2) :
      8 ∣ 2 ^ n.factorization 2).trans (Nat.ordProj_dvd n 2)
    obtain ⟨m, hm⟩ := h8n
    have h2div : 2 ∣ n / 4 := ⟨m, by omega⟩
    have h1 : 2 ∣ 1 := by
      have := Nat.dvd_gcd (by decide : 2 ∣ 4) h2div
      rwa [hcop.gcd_eq_one] at this
    exact absurd h1 (by decide)
  omega
