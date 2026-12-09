import OMAReductions.R_Erdos1052_erdos_1052_R41

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R41.H1 := by
  have hpart1 : ∀ x : ℕ, 1 ≤ x →
      1 + x ^ 6 = (1 + x ^ 2) * (x ^ 4 - x ^ 2 + 1) ∧
      (x ^ 4 - x ^ 2 + 1) % 3 = 1 ∧
      Nat.Coprime (1 + x ^ 2) (x ^ 4 - x ^ 2 + 1) ∧
      (∀ r : ℕ, r.Prime → r ∣ x ^ 4 - x ^ 2 + 1 → r % 12 = 1) ∧
      (2 ≤ x → ∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₂.Prime ∧ r₁ ≠ r₂ ∧
        r₁ ∣ x ^ 4 - x ^ 2 + 1 ∧ r₂ ∣ 1 + x ^ 2 ∧ r₁ % 12 = 1 ∧ r₂ % 4 = 1) := by
    intro x hx
    have hle : x ^ 2 ≤ x ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hid : 1 + x ^ 6 = (1 + x ^ 2) * (x ^ 4 - x ^ 2 + 1) := by zify [hle]; ring
    have hmod3 : (x ^ 4 - x ^ 2 + 1) % 3 = 1 := by
      have hz : ((x ^ 4 - x ^ 2 + 1 : ℕ) : ℤ) = (x : ℤ) ^ 4 - (x : ℤ) ^ 2 + 1 := by zify [hle]
      have h3 : ((x : ℤ) ^ 4 - (x : ℤ) ^ 2 + 1) % 3 = 1 := by
        have hxr : (x : ℤ) % 3 = 0 ∨ (x : ℤ) % 3 = 1 ∨ (x : ℤ) % 3 = 2 := by omega
        set q := (x : ℤ) / 3
        set r := (x : ℤ) % 3
        have hxq : (x : ℤ) = 3 * q + r := by omega
        have hdiff : ((3 * q + r) ^ 4 - (3 * q + r) ^ 2 + 1) - (r ^ 4 - r ^ 2 + 1) =
            3 * (27 * q ^ 4 + 36 * q ^ 3 * r + 18 * q ^ 2 * r ^ 2 - 3 * q ^ 2 + 4 * q * r ^ 3 - 2 * q * r) := by ring
        rw [hxq]
        rcases hxr with hr | hr | hr <;> rw [hr] at hdiff ⊢ <;> omega
      omega
    have hcop : Nat.Coprime (1 + x ^ 2) (x ^ 4 - x ^ 2 + 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd (1 + x ^ 2) (x ^ 4 - x ^ 2 + 1)
      have hg1 : g ∣ 1 + x ^ 2 := Nat.gcd_dvd_left _ _
      have hg2 : g ∣ x ^ 4 - x ^ 2 + 1 := Nat.gcd_dvd_right _ _
      have hg3 : g ∣ 3 := by
        have hrel : (x ^ 4 - x ^ 2 + 1) + 2 * (1 + x ^ 2) = x ^ 2 * (1 + x ^ 2) + 3 := by
          zify [hle]; ring
        have hdL : g ∣ x ^ 2 * (1 + x ^ 2) + 3 := by
          rw [← hrel]; exact Nat.dvd_add hg2 (hg1.mul_left 2)
        exact (Nat.dvd_add_right (hg1.mul_left (x ^ 2))).mp hdL
      rcases (Nat.dvd_prime Nat.prime_three).mp hg3 with h1 | h3
      · exact h1
      · rw [h3] at hg2; omega
    have hmod12 : ∀ r : ℕ, r.Prime → r ∣ x ^ 4 - x ^ 2 + 1 → r % 12 = 1 := by
      intro r hr hrd
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        have hodd : (x ^ 4 - x ^ 2 + 1) % 2 = 1 := by
          have hz : ((x ^ 4 - x ^ 2 + 1 : ℕ) : ℤ) = (x : ℤ) ^ 4 - (x : ℤ) ^ 2 + 1 := by zify [hle]
          set q := (x : ℤ) / 2
          have hxr : (x : ℤ) % 2 = 0 ∨ (x : ℤ) % 2 = 1 := by omega
          rcases hxr with h0 | h1
          · have hxq : (x : ℤ) = 2 * q := by omega
            rw [hxq] at hz; ring_nf at hz; omega
          · have hxq : (x : ℤ) = 2 * q + 1 := by omega
            rw [hxq] at hz; ring_nf at hz; omega
        obtain ⟨k, hk⟩ := hrd; omega
      have hr3 : r ≠ 3 := by intro h3; subst h3; omega
      haveI : Fact r.Prime := ⟨hr⟩
      have hpoly : (x : ZMod r) ^ 4 - (x : ZMod r) ^ 2 + 1 = 0 := by
        have hz : ((x ^ 4 - x ^ 2 + 1 : ℕ) : ZMod r) = 0 :=
          (ZMod.natCast_eq_zero_iff (x ^ 4 - x ^ 2 + 1) r).mpr hrd
        have heq : ((x ^ 4 - x ^ 2 + 1 : ℕ) : ℤ) = (x : ℤ) ^ 4 - (x : ℤ) ^ 2 + 1 := by zify [hle]
        have hz' : (((x ^ 4 - x ^ 2 + 1 : ℕ) : ℤ) : ZMod r) = 0 := by simpa using hz
        rw [heq] at hz'; push_cast at hz'; exact hz'
      have hx6 : (x : ZMod r) ^ 6 = -1 := by linear_combination ((x : ZMod r) ^ 2 + 1) * hpoly
      have hx_ne0 : (x : ZMod r) ≠ 0 := by intro h0; rw [h0] at hx6; norm_num at hx6
      let u : (ZMod r)ˣ := Units.mk0 (x : ZMod r) hx_ne0
      have hu6 : u ^ 6 = -1 := by ext; simpa [u] using hx6
      have hu12 : u ^ 12 = 1 := by
        calc u ^ 12 = (u ^ 6) ^ 2 := by rw [← pow_mul]
          _ = (-1) ^ 2 := by rw [hu6]
          _ = 1 := by simp
      have hneg1_ne1 : (-1 : ZMod r) ≠ 1 := by
        intro h
        have h20 : (2 : ZMod r) = 0 := by linear_combination -h
        exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h20)))
      have hu6_ne1 : u ^ 6 ≠ 1 := by
        intro h; apply hneg1_ne1
        have := congrArg Units.val h; rw [hu6] at this; simpa using this
      have hu4_ne1 : u ^ 4 ≠ 1 := by
        intro h
        have hx4 : (x : ZMod r) ^ 4 = 1 := by simpa [u] using congrArg Units.val h
        have hx2 : (x : ZMod r) ^ 2 = 2 := by linear_combination hx4 - hpoly
        have h30 : (3 : ZMod r) = 0 := by linear_combination hx4 - ((x : ZMod r) ^ 2 + 2) * hx2
        exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using h30)))
      have hord : orderOf u = 12 := by
        have hdvd := orderOf_dvd_of_pow_eq_one hu12
        have hle12 : orderOf u ≤ 12 := Nat.le_of_dvd (by decide) hdvd
        have hpos : 0 < orderOf u := orderOf_pos u
        have hne6 : ¬ orderOf u ∣ 6 := fun h => hu6_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
        have hne4 : ¬ orderOf u ∣ 4 := fun h => hu4_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
        interval_cases h : orderOf u <;> simp_all
      have h12dvd : 12 ∣ r - 1 := by
        have hd := orderOf_dvd_card (x := u)
        rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hr] at hd
        exact hd
      have hrge : 2 ≤ r := hr.two_le
      omega
    refine ⟨hid, hmod3, hcop, hmod12, fun hx2 => ?_⟩
    set M := x ^ 4 - x ^ 2 + 1
    have hM2 : 2 ≤ M := by
      dsimp only [M]
      have h1 : 4 ≤ x ^ 2 := by nlinarith
      have h2 : x ^ 2 + 1 ≤ x ^ 4 := by nlinarith [show x ^ 4 = x ^ 2 * x ^ 2 by ring]
      omega
    let r₁ := M.minFac
    have hr1p : r₁.Prime := Nat.minFac_prime (by omega)
    have hr1M : r₁ ∣ M := Nat.minFac_dvd M
    have hr1m : r₁ % 12 = 1 := hmod12 r₁ hr1p hr1M
    set q := (1 + x ^ 2) / 2 ^ ((1 + x ^ 2).factorization 2)
    have hq_mul : 2 ^ ((1 + x ^ 2).factorization 2) * q = 1 + x ^ 2 :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd (1 + x ^ 2) 2)
    have hv2_le : (1 + x ^ 2).factorization 2 ≤ 1 := by
      have hnot4 : ¬ 4 ∣ 1 + x ^ 2 := by
        have : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases this with h0 | h1
        · set k := x / 2; have : x = 2 * k := by omega
          rw [this]; intro ⟨t, ht⟩; ring_nf at ht; omega
        · set k := x / 2; have : x = 2 * k + 1 := by omega
          rw [this]; intro ⟨t, ht⟩; ring_nf at ht; omega
      by_contra hgt
      have : 2 ^ 2 ∣ 2 ^ (1 + x ^ 2).factorization 2 := Nat.pow_dvd_pow 2 (by omega)
      exact hnot4 (this.trans (Nat.ordProj_dvd (1 + x ^ 2) 2))
    have h2le : 2 ^ ((1 + x ^ 2).factorization 2) ≤ 2 := by
      calc 2 ^ (1 + x ^ 2).factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hv2_le
        _ = 2 := by norm_num
    have hq2 : 2 ≤ q := by nlinarith
    have hqodd : ¬ 2 ∣ q := Nat.not_dvd_ordCompl Nat.prime_two (by positivity)
    let r₂ := q.minFac
    have hr2p : r₂.Prime := Nat.minFac_prime (by omega)
    have hr2q : r₂ ∣ q := Nat.minFac_dvd q
    have hr2_1x2 : r₂ ∣ 1 + x ^ 2 := hr2q.trans ⟨2 ^ (1 + x ^ 2).factorization 2, by linarith⟩
    have hr2ne2 : r₂ ≠ 2 := fun h => hqodd (h ▸ hr2q)
    have hr2m : r₂ % 4 = 1 := by
      haveI : Fact r₂.Prime := ⟨hr2p⟩
      have hsq : IsSquare (-1 : ZMod r₂) := by
        refine ⟨(x : ZMod r₂), ?_⟩
        have hz : ((1 + x ^ 2 : ℕ) : ZMod r₂) = 0 :=
          (ZMod.natCast_eq_zero_iff (1 + x ^ 2) r₂).mpr hr2_1x2
        push_cast at hz; rw [← sq]; linear_combination -hz
      have hne3 : r₂ % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
      have hrodd : r₂ % 2 = 1 := by
        rcases hr2p.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hr2ne2
        · exact hodd
      omega
    have hrne : r₁ ≠ r₂ := by
      intro heq
      have h1 : r₁ ∣ 1 := by
        have := Nat.dvd_gcd (heq ▸ hr2_1x2) hr1M
        rwa [hcop.gcd_eq_one] at this
      exact hr1p.not_dvd_one h1
    exact ⟨r₁, r₂, hr1p, hr2p, hrne, hr1M, hr2_1x2, hr1m, hr2m⟩
  refine ⟨hpart1, ?_⟩
  intro n hn hprod p hp h6p
  have hn0 : n ≠ 0 := hn.ne'
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he1 : 1 ≤ n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk⟩ := h6p
  have hk1 : 1 ≤ k := by omega
  set x := p ^ k
  have hx2 : 2 ≤ x := by
    have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hpp.pos hk1
    rw [pow_one] at h1
    have h2 := hpp.two_le
    dsimp only [x]; omega
  obtain ⟨hid, _, _, _, hdual⟩ := hpart1 x (by omega)
  obtain ⟨r₁, r₂, hr1p, hr2p, hrne, hr1M, hr2B, hr1m, hr2m⟩ := hdual hx2
  have hpeq : 1 + p ^ n.factorization p = 1 + x ^ 6 := by
    rw [hk]; dsimp only [x]; rw [pow_mul]; ring
  have hr12_dvd : r₁ * r₂ ∣ 1 + p ^ n.factorization p := by
    rw [hpeq, hid, mul_comm]
    exact mul_dvd_mul hr2B hr1M
  have h1pe_dvd : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← hprod]; exact Finset.dvd_prod_of_mem _ hp
  have hmem : ∀ r : ℕ, r.Prime → r % 2 = 1 → r ∣ 1 + p ^ n.factorization p → r ∈ n.primeFactors := by
    intro r hr hro hrd
    rw [Nat.mem_primeFactors]
    refine ⟨hr, ?_, hn0⟩
    have hcop2 : Nat.Coprime r 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro ⟨t, ht⟩; omega
    exact hcop2.dvd_of_dvd_mul_left (hrd.trans h1pe_dvd)
  have hr1_13 : 13 ≤ r₁ := by have := hr1p.two_le; omega
  exact ⟨r₁, hmem r₁ hr1p (by omega) ((dvd_mul_right r₁ r₂).trans hr12_dvd),
    r₂, hmem r₂ hr2p (by omega) ((dvd_mul_left r₂ r₁).trans hr12_dvd),
    hrne, hr1m, hr1_13, hr2m, hr12_dvd⟩
