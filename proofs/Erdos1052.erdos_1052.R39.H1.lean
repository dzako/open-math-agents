import OMAReductions.R_Erdos1052_erdos_1052_R39

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R39.H1 := by
  have hpart1 : ∀ x : ℕ, 2 ≤ x →
      1 + x ^ 5 = (1 + x) * ((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)) ∧
      ((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)).factorization 5 = (if x % 5 = 4 then 1 else 0) ∧
      (∀ r : ℕ, r.Prime → r ∣ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) → r = 5 ∨ r % 10 = 1) ∧
      (∃ r : ℕ, r.Prime ∧ r ∣ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) ∧ r % 10 = 1) := by
    intro x hx
    have hle : x ^ 3 + x ≤ x ^ 4 + x ^ 2 + 1 := by
      have h1 : x ^ 3 ≤ x ^ 4 := by rw [pow_succ]; nlinarith [Nat.one_le_pow 3 x (by omega)]
      have h2 : x ≤ x ^ 2 := by rw [sq]; nlinarith
      omega
    have hid : 1 + x ^ 5 = (1 + x) * ((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)) := by
      zify [hle]; ring
    set M := (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)
    have hMz : (M : ℤ) = (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - (x : ℤ) + 1 := by
      dsimp only [M]; zify [hle]; ring
    have hv5 : M.factorization 5 = (if x % 5 = 4 then 1 else 0) := by
      split_ifs with h4
      · set k := x / 5
        have hxk : (x : ℤ) = 5 * (k : ℤ) + 4 := by omega
        have hval_z : (M : ℤ) = 5 * (125 * (k : ℤ) ^ 4 + 375 * (k : ℤ) ^ 3 + 425 * (k : ℤ) ^ 2 + 215 * (k : ℤ) + 41) := by
          rw [hMz, hxk]; ring
        set Q : ℕ := 125 * k ^ 4 + 375 * k ^ 3 + 425 * k ^ 2 + 215 * k + 41
        have hval : M = 5 * Q := by
          have : (M : ℤ) = ((5 * Q : ℕ) : ℤ) := by dsimp only [Q]; push_cast; linarith
          exact_mod_cast this
        have hnd : ¬ 5 ∣ Q := by intro ⟨t, ht⟩; dsimp only [Q] at ht; omega
        rw [hval, Nat.factorization_mul (by decide) (by dsimp only [Q]; positivity), Finsupp.add_apply,
          Nat.Prime.factorization_self (by decide : Nat.Prime 5),
          Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro h5M
        have h5z : (5 : ℤ) ∣ (M : ℤ) := by exact_mod_cast h5M
        have hmod : (M : ℤ) % 5 = 0 := Int.emod_eq_zero_of_dvd h5z
        have hxr : (x : ℤ) % 5 = 0 ∨ (x : ℤ) % 5 = 1 ∨ (x : ℤ) % 5 = 2 ∨ (x : ℤ) % 5 = 3 := by omega
        have h5r : (M : ℤ) % 5 = (((x : ℤ) % 5) ^ 4 - ((x : ℤ) % 5) ^ 3 + ((x : ℤ) % 5) ^ 2 - ((x : ℤ) % 5) + 1) % 5 := by
          have hx5 : (x : ℤ) = 5 * ((x : ℤ) / 5) + (x : ℤ) % 5 := by omega
          rw [hMz]
          conv_lhs => rw [hx5]
          set q := (x : ℤ) / 5
          set r := (x : ℤ) % 5
          have hdiff : ((5 * q + r) ^ 4 - (5 * q + r) ^ 3 + (5 * q + r) ^ 2 - (5 * q + r) + 1) -
              (r ^ 4 - r ^ 3 + r ^ 2 - r + 1) =
              5 * (125 * q ^ 4 + 100 * q ^ 3 * r - 25 * q ^ 3 + 30 * q ^ 2 * r ^ 2 - 15 * q ^ 2 * r +
                5 * q ^ 2 + 4 * q * r ^ 3 - 3 * q * r ^ 2 + 2 * q * r - q) := by ring
          omega
        rcases hxr with h | h | h | h <;> rw [h] at h5r <;> omega
    have hmod10 : ∀ r : ℕ, r.Prime → r ∣ M → r = 5 ∨ r % 10 = 1 := by
      intro r hr hrdvd
      by_cases hr5 : r = 5
      · exact Or.inl hr5
      right
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        have h2z : (2 : ℤ) ∣ (M : ℤ) := by exact_mod_cast hrdvd
        have hx2 : (x : ℤ) % 2 = 0 ∨ (x : ℤ) % 2 = 1 := by omega
        rcases hx2 with h0 | h1
        · set k := (x : ℤ) / 2
          have hxk : (x : ℤ) = 2 * k := by omega
          rw [hxk] at hMz; ring_nf at hMz; obtain ⟨t, ht⟩ := h2z; omega
        · set k := (x : ℤ) / 2
          have hxk : (x : ℤ) = 2 * k + 1 := by omega
          rw [hxk] at hMz; ring_nf at hMz; obtain ⟨t, ht⟩ := h2z; omega
      haveI : Fact r.Prime := ⟨hr⟩
      have hpoly : ((x : ZMod r) ^ 4 - (x : ZMod r) ^ 3 + (x : ZMod r) ^ 2 - (x : ZMod r) + 1) = 0 := by
        have hz : ((M : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff M r).mpr hrdvd
        have hz' : ((M : ℤ) : ZMod r) = 0 := by simpa using hz
        rw [hMz] at hz'; push_cast at hz'; exact hz'
      have hpow5 : (-(x : ZMod r)) ^ 5 = 1 := by linear_combination -((x : ZMod r) + 1) * hpoly
      have hne0 : (-(x : ZMod r)) ≠ 0 := by intro h0; rw [h0] at hpow5; norm_num at hpow5
      have hne1 : (-(x : ZMod r)) ≠ 1 := by
        intro h1
        have hx1 : (x : ZMod r) = -1 := by linear_combination -h1
        rw [hx1] at hpoly
        have h50 : (5 : ZMod r) = 0 := by linear_combination hpoly
        have hr_dvd_5 : r ∣ 5 := (ZMod.natCast_eq_zero_iff 5 r).mp (by simpa using h50)
        exact hr5 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp hr_dvd_5)
      let u : (ZMod r)ˣ := Units.mk0 (-(x : ZMod r)) hne0
      have hu5 : u ^ 5 = 1 := by ext; simpa [u] using hpow5
      have hu1 : u ≠ 1 := by intro h; apply hne1; exact congrArg Units.val h
      have hord : orderOf u = 5 := by
        have hdvd := orderOf_dvd_of_pow_eq_one hu5
        rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h1 | h5
        · exact absurd (orderOf_eq_one_iff.mp h1) hu1
        · exact h5
      have h5dvd : 5 ∣ r - 1 := by
        have hd := orderOf_dvd_card (x := u)
        rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hr] at hd
        exact hd
      have hrodd : r % 2 = 1 := by
        rcases hr.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hr2
        · exact hodd
      omega
    refine ⟨hid, hv5, hmod10, ?_⟩
    have hM11 : 11 ≤ M := by
      have : (11 : ℤ) ≤ (M : ℤ) := by
        rw [hMz]
        have hx' : (2 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx
        have hx2 : (4 : ℤ) ≤ (x : ℤ) ^ 2 := by nlinarith
        have hx3 : (8 : ℤ) ≤ (x : ℤ) ^ 3 := by nlinarith
        have h43 : (8 : ℤ) ≤ (x : ℤ) ^ 4 - (x : ℤ) ^ 3 := by
          have : (x : ℤ) ^ 4 - (x : ℤ) ^ 3 = (x : ℤ) ^ 3 * ((x : ℤ) - 1) := by ring
          nlinarith
        have h21 : (2 : ℤ) ≤ (x : ℤ) ^ 2 - (x : ℤ) := by nlinarith
        linarith
      exact_mod_cast this
    set q := M / 5 ^ (M.factorization 5)
    have hq_mul : 5 ^ (M.factorization 5) * q = M := Nat.mul_div_cancel' (Nat.ordProj_dvd M 5)
    have h5le : 5 ^ (M.factorization 5) ≤ 5 := by
      have : M.factorization 5 ≤ 1 := by rw [hv5]; split_ifs <;> omega
      calc 5 ^ M.factorization 5 ≤ 5 ^ 1 := Nat.pow_le_pow_right (by decide) this
        _ = 5 := by norm_num
    have hq2 : 2 ≤ q := by nlinarith
    have hq5 : ¬ 5 ∣ q := Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) (by omega)
    let r := q.minFac
    have hrp : r.Prime := Nat.minFac_prime (by omega)
    have hrq : r ∣ q := Nat.minFac_dvd q
    have hrM : r ∣ M := hrq.trans ⟨5 ^ M.factorization 5, by linarith⟩
    have hrne5 : r ≠ 5 := fun h => hq5 (h ▸ hrq)
    exact ⟨r, hrp, hrM, (hmod10 r hrp hrM).resolve_left hrne5⟩
  refine ⟨hpart1, ?_⟩
  intro n hn hprod ⟨p, hp, h5p⟩
  have hn0 : n ≠ 0 := hn.ne'
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he1 : 1 ≤ n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk⟩ := h5p
  have hk1 : 1 ≤ k := by omega
  set x := p ^ k
  have hx2 : 2 ≤ x := by
    have h1 : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hpp.pos hk1
    rw [pow_one] at h1
    have h2 := hpp.two_le
    dsimp only [x]; omega
  obtain ⟨hid, _, _, r, hrp, hrd, hrm⟩ := hpart1 x hx2
  have hpeq : 1 + p ^ n.factorization p = 1 + x ^ 5 := by
    rw [hk]; dsimp only [x]; rw [pow_mul]; ring
  have hr2n : r ∣ 2 * n := by
    have h1 : r ∣ 1 + p ^ n.factorization p := by
      rw [hpeq, hid]; exact hrd.trans (dvd_mul_left _ _)
    exact h1.trans (by rw [← hprod]; exact Finset.dvd_prod_of_mem _ hp)
  have hcop : Nat.Coprime r 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro ⟨t, ht⟩; omega
  have hr11 : 11 ≤ r := by
    have := hrp.two_le
    omega
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hrp, hcop.dvd_of_dvd_mul_left hr2n, hn0⟩, hrm, hr11⟩
