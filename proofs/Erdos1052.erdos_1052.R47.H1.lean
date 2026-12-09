import OMAReductions.R_Erdos1052_erdos_1052_R47

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R47.H1 := by
  have hpart1 : ∀ x : ℕ, 1 ≤ x →
      let phi18 := (x ^ 3 - 1) * x ^ 3 + 1
      1 + x ^ 9 = (1 + x ^ 3) * phi18 ∧
      Nat.gcd (1 + x ^ 3) phi18 ∣ 3 ∧
      ¬ 9 ∣ phi18 ∧
      (∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ phi18 → r % 18 = 1 ∧ 19 ≤ r) ∧
      (2 ≤ x → ∃ r : ℕ, r.Prime ∧ r ∣ phi18 ∧ r % 18 = 1 ∧ 19 ≤ r) := by
    intro x hx
    set phi18 := (x ^ 3 - 1) * x ^ 3 + 1
    have hx3_ge : 1 ≤ x ^ 3 := Nat.one_le_pow 3 x (by omega)
    have hphiz : (phi18 : ℤ) = (x : ℤ) ^ 6 - (x : ℤ) ^ 3 + 1 := by
      dsimp only [phi18]; zify [hx3_ge]; ring
    have hid : 1 + x ^ 9 = (1 + x ^ 3) * phi18 := by
      have hz : ((1 + x ^ 9 : ℕ) : ℤ) = (((1 + x ^ 3) * phi18 : ℕ) : ℤ) := by
        push_cast; rw [hphiz]; ring
      exact_mod_cast hz
    have hgcd3 : Nat.gcd (1 + x ^ 3) phi18 ∣ 3 := by
      set g := Nat.gcd (1 + x ^ 3) phi18
      have hg1 : (g : ℤ) ∣ ((1 + x ^ 3 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
      have hg2 : (g : ℤ) ∣ (phi18 : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have hrel : (phi18 : ℤ) = ((1 + x ^ 3 : ℕ) : ℤ) * ((x : ℤ) ^ 3 - 2) + 3 := by
        rw [hphiz]; push_cast; ring
      have hg3z : (g : ℤ) ∣ 3 := by
        have := dvd_sub hg2 (hg1.mul_right ((x : ℤ) ^ 3 - 2))
        rwa [hrel, add_sub_cancel_left] at this
      exact Int.natCast_dvd_natCast.mp hg3z
    have hnot9 : ¬ 9 ∣ phi18 := by
      intro h9
      have h9z : (9 : ℤ) ∣ (phi18 : ℤ) := by exact_mod_cast h9
      have h3z : (3 : ℤ) ∣ (phi18 : ℤ) := (by decide : (3 : ℤ) ∣ 9).trans h9z
      set y : ℤ := (x : ℤ) ^ 3
      have h3y : (3 : ℤ) ∣ y + 1 := by
        have hmod : (phi18 : ℤ) = (y + 1) * (y - 2) + 3 := by rw [hphiz]; dsimp only [y]; ring
        have : (y % 3) = 0 ∨ (y % 3) = 1 ∨ (y % 3) = 2 := by omega
        obtain ⟨t, ht⟩ := h3z
        rcases this with h | h | h
        · have : y = 3 * (y / 3) := by omega
          rw [this] at hmod; ring_nf at hmod; omega
        · have : y = 3 * (y / 3) + 1 := by omega
          rw [this] at hmod; ring_nf at hmod; omega
        · omega
      obtain ⟨k, hk⟩ := h3y
      have hy : y = 3 * k - 1 := by linarith
      have hval : (phi18 : ℤ) = 3 * (3 * k ^ 2 - 3 * k + 1) := by
        rw [hphiz]; have hy2 : (x : ℤ) ^ 6 = y ^ 2 := by dsimp only [y]; ring
        rw [hy2, hy]; ring
      obtain ⟨t, ht⟩ := h9z
      have h3t : 3 * t = 3 * k ^ 2 - 3 * k + 1 := by linarith
      omega
    have hmod18 : ∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ phi18 → r % 18 = 1 ∧ 19 ≤ r := by
      intro r hr hr3 hrd
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        have h2z : (2 : ℤ) ∣ (phi18 : ℤ) := by exact_mod_cast hrd
        set k := (x : ℤ) / 2
        have : (x : ℤ) % 2 = 0 ∨ (x : ℤ) % 2 = 1 := by omega
        rcases this with h0 | h1
        · have hx2k : (x : ℤ) = 2 * k := by omega
          rw [hx2k] at hphiz
          have hodd : (phi18 : ℤ) = 2 * (32 * k ^ 6 - 4 * k ^ 3) + 1 := by rw [hphiz]; ring
          obtain ⟨t, ht⟩ := h2z; omega
        · have hx2k : (x : ℤ) = 2 * k + 1 := by omega
          rw [hx2k] at hphiz
          have hodd : (phi18 : ℤ) = 2 * (32 * k ^ 6 + 96 * k ^ 5 + 120 * k ^ 4 + 76 * k ^ 3 + 24 * k ^ 2 + 3 * k) + 1 := by rw [hphiz]; ring
          obtain ⟨t, ht⟩ := h2z; omega
      haveI : Fact r.Prime := ⟨hr⟩
      have hpoly : (x : ZMod r) ^ 6 - (x : ZMod r) ^ 3 + 1 = 0 := by
        have hz : ((phi18 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff phi18 r).mpr hrd
        have hz' : ((phi18 : ℤ) : ZMod r) = 0 := by simpa using hz
        rw [hphiz] at hz'; push_cast at hz'; exact hz'
      have hpow9 : (-(x : ZMod r)) ^ 9 = 1 := by linear_combination -((x : ZMod r) ^ 3 + 1) * hpoly
      have hne0 : (-(x : ZMod r)) ≠ 0 := by intro h0; rw [h0] at hpow9; norm_num at hpow9
      have hne3 : (-(x : ZMod r)) ^ 3 ≠ 1 := by
        intro h1
        have hx3 : (x : ZMod r) ^ 3 = -1 := by linear_combination -h1
        have h30 : (3 : ZMod r) = 0 := by
          have : (x : ZMod r) ^ 6 = ((x : ZMod r) ^ 3) ^ 2 := by ring
          rw [this, hx3] at hpoly; linear_combination hpoly
        exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using h30)))
      let u : (ZMod r)ˣ := Units.mk0 (-(x : ZMod r)) hne0
      have hu9 : u ^ 9 = 1 := by ext; simpa [u] using hpow9
      have hu3 : u ^ 3 ≠ 1 := by intro h; apply hne3; simpa [u] using congrArg Units.val h
      have hord : orderOf u = 9 := by
        have hdvd := orderOf_dvd_of_pow_eq_one hu9
        have hle : orderOf u ≤ 9 := Nat.le_of_dvd (by decide) hdvd
        have hpos : 0 < orderOf u := orderOf_pos u
        have hne3d : ¬ orderOf u ∣ 3 := fun h => hu3 (orderOf_dvd_iff_pow_eq_one.mp h)
        interval_cases h : orderOf u <;> simp_all
      have h9dvd : 9 ∣ r - 1 := by
        have hd := orderOf_dvd_card (x := u)
        rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hr] at hd
        exact hd
      have hrodd : r % 2 = 1 := by
        rcases hr.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hr2
        · exact hodd
      have hrm18 : r % 18 = 1 := by have := hr.two_le; omega
      have hr19 : 19 ≤ r := by have := hr.two_le; omega
      exact ⟨hrm18, hr19⟩
    refine ⟨hid, hgcd3, hnot9, hmod18, fun hx2 => ?_⟩
    have hphi_ge : 57 ≤ phi18 := by
      have h8 : 8 ≤ x ^ 3 := by
        have : 2 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hx2 3
        omega
      have h7 : 7 ≤ x ^ 3 - 1 := by omega
      dsimp only [phi18]; nlinarith
    set q := phi18 / 3 ^ (phi18.factorization 3)
    have hq_mul : 3 ^ (phi18.factorization 3) * q = phi18 :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd phi18 3)
    have hv3_le : phi18.factorization 3 ≤ 1 := by
      by_contra hgt
      have : 3 ^ 2 ∣ 3 ^ phi18.factorization 3 := Nat.pow_dvd_pow 3 (by omega)
      exact hnot9 (this.trans (Nat.ordProj_dvd phi18 3))
    have h3le : 3 ^ (phi18.factorization 3) ≤ 3 := by
      calc 3 ^ phi18.factorization 3 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hv3_le
        _ = 3 := by norm_num
    have hq2 : 2 ≤ q := by nlinarith
    have hq3 : ¬ 3 ∣ q := Nat.not_dvd_ordCompl Nat.prime_three (by omega)
    let r := q.minFac
    have hrp : r.Prime := Nat.minFac_prime (by omega)
    have hrq : r ∣ q := Nat.minFac_dvd q
    have hrphi : r ∣ phi18 := hrq.trans ⟨3 ^ phi18.factorization 3, by linarith⟩
    have hrne3 : r ≠ 3 := fun h => hq3 (h ▸ hrq)
    obtain ⟨hrm, hr19⟩ := hmod18 r hrp hrne3 hrphi
    exact ⟨r, hrp, hrphi, hrm, hr19⟩
  refine ⟨hpart1, ?_⟩
  intro n hn hprod p hp h9p
  have hn0 : n ≠ 0 := hn.ne'
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he1 : 1 ≤ n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk⟩ := h9p
  have hk1 : 1 ≤ k := by omega
  set x := p ^ k
  have hx2 : 2 ≤ x := by
    have hpk : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hpp.pos hk1
    rw [pow_one] at hpk
    exact le_trans hpp.two_le hpk
  obtain ⟨hid, _, _, _, hex⟩ := hpart1 x (by omega)
  obtain ⟨r, hrp, hrphi, hrm, hr19⟩ := hex hx2
  have hpeq : 1 + p ^ n.factorization p = 1 + x ^ 9 := by
    rw [hk]; dsimp only [x]; rw [pow_mul]; ring
  have hr1pe : r ∣ 1 + p ^ n.factorization p := by
    rw [hpeq, hid]; exact hrphi.trans (dvd_mul_left _ _)
  have hr2n : r ∣ 2 * n := hr1pe.trans (by rw [← hprod]; exact Finset.dvd_prod_of_mem _ hp)
  have hcop : Nat.Coprime r 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro ⟨t, ht⟩; omega
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hrp, hcop.dvd_of_dvd_mul_left hr2n, hn0⟩, hrm, hr19, hr1pe⟩
