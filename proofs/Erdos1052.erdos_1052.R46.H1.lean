import OMAReductions.R_Erdos1052_erdos_1052_R46

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R46.H1 := by
  have hpart1 : ∀ x : ℕ, 1 ≤ x →
      let phi14 := (x - 1) * (x ^ 5 + x ^ 3 + x) + 1
      1 + x ^ 7 = (1 + x) * phi14 ∧
      Nat.gcd (1 + x) phi14 ∣ 7 ∧
      ¬ 49 ∣ phi14 ∧
      (∀ r : ℕ, r.Prime → r ≠ 7 → r ∣ phi14 → r % 14 = 1 ∧ 29 ≤ r) ∧
      (2 ≤ x → ∃ r : ℕ, r.Prime ∧ r ∣ phi14 ∧ r % 14 = 1 ∧ 29 ≤ r) := by
    intro x hx
    set phi14 := (x - 1) * (x ^ 5 + x ^ 3 + x) + 1
    have hphiz : (phi14 : ℤ) = (x : ℤ) ^ 6 - (x : ℤ) ^ 5 + (x : ℤ) ^ 4 - (x : ℤ) ^ 3 + (x : ℤ) ^ 2 - (x : ℤ) + 1 := by
      dsimp only [phi14]; zify [hx]; ring
    have hid : 1 + x ^ 7 = (1 + x) * phi14 := by
      have hz : ((1 + x ^ 7 : ℕ) : ℤ) = (((1 + x) * phi14 : ℕ) : ℤ) := by
        push_cast; rw [hphiz]; ring
      exact_mod_cast hz
    have hgcd7 : Nat.gcd (1 + x) phi14 ∣ 7 := by
      set g := Nat.gcd (1 + x) phi14
      have hg1 : ((g : ℤ)) ∣ ((1 + x : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
      have hg2 : ((g : ℤ)) ∣ (phi14 : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
      have hrel : (phi14 : ℤ) = ((1 + x : ℕ) : ℤ) * ((x : ℤ) ^ 5 - 2 * (x : ℤ) ^ 4 + 3 * (x : ℤ) ^ 3 -
          4 * (x : ℤ) ^ 2 + 5 * (x : ℤ) - 6) + 7 := by
        rw [hphiz]; push_cast; ring
      have hg7z : (g : ℤ) ∣ 7 := by
        have := dvd_sub hg2 (hg1.mul_right ((x : ℤ) ^ 5 - 2 * (x : ℤ) ^ 4 + 3 * (x : ℤ) ^ 3 - 4 * (x : ℤ) ^ 2 + 5 * (x : ℤ) - 6))
        rwa [hrel, add_sub_cancel_left] at this
      exact Int.natCast_dvd_natCast.mp hg7z
    have hnot49 : ¬ 49 ∣ phi14 := by
      intro h49
      have h7phi : 7 ∣ phi14 := (by decide : 7 ∣ 49).trans h49
      have h7x : 7 ∣ 1 + x := by
        have h49z : (49 : ℤ) ∣ (phi14 : ℤ) := by exact_mod_cast h49
        have h7z : (7 : ℤ) ∣ (phi14 : ℤ) := by exact_mod_cast h7phi
        have hxr : (x : ℤ) % 7 = 0 ∨ (x : ℤ) % 7 = 1 ∨ (x : ℤ) % 7 = 2 ∨ (x : ℤ) % 7 = 3 ∨
            (x : ℤ) % 7 = 4 ∨ (x : ℤ) % 7 = 5 ∨ (x : ℤ) % 7 = 6 := by omega
        set q := (x : ℤ) / 7
        set r := (x : ℤ) % 7
        have hxq : (x : ℤ) = 7 * q + r := by omega
        have hmod : (phi14 : ℤ) % 7 = (r ^ 6 - r ^ 5 + r ^ 4 - r ^ 3 + r ^ 2 - r + 1) % 7 := by
          rw [hphiz, hxq]
          have : (7 * q + r) ^ 6 - (7 * q + r) ^ 5 + (7 * q + r) ^ 4 - (7 * q + r) ^ 3 +
              (7 * q + r) ^ 2 - (7 * q + r) + 1 - (r ^ 6 - r ^ 5 + r ^ 4 - r ^ 3 + r ^ 2 - r + 1) =
              7 * (q * ((7 * q + r) ^ 5 + r * (7 * q + r) ^ 4 + r ^ 2 * (7 * q + r) ^ 3 + r ^ 3 * (7 * q + r) ^ 2 +
                r ^ 4 * (7 * q + r) + r ^ 5 - ((7 * q + r) ^ 4 + r * (7 * q + r) ^ 3 + r ^ 2 * (7 * q + r) ^ 2 +
                r ^ 3 * (7 * q + r) + r ^ 4) + ((7 * q + r) ^ 3 + r * (7 * q + r) ^ 2 + r ^ 2 * (7 * q + r) + r ^ 3) -
                ((7 * q + r) ^ 2 + r * (7 * q + r) + r ^ 2) + (7 * q + r + r) - 1)) := by ring
          omega
        have h0 : (phi14 : ℤ) % 7 = 0 := Int.emod_eq_zero_of_dvd h7z
        rcases hxr with h | h | h | h | h | h | h
        · rw [h] at hmod; omega
        · rw [h] at hmod; omega
        · rw [h] at hmod; omega
        · rw [h] at hmod; omega
        · rw [h] at hmod; omega
        · rw [h] at hmod; omega
        · omega
      obtain ⟨k, hk⟩ := h7x
      have hxz : (x : ℤ) = 7 * (k : ℤ) - 1 := by omega
      have hval : (phi14 : ℤ) = 7 * (16807 * (k : ℤ) ^ 6 - 16807 * (k : ℤ) ^ 5 + 7203 * (k : ℤ) ^ 4 -
          1715 * (k : ℤ) ^ 3 + 245 * (k : ℤ) ^ 2 - 21 * (k : ℤ) + 1) := by
        rw [hphiz, hxz]; ring
      have h49z : (49 : ℤ) ∣ (phi14 : ℤ) := by exact_mod_cast h49
      obtain ⟨t, ht⟩ := h49z
      have h7t : 7 * t = 16807 * (k : ℤ) ^ 6 - 16807 * (k : ℤ) ^ 5 + 7203 * (k : ℤ) ^ 4 -
          1715 * (k : ℤ) ^ 3 + 245 * (k : ℤ) ^ 2 - 21 * (k : ℤ) + 1 := by linarith
      omega
    have hmod14 : ∀ r : ℕ, r.Prime → r ≠ 7 → r ∣ phi14 → r % 14 = 1 ∧ 29 ≤ r := by
      intro r hr hr7 hrd
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        have h2z : (2 : ℤ) ∣ (phi14 : ℤ) := by exact_mod_cast hrd
        set k := (x : ℤ) / 2
        have : (x : ℤ) % 2 = 0 ∨ (x : ℤ) % 2 = 1 := by omega
        rcases this with h0 | h1
        · have : (x : ℤ) = 2 * k := by omega
          rw [this] at hphiz; ring_nf at hphiz; obtain ⟨t, ht⟩ := h2z; omega
        · have : (x : ℤ) = 2 * k + 1 := by omega
          rw [this] at hphiz; ring_nf at hphiz; obtain ⟨t, ht⟩ := h2z; omega
      haveI : Fact r.Prime := ⟨hr⟩
      have hpoly : (x : ZMod r) ^ 6 - (x : ZMod r) ^ 5 + (x : ZMod r) ^ 4 - (x : ZMod r) ^ 3 +
          (x : ZMod r) ^ 2 - (x : ZMod r) + 1 = 0 := by
        have hz : ((phi14 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff phi14 r).mpr hrd
        have hz' : ((phi14 : ℤ) : ZMod r) = 0 := by simpa using hz
        rw [hphiz] at hz'; push_cast at hz'; exact hz'
      have hpow7 : (-(x : ZMod r)) ^ 7 = 1 := by linear_combination -((x : ZMod r) + 1) * hpoly
      have hne0 : (-(x : ZMod r)) ≠ 0 := by intro h0; rw [h0] at hpow7; norm_num at hpow7
      have hne1 : (-(x : ZMod r)) ≠ 1 := by
        intro h1
        have hx1 : (x : ZMod r) = -1 := by linear_combination -h1
        rw [hx1] at hpoly
        have h70 : (7 : ZMod r) = 0 := by linear_combination hpoly
        have hr_dvd_7 : r ∣ 7 := (ZMod.natCast_eq_zero_iff 7 r).mp (by simpa using h70)
        exact hr7 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp hr_dvd_7)
      let u : (ZMod r)ˣ := Units.mk0 (-(x : ZMod r)) hne0
      have hu7 : u ^ 7 = 1 := by ext; simpa [u] using hpow7
      have hu1 : u ≠ 1 := by intro h; apply hne1; exact congrArg Units.val h
      have hord : orderOf u = 7 := by
        have hdvd := orderOf_dvd_of_pow_eq_one hu7
        rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd with h1 | h7
        · exact absurd (orderOf_eq_one_iff.mp h1) hu1
        · exact h7
      have h7dvd : 7 ∣ r - 1 := by
        have hd := orderOf_dvd_card (x := u)
        rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hr] at hd
        exact hd
      have hrodd : r % 2 = 1 := by
        rcases hr.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hr2
        · exact hodd
      have hrm14 : r % 14 = 1 := by have := hr.two_le; omega
      have hr29 : 29 ≤ r := by
        by_contra hlt
        have hr_cases : r = 15 := by have := hr.two_le; omega
        rw [hr_cases] at hr; exact absurd hr (by decide)
      exact ⟨hrm14, hr29⟩
    refine ⟨hid, hgcd7, hnot49, hmod14, fun hx2 => ?_⟩
    have hphi_ge : 43 ≤ phi14 := by
      have : (43 : ℤ) ≤ (phi14 : ℤ) := by
        rw [hphiz]
        have hx' : (2 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx2
        nlinarith [sq_nonneg ((x : ℤ) - 2), sq_nonneg ((x : ℤ) ^ 2 - 4)]
      exact_mod_cast this
    set q := phi14 / 7 ^ (phi14.factorization 7)
    have hq_mul : 7 ^ (phi14.factorization 7) * q = phi14 :=
      Nat.mul_div_cancel' (Nat.ordProj_dvd phi14 7)
    have hv7_le : phi14.factorization 7 ≤ 1 := by
      by_contra hgt
      have : 7 ^ 2 ∣ 7 ^ phi14.factorization 7 := Nat.pow_dvd_pow 7 (by omega)
      exact hnot49 (this.trans (Nat.ordProj_dvd phi14 7))
    have h7le : 7 ^ (phi14.factorization 7) ≤ 7 := by
      calc 7 ^ phi14.factorization 7 ≤ 7 ^ 1 := Nat.pow_le_pow_right (by decide) hv7_le
        _ = 7 := by norm_num
    have hq2 : 2 ≤ q := by nlinarith
    have hq7 : ¬ 7 ∣ q := Nat.not_dvd_ordCompl (by decide : Nat.Prime 7) (by omega)
    let r := q.minFac
    have hrp : r.Prime := Nat.minFac_prime (by omega)
    have hrq : r ∣ q := Nat.minFac_dvd q
    have hrphi : r ∣ phi14 := hrq.trans ⟨7 ^ phi14.factorization 7, by linarith⟩
    have hrne7 : r ≠ 7 := fun h => hq7 (h ▸ hrq)
    obtain ⟨hrm, hr29⟩ := hmod14 r hrp hrne7 hrphi
    exact ⟨r, hrp, hrphi, hrm, hr29⟩
  refine ⟨hpart1, ?_⟩
  intro n hn hprod p hp h7p
  have hn0 : n ≠ 0 := hn.ne'
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have he1 : 1 ≤ n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk⟩ := h7p
  have hk1 : 1 ≤ k := by omega
  set x := p ^ k
  have hx2 : 2 ≤ x := by
    have hpk : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hpp.pos hk1
    rw [pow_one] at hpk
    exact le_trans hpp.two_le hpk
  obtain ⟨hid, _, _, _, hex⟩ := hpart1 x (by omega)
  obtain ⟨r, hrp, hrphi, hrm, hr29⟩ := hex hx2
  have hpeq : 1 + p ^ n.factorization p = 1 + x ^ 7 := by
    rw [hk]; dsimp only [x]; rw [pow_mul]; ring
  have hr1pe : r ∣ 1 + p ^ n.factorization p := by
    rw [hpeq, hid]; exact hrphi.trans (dvd_mul_left _ _)
  have hr2n : r ∣ 2 * n := hr1pe.trans (by rw [← hprod]; exact Finset.dvd_prod_of_mem _ hp)
  have hcop : Nat.Coprime r 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro ⟨t, ht⟩; omega
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hrp, hcop.dvd_of_dvd_mul_left hr2n, hn0⟩, hrm, hr29, hr1pe⟩
