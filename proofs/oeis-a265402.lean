import OMAStatements.S_oeis_a265402

/-
References:
- Chai Wah Wu, OEIS A265402 conjecture (2026), https://oeis.org/A265402
- Chai Wah Wu, Computing the Greatest Common Divisor of Binomial Coefficients C(mn,mk),
  CONTACT 7(4) (2026), https://doi.org/10.70013/c792j2mn
- Michel Laurent, Linear forms in two logarithms and interpolation determinants,
  Acta Arith. 66 (1994), 181-199 (interpolation determinant method adapted here with real Taylor remainders)
- Left to Solve problem page and community reductions/notes (reductions/oeis-a265402.R1.lean and
  NOELOO6 Giuga/mod-3/3-mod-4 desk notes on https://lefttosolve.com/p/oeis-a265402)
-/

-- ==================== Step1_Kummer.lean ====================

namespace OMA.A265402.Step1

lemma gcd_dvd_two (n : ℕ) (hn : 2 ≤ n) :
    (Finset.Icc 1 (n - 1)).gcd (fun k => (2 * n).choose (2 * k)) ∣ n * (2 * n - 1) := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
  have h := Finset.gcd_dvd (f := fun k => (2 * n).choose (2 * k)) h1
  have hc : (2 * n).choose (2 * 1) = n * (2 * n - 1) := by
    rw [Nat.choose_two_right]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : 2 * (m + 1) * (2 * (m + 1) - 1) = 2 * ((m + 1) * (2 * (m + 1) - 1)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  simpa [hc] using h

lemma prime_dvd_choose_of_pow (n q e k : ℕ) (hq : q.Prime) (he : q ^ e = 2 * n - 1)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) : q ∣ (2 * n).choose (2 * k) := by
  have hn2 : 2 * n = q ^ e + 1 := by omega
  have hk : 2 * k = (2 * k - 1) + 1 := by omega
  rw [hn2, hk, Nat.choose_succ_succ]
  apply dvd_add
  · exact hq.dvd_choose_pow (by omega) (by omega)
  · apply hq.dvd_choose_pow (by omega)
    intro h
    omega

lemma not_isPrimePow_of_gcd_eq (n : ℕ) (hn : 2 ≤ n)
    (hG : (Finset.Icc 1 (n - 1)).gcd (fun k => (2 * n).choose (2 * k)) = n) :
    ¬ IsPrimePow (2 * n - 1) := by
  rw [isPrimePow_nat_iff]
  rintro ⟨q, e, hq, he0, he⟩
  have hqG : q ∣ (Finset.Icc 1 (n - 1)).gcd (fun k => (2 * n).choose (2 * k)) := by
    apply Finset.dvd_gcd
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact prime_dvd_choose_of_pow n q e k hq he hk.1 hk.2
  rw [hG] at hqG
  have hqm : q ∣ 2 * n - 1 := by rw [← he]; exact dvd_pow_self q (by omega)
  have h2n : q ∣ 2 * n := Dvd.dvd.mul_left hqG 2
  have : q ∣ 2 * n - (2 * n - 1) := Nat.dvd_sub h2n hqm
  rw [show 2 * n - (2 * n - 1) = 1 by omega] at this
  exact hq.one_lt.ne' (Nat.dvd_one.mp this)

lemma choose_identity (n j : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j) :
    2 * n * (2 * n - 1).choose (j - 1) = (2 * n).choose j * j := by
  have := Nat.add_one_mul_choose_eq (2 * n - 1) (j - 1)
  rwa [show 2 * n - 1 + 1 = 2 * n by omega, show j - 1 + 1 = j by omega] at this

lemma choose_pow_mul_modEq (q : ℕ) (hq : q.Prime) (r : ℕ) :
    ∀ a : ℕ, (q ^ a * r).choose (q ^ a) ≡ r [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  intro a
  induction a with
  | zero => simpa using Nat.ModEq.refl r
  | succ a ih =>
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := q ^ (a + 1) * r)
      (k := q ^ (a + 1)) (p := q)
    have h1 : q ^ (a + 1) * r % q = 0 := by
      rw [pow_succ]; exact Nat.mod_eq_zero_of_dvd ⟨q ^ a * r, by ring⟩
    have h2 : q ^ (a + 1) % q = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self q (by omega))
    have h3 : q ^ (a + 1) * r / q = q ^ a * r := by
      rw [pow_succ, show q ^ a * q * r = q * (q ^ a * r) by ring]
      exact Nat.mul_div_cancel_left _ hq.pos
    have h4 : q ^ (a + 1) / q = q ^ a := by
      rw [pow_succ]; exact Nat.mul_div_cancel _ hq.pos
    rw [h1, h2, h3, h4, Nat.choose_zero_right, one_mul] at hl
    exact hl.trans ih

lemma gcd_coprime (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ IsPrimePow (2 * n - 1)) :
    Nat.Coprime ((Finset.Icc 1 (n - 1)).gcd (fun k => (2 * n).choose (2 * k))) (2 * n - 1) := by
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro q hq hqm hqG
  set m := 2 * n - 1 with hm
  have hm0 : m ≠ 0 := by omega
  set a := m.factorization q with ha
  have ha1 : 1 ≤ a := (hq.dvd_iff_one_le_factorization hm0).mp hqm
  set Q := q ^ a with hQ
  have hQm : Q ∣ m := Nat.ordProj_dvd m q
  obtain ⟨r, hr⟩ := hQm
  have hcop : Nat.Coprime q (m / Q) := Nat.coprime_ordCompl hq hm0
  have hrQ : m / Q = r := by
    rw [hr]; exact Nat.mul_div_cancel_left r (by rw [hQ]; exact pow_pos hq.pos a)
  rw [hrQ] at hcop
  have hQne : Q ≠ m := by
    intro h
    apply hnp
    rw [isPrimePow_nat_iff]
    exact ⟨q, a, hq, by omega, h⟩
  have hr2 : 2 ≤ r := by
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r
      · omega
      · exact absurd (by rw [hr, mul_one]) hQne
    · exact h
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ hq.pos
  have hQodd : Q % 2 = 1 := by
    rcases Nat.even_or_odd Q with h | h
    · exfalso
      have : 2 ∣ m := hr ▸ Dvd.dvd.mul_right (even_iff_two_dvd.mp h) r
      omega
    · exact Nat.odd_iff.mp h
  have hQle : 2 * Q ≤ m := by rw [hr]; nlinarith
  set k := (Q + 1) / 2 with hk
  have hk2 : 2 * k = Q + 1 := by omega
  have hkmem : k ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hqC : q ∣ (2 * n).choose (2 * k) := hqG.trans (Finset.gcd_dvd hkmem)
  have hid := choose_identity n (2 * k) (by omega) (by omega)
  rw [show 2 * k - 1 = Q by omega] at hid
  have hq2 : q ∣ 2 * n * (2 * n - 1).choose Q := by
    rw [hid]; exact Dvd.dvd.mul_right hqC _
  have hqn : ¬ q ∣ 2 * n := by
    intro h
    have : q ∣ 2 * n - (2 * n - 1) := Nat.dvd_sub h hqm
    rw [show 2 * n - (2 * n - 1) = 1 by omega] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  have hqc : q ∣ m.choose Q := (hq.dvd_mul.mp hq2).resolve_left hqn
  have hmod := choose_pow_mul_modEq q hq r a
  rw [← hQ, ← hr] at hmod
  have : q ∣ r := (Nat.modEq_zero_iff_dvd.mp ((hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqc))))
  exact absurd (Nat.Coprime.coprime_dvd_right this hcop |>.symm) (by
    rw [Nat.coprime_self]; exact hq.one_lt.ne')

lemma gcd_eq_of_prime (p : ℕ) (hp : p.Prime) (hnp : ¬ IsPrimePow (2 * p - 1)) :
    (Finset.Icc 1 (p - 1)).gcd (fun k => (2 * p).choose (2 * k)) = p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp3 : p ≠ 2 := by
    rintro rfl; exact hnp (Nat.prime_three.isPrimePow : IsPrimePow 3)
  have hpG : p ∣ (Finset.Icc 1 (p - 1)).gcd (fun k => (2 * p).choose (2 * k)) := by
    apply Finset.dvd_gcd
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hid := choose_identity p (2 * k) (by omega) (by omega)
    have h1 : p ∣ (2 * p).choose (2 * k) * (2 * k) := by
      rw [← hid]; exact Dvd.dvd.mul_right (dvd_mul_left p 2) _
    rcases hp.dvd_mul.mp h1 with h | h
    · exact h
    · exfalso
      rcases hp.dvd_mul.mp h with h' | h'
      · have := Nat.le_of_dvd (by norm_num) h'; omega
      · have := Nat.le_of_dvd (by omega) h'; omega
  have hGd := gcd_dvd_two p hp2
  have hcop := gcd_coprime p hp2 hnp
  have : (Finset.Icc 1 (p - 1)).gcd (fun k => (2 * p).choose (2 * k)) ∣ p :=
    hcop.dvd_of_dvd_mul_right hGd
  exact Nat.dvd_antisymm this hpG

lemma not_dvd_choose_of_digits_le {p m j : ℕ} (hp : p.Prime)
    (hdig : ∀ i, (j / p ^ i) % p ≤ (m / p ^ i) % p) :
    ¬ p ∣ m.choose j := by
  have : Fact p.Prime := ⟨hp⟩
  induction m using Nat.strongRecOn generalizing j with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hj0 : j = 0 := by
        by_contra h
        obtain ⟨i, hi⟩ : ∃ i, (j / p ^ i) % p ≠ 0 := by
          use Nat.log p j
          have h1 : p ^ Nat.log p j ≤ j := Nat.pow_log_le_self p h
          have h2 : j < p ^ (Nat.log p j + 1) := Nat.lt_pow_succ_log_self hp.one_lt j
          have h3 : 1 ≤ j / p ^ Nat.log p j :=
            (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by simpa using h1)
          have h4 : j / p ^ Nat.log p j < p :=
            (Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)).mpr (by rw [mul_comm, ← pow_succ]; exact h2)
          rw [Nat.mod_eq_of_lt h4]; omega
        have := hdig i
        simp at this
        exact hi (by omega)
      subst hj0
      simpa using hp.not_dvd_one
    · have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := m) (k := j) (p := p)
      have h0 : j % p ≤ m % p := by simpa using hdig 0
      have h1 : ¬ p ∣ (m % p).choose (j % p) := by
        intro hd
        have hlt : m % p < p := Nat.mod_lt m hp.pos
        have hfact : (m % p).choose (j % p) ∣ (m % p).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial h0
          exact ⟨(j % p).factorial * (m % p - j % p).factorial, by linarith⟩
        exact absurd (hp.dvd_factorial.mp (dvd_trans hd hfact)) (by omega)
      have h2 : ¬ p ∣ (m / p).choose (j / p) := by
        apply ih (m / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp.one_lt)
        intro i
        have := hdig (i + 1)
        simpa [pow_succ', Nat.div_div_eq_div_mul] using this
      intro hd
      have hprod : p ∣ (m % p).choose (j % p) * (m / p).choose (j / p) :=
        Nat.modEq_zero_iff_dvd.mp (hl.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
      rcases hp.dvd_mul.mp hprod with h | h
      · exact h1 h
      · exact h2 h

lemma digit_pow_sub_one {p a i : ℕ} (hp : 2 ≤ p) :
    ((p ^ a - 1) / p ^ i) % p = if i < a then p - 1 else 0 := by
  split_ifs with h
  · have h1 : p ^ a - 1 = p ^ i * (p ^ (a - i) - 1) + (p ^ i - 1) := by
      have hpa : p ^ a = p ^ i * p ^ (a - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt h)]
      have hpi : 1 ≤ p ^ i := Nat.one_le_pow _ _ (by omega)
      have hpb : 1 ≤ p ^ (a - i) := Nat.one_le_pow _ _ (by omega)
      have hpa_z : (p : ℤ) ^ a = (p : ℤ) ^ i * (p : ℤ) ^ (a - i) := by exact_mod_cast hpa
      zify [hpi, hpb, Nat.one_le_pow a p (by omega)]
      linarith
    rw [h1, Nat.mul_add_div (pow_pos (by omega) i)]
    have hlt : p ^ i - 1 < p ^ i := Nat.sub_lt (pow_pos (by omega) i) Nat.zero_lt_one
    rw [Nat.div_eq_of_lt hlt, add_zero]
    have h2 : p ^ (a - i) - 1 = p * (p ^ (a - i - 1) - 1) + (p - 1) := by
      have hp1 : 1 ≤ p ^ (a - i - 1) := Nat.one_le_pow _ _ (by omega)
      have hp2 : 1 ≤ p ^ (a - i) := Nat.one_le_pow _ _ (by omega)
      have hpa2 : p ^ (a - i) = p * p ^ (a - i - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hpa2_z : (p : ℤ) ^ (a - i) = (p : ℤ) * (p : ℤ) ^ (a - i - 1) := by exact_mod_cast hpa2
      zify [hp1, hp2, show 1 ≤ p by omega]
      linarith
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · have hle : p ^ a ≤ p ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : p ^ a - 1 < p ^ i := by
      have : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
      omega
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

lemma digit_add_pow_sub_one {p a b i : ℕ} (hp : 2 ≤ p) (hab : a ≤ b) :
    ((p ^ b + p ^ a - 1) / p ^ i) % p =
      if i < a then p - 1 else if i = b then 1 else 0 := by
  have h1 : p ^ b + p ^ a - 1 = p ^ b + (p ^ a - 1) := by
    have : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
    omega
  rw [h1]
  by_cases hia : i < a
  · rw [if_pos hia]
    have hb : p ^ b = p ^ i * p ^ (b - i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hb, Nat.mul_add_div (pow_pos (by omega) i)]
    obtain ⟨c, hc⟩ : p ∣ p ^ (b - i) := dvd_pow_self p (by omega)
    rw [hc, Nat.mul_add_mod, digit_pow_sub_one hp, if_pos hia]
  · rw [if_neg hia]
    have hlt : p ^ a - 1 < p ^ i := by
      have hle : p ^ a ≤ p ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      have : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
      omega
    by_cases hib : i < b
    · rw [if_neg (by omega)]
      have hb : p ^ b = p ^ i * p ^ (b - i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hb, Nat.mul_add_div (pow_pos (by omega) i), Nat.div_eq_of_lt hlt, add_zero]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
    · by_cases heq : i = b
      · subst heq
        rw [if_pos rfl]
        have : p ^ i + (p ^ a - 1) = p ^ i * 1 + (p ^ a - 1) := by ring
        rw [this, Nat.mul_add_div (pow_pos (by omega) i), Nat.div_eq_of_lt hlt, add_zero,
            Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg heq]
        have hsum_lt : p ^ b + (p ^ a - 1) < p ^ i := by
          have hpb : p ^ b + p ^ a ≤ 2 * p ^ b := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ p) hab; omega
          have h2 : 2 * p ^ b ≤ p * p ^ b := Nat.mul_le_mul_right _ hp
          have h3 : p * p ^ b = p ^ (b + 1) := by rw [pow_succ']
          have h4 : p ^ (b + 1) ≤ p ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          have : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
          omega
        rw [Nat.div_eq_of_lt hsum_lt, Nat.zero_mod]

lemma not_sq_dvd_choose_two_pows {p n a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 2 ≤ a) (hab : a ≤ b) (h2n : 2 * n = p ^ b + p ^ a) :
    ¬ p ^ 2 ∣ (2 * n).choose (2 * p ^ (a - 1)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hdig : ∀ i, ((2 * p ^ (a - 1) - 1) / p ^ i) % p ≤ ((2 * n - 1) / p ^ i) % p := by
    intro i
    rw [h2n, show 2 * p ^ (a - 1) = p ^ (a - 1) + p ^ (a - 1) by ring]
    rw [digit_add_pow_sub_one hp.two_le (le_refl (a - 1))]
    rw [digit_add_pow_sub_one hp.two_le hab]
    split_ifs <;> omega
  have hndvd : ¬ p ∣ (2 * n - 1).choose (2 * p ^ (a - 1) - 1) :=
    not_dvd_choose_of_digits_le hp hdig
  have hid := choose_identity n (2 * p ^ (a - 1))
    (by have := Nat.one_le_pow b p hp.pos; have := Nat.one_le_pow a p hp.pos; omega)
    (by have := Nat.one_le_pow (a - 1) p hp.pos; omega)
  have hpow : 2 * n = p ^ (a - 1) * (p * (p ^ (b - a) + 1)) := by
    have h1 : p ^ (a - 1) * p = p ^ a := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h2 : p ^ a * p ^ (b - a) = p ^ b := by rw [← pow_add, Nat.add_sub_of_le hab]
    calc 2 * n = p ^ b + p ^ a := h2n
      _ = p ^ a * p ^ (b - a) + p ^ a := by rw [h2]
      _ = p ^ a * (p ^ (b - a) + 1) := by ring
      _ = p ^ (a - 1) * (p * (p ^ (b - a) + 1)) := by rw [← mul_assoc, h1]
  have hid2 : p * (p ^ (b - a) + 1) * (2 * n - 1).choose (2 * p ^ (a - 1) - 1) =
      (2 * n).choose (2 * p ^ (a - 1)) * 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (a - 1))
    calc p ^ (a - 1) * (p * (p ^ (b - a) + 1) * (2 * n - 1).choose (2 * p ^ (a - 1) - 1))
        = 2 * n * (2 * n - 1).choose (2 * p ^ (a - 1) - 1) := by rw [hpow]; ring
      _ = (2 * n).choose (2 * p ^ (a - 1)) * (2 * p ^ (a - 1)) := hid
      _ = p ^ (a - 1) * ((2 * n).choose (2 * p ^ (a - 1)) * 2) := by ring
  intro hsq
  have hsq2 : p ^ 2 ∣ (2 * n).choose (2 * p ^ (a - 1)) * 2 := Dvd.dvd.mul_right hsq 2
  rw [← hid2, sq] at hsq2
  have h1 : p ∣ (p ^ (b - a) + 1) * (2 * n - 1).choose (2 * p ^ (a - 1) - 1) := by
    rw [mul_assoc] at hsq2
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp hsq2
  rcases hp.dvd_mul.mp h1 with hba | hch
  · by_cases heq : a = b
    · rw [heq, Nat.sub_self, pow_zero] at hba
      have := Nat.le_of_dvd (by norm_num) hba; omega
    · have hpba : p ∣ p ^ (b - a) := dvd_pow_self p (by omega)
      have h1' : p ∣ 1 := (Nat.dvd_add_right hpba).mp hba
      exact hp.not_dvd_one h1'
  · exact hndvd hch

lemma two_not_dvd_of_composite_all_choose {n : ℕ} (hn : 1 < n) (hcomp : ¬ n.Prime)
    (hall : ∀ k ∈ Finset.Icc 1 (n - 1), n ∣ (2 * n).choose (2 * k)) : ¬ 2 ∣ n := by
  intro h2n
  set a := n.factorization 2
  have ha1 : 1 ≤ a := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2n
  set Q := 2 ^ a with hQdef
  have hQn : Q ∣ n := Nat.ordProj_dvd n 2
  obtain ⟨m, hm⟩ := hQn
  have hcop : Nat.Coprime 2 (n / Q) := Nat.coprime_ordCompl Nat.prime_two (by omega)
  have hmQ : n / Q = m := by rw [hm]; exact Nat.mul_div_cancel_left m (pow_pos (by norm_num) a)
  rw [hmQ] at hcop
  have hm_odd : ¬ 2 ∣ m := by
    intro h; exact absurd (Nat.Coprime.coprime_dvd_right h hcop) (by decide)
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hm
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have haeq : a = 1 := by omega
      rw [hQdef, haeq, pow_one] at hm
      exact hcomp (hm ▸ Nat.prime_two)
    set k := 2 ^ (a - 1)
    have hkmem : k ∈ Finset.Icc 1 (n - 1) := by
      rw [Finset.mem_Icc, hm, hQdef]
      have h1 : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have hdvd : n ∣ (2 * n).choose (2 * k) := hall k hkmem
    have h4n : 4 ∣ n := by
      rw [hm, hQdef]
      exact pow_dvd_pow 2 ha2
    have h4c : 4 ∣ (2 * n).choose (2 * k) := dvd_trans h4n hdvd
    have h2k : 2 * k = 2 ^ a := by
      rw [show k = 2 ^ (a - 1) from rfl, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have h2n_eq : 2 * n = 2 ^ (a + 1) := by rw [hm, hQdef, pow_succ']
    have hid := choose_identity n (2 * k) (by omega)
      (by have := Nat.one_le_pow (a - 1) 2 (by norm_num); omega)
    rw [h2k, h2n_eq] at hid
    have hid2 : 2 * (2 ^ (a + 1) - 1).choose (2 ^ a - 1) = (2 ^ (a + 1)).choose (2 ^ a) := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 2) a)
      calc 2 ^ a * (2 * (2 ^ (a + 1) - 1).choose (2 ^ a - 1))
          = 2 ^ (a + 1) * (2 ^ (a + 1) - 1).choose (2 ^ a - 1) := by rw [pow_succ']; ring
        _ = (2 ^ (a + 1)).choose (2 ^ a) * 2 ^ a := hid
        _ = 2 ^ a * (2 ^ (a + 1)).choose (2 ^ a) := by ring
    rw [h2n_eq, h2k, ← hid2] at h4c
    have h2ch : 2 ∣ (2 ^ (a + 1) - 1).choose (2 ^ a - 1) := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num] at h4c
      exact (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp h4c
    have hdig : ∀ i, ((2 ^ a - 1) / 2 ^ i) % 2 ≤ ((2 ^ (a + 1) - 1) / 2 ^ i) % 2 := by
      intro i
      rw [digit_pow_sub_one (le_refl 2), digit_pow_sub_one (le_refl 2)]
      split_ifs <;> omega
    exact not_dvd_choose_of_digits_le Nat.prime_two hdig h2ch
  · have hm2 : 2 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hm; omega
      · omega
    have hQpos : 1 ≤ Q := Nat.one_le_pow _ _ (by norm_num)
    have hQlt : Q < n := by
      rw [hm]
      have : Q * 1 < Q * m := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      simpa using this
    have hkmem : Q ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hQpos, by omega⟩
    have hdvd : 2 ∣ (2 * n).choose (2 * Q) := dvd_trans h2n (hall Q hkmem)
    have hmod := choose_pow_mul_modEq 2 Nat.prime_two m (a + 1)
    have h2n_eq : 2 * n = 2 ^ (a + 1) * m := by rw [hm, hQdef, pow_succ']; ring
    have h2Q_eq : 2 * Q = 2 ^ (a + 1) := by rw [hQdef, pow_succ']
    rw [← h2n_eq, ← h2Q_eq] at hmod
    exact hm_odd (Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd)))

lemma base_p_two_nonzero_or_big {p M : ℕ} (hp : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hMpos : 0 < M) (hMeven : M % 2 = 0) (hMp : p ∣ M) :
    (∃ a b, 1 ≤ a ∧ a ≤ b ∧ M = p ^ b + p ^ a) ∨
    (∃ j, 0 < j ∧ j < M ∧ j % 2 = 0 ∧ ∀ i, (j / p ^ i) % p ≤ (M / p ^ i) % p) := by
  set N := Nat.log p M + 1
  set d : ℕ → ℕ := fun i => (M / p ^ i) % p
  have hd0 : d 0 = 0 := by simp [d]; exact Nat.mod_eq_zero_of_dvd hMp
  have hMlt : M < p ^ N := Nat.lt_pow_succ_log_self (by omega) M
  have hMsum : M = ∑ i ∈ Finset.range N, d i * p ^ i := by
    have hgen : ∀ k X, X < p ^ k → X = ∑ i ∈ Finset.range k, ((X / p ^ i) % p) * p ^ i := by
      intro k
      induction k with
      | zero => intro X hX; simp at hX; simp [hX]
      | succ k ih =>
        intro X hX
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.div_one, mul_one]
        have hdiv : X / p < p ^ k :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← pow_succ]; exact hX)
        have hih := ih (X / p) hdiv
        have hstep : ∑ i ∈ Finset.range k, (X / p ^ (i + 1)) % p * p ^ (i + 1) =
            p * ∑ i ∈ Finset.range k, ((X / p) / p ^ i) % p * p ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ', Nat.div_div_eq_div_mul]; ring
        rw [hstep, ← hih]
        linarith [Nat.div_add_mod X p]
    exact hgen N M hMlt
  have hdigit_pow : ∀ a c i, c < p → ((c * p ^ a) / p ^ i) % p = if i = a then c else 0 := by
    intro a c i hc
    split_ifs with h
    · subst h
      rw [Nat.mul_div_cancel _ (pow_pos (by omega) i), Nat.mod_eq_of_lt hc]
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · have hpa : p ^ a = p ^ i * p ^ (a - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        rw [hpa, show c * (p ^ i * p ^ (a - i)) = p ^ i * (c * p ^ (a - i)) by ring,
            Nat.mul_div_cancel_left _ (pow_pos (by omega) i)]
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) c)
      · have hlt2 : c * p ^ a < p ^ i := by
          have h1 : c * p ^ a < p * p ^ a := Nat.mul_lt_mul_of_pos_right hc (pow_pos (by omega) a)
          have h2 : p * p ^ a = p ^ (a + 1) := by rw [pow_succ']
          have h3 : p ^ (a + 1) ≤ p ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [Nat.div_eq_of_lt hlt2, Nat.zero_mod]
  by_cases hge2 : ∃ a ∈ Finset.range N, 2 ≤ d a
  · obtain ⟨a, haN, hda⟩ := hge2
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · omega
      · exact hpos
    by_cases heq : M = 2 * p ^ a
    · left; exact ⟨a, a, ha1, le_refl a, by omega⟩
    · right
      have hle : 2 * p ^ a ≤ M := by
        calc 2 * p ^ a ≤ d a * p ^ a := Nat.mul_le_mul_right _ hda
          _ ≤ ∑ i ∈ Finset.range N, d i * p ^ i :=
              Finset.single_le_sum (f := fun i => d i * p ^ i) (fun _ _ => Nat.zero_le _) haN
          _ = M := hMsum.symm
      refine ⟨2 * p ^ a, by have := Nat.one_le_pow a p (by omega); omega, by omega, by omega, ?_⟩
      intro i
      rw [hdigit_pow a 2 i (by omega)]
      split_ifs with hi
      · subst hi; exact hda
      · exact Nat.zero_le _
  · push Not at hge2
    set S := (Finset.range N).filter (fun i => d i = 1)
    have hM_S : M = ∑ i ∈ S, p ^ i := by
      rw [hMsum]
      symm
      calc ∑ i ∈ S, p ^ i = ∑ i ∈ S, d i * p ^ i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [(Finset.mem_filter.mp hi).2, one_mul]
        _ = ∑ i ∈ Finset.range N, d i * p ^ i := by
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro i hi hni
              simp only [Finset.mem_filter, hi, true_and] at hni
              have := hge2 i hi
              have : d i = 0 := by omega
              simp [this]
    have hsum_mod : (∑ i ∈ S, p ^ i) % 2 = S.card % 2 := by
      have h1 : ∀ T : Finset ℕ, (∑ i ∈ T, p ^ i) % 2 = T.card % 2 := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert x T hx ih =>
          rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, Nat.add_mod, ih]
          have hpx : p ^ x % 2 = 1 := by
            rw [Nat.pow_mod, hp_odd]; simp
          rw [hpx]; omega
      exact h1 S
    have hScard_even : S.card % 2 = 0 := by
      rw [← hM_S] at hsum_mod; omega
    have hScard_pos : 0 < S.card := by
      by_contra h0
      have hSempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hSempty, Finset.sum_empty] at hM_S
      omega
    have hScard_ge2 : 2 ≤ S.card := by omega
    by_cases hcard2 : S.card = 2
    · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hcard2
      have h0not : 0 ∉ S := by
        intro h0
        have := (Finset.mem_filter.mp h0).2
        omega
      have ha1 : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with rfl | hpos
        · exact absurd (by simp [hSab]) h0not
        · exact hpos
      have hb1 : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with rfl | hpos
        · exact absurd (by simp [hSab]) h0not
        · exact hpos
      rw [hSab, Finset.sum_pair hab] at hM_S
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · left; exact ⟨a, b, ha1, le_of_lt hlt, by linarith⟩
      · left; exact ⟨b, a, hb1, le_of_lt hgt, by linarith⟩
    · have hScard_ge3 : 3 ≤ S.card := by omega
      obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      obtain ⟨c, hcS, hca, hcb⟩ : ∃ c ∈ S, c ≠ a ∧ c ≠ b := by
        have hsub : ({a, b} : Finset ℕ) ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · intro heq
            have h2 : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hab
            rw [heq] at h2; omega
        obtain ⟨c, hcS, hcn⟩ := Finset.exists_of_ssubset hsub
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcn
        push Not at hcn
        exact ⟨c, hcS, hcn.1, hcn.2⟩
      -- Take j = p^a + p^b!
      right
      have hlt : p ^ a + p ^ b < M := by
        have hsub : ({a, b, c} : Finset ℕ) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hsum_le : ∑ i ∈ ({a, b, c} : Finset ℕ), p ^ i ≤ ∑ i ∈ S, p ^ i :=
          Finset.sum_le_sum_of_subset hsub
        have h3 : ∑ i ∈ ({a, b, c} : Finset ℕ), p ^ i = p ^ a + p ^ b + p ^ c := by
          rw [Finset.sum_insert (by simp [hab, hca.symm]),
              Finset.sum_insert (by simp [hcb.symm]), Finset.sum_singleton]
          ring
        have hpc : 1 ≤ p ^ c := Nat.one_le_pow c p (by omega)
        rw [hM_S]; linarith
      have heven : (p ^ a + p ^ b) % 2 = 0 := by
        have hpa : p ^ a % 2 = 1 := by rw [Nat.pow_mod, hp_odd]; simp
        have hpb : p ^ b % 2 = 1 := by rw [Nat.pow_mod, hp_odd]; simp
        rw [Nat.add_mod, hpa, hpb]
      refine ⟨p ^ a + p ^ b, by have := Nat.one_le_pow a p (by omega); omega, hlt, heven, ?_⟩
      intro i
      -- Compute digit of p^a + p^b at index i!
      have hdig_ab : ((p ^ a + p ^ b) / p ^ i) % p = (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
        have h1 : ∀ u v, u < v → ((p ^ u + p ^ v) / p ^ i) % p = (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
          intro u v huv
          by_cases hiu : i = u
          · subst hiu
            rw [if_pos rfl, if_neg (ne_of_lt huv), add_zero]
            have hv : p ^ v = p ^ i * p ^ (v - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt huv)]
            rw [hv, show p ^ i + p ^ i * p ^ (v - i) = p ^ i * (1 + p ^ (v - i)) by ring,
                Nat.mul_div_cancel_left _ (pow_pos (by omega) i)]
            obtain ⟨t, ht⟩ : p ∣ p ^ (v - i) := dvd_pow_self p (by omega)
            rw [ht, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          · by_cases hiv : i = v
            · subst hiv
              rw [if_neg hiu, if_pos rfl, zero_add]
              have hu_lt : p ^ u < p ^ i := Nat.pow_lt_pow_right (by omega) huv
              rw [add_comm, show p ^ i + p ^ u = p ^ i * 1 + p ^ u by ring,
                  Nat.mul_add_div (pow_pos (by omega) i), Nat.div_eq_of_lt hu_lt, add_zero,
                  Nat.mod_eq_of_lt (by omega)]
            · rw [if_neg hiu, if_neg hiv, add_zero]
              by_cases hlt1 : i < u
              · have hu : p ^ u = p ^ i * p ^ (u - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt1)]
                have hv : p ^ v = p ^ i * p ^ (v - i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
                rw [hu, hv, ← mul_add, Nat.mul_div_cancel_left _ (pow_pos (by omega) i)]
                exact Nat.mod_eq_zero_of_dvd (dvd_add (dvd_pow_self p (by omega)) (dvd_pow_self p (by omega)))
              · by_cases hlt2 : i < v
                · have hu_lt : p ^ u < p ^ i := Nat.pow_lt_pow_right (by omega) (by omega)
                  have hv : p ^ v = p ^ i * p ^ (v - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt2)]
                  rw [add_comm, hv, Nat.mul_add_div (pow_pos (by omega) i), Nat.div_eq_of_lt hu_lt, add_zero]
                  exact Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
                · have hsum_lt : p ^ u + p ^ v < p ^ i := by
                    have h1' : p ^ u < p ^ v := Nat.pow_lt_pow_right (by omega) huv
                    have h2' : 2 * p ^ v ≤ p * p ^ v := Nat.mul_le_mul_right _ (by omega)
                    have h3' : p * p ^ v = p ^ (v + 1) := by rw [pow_succ']
                    have h4' : p ^ (v + 1) ≤ p ^ i := Nat.pow_le_pow_right (by omega) (by omega)
                    omega
                  rw [Nat.div_eq_of_lt hsum_lt, Nat.zero_mod]
        rcases lt_or_gt_of_ne hab with hlt' | hgt'
        · exact h1 a b hlt'
        · rw [add_comm (p ^ a), h1 b a hgt', add_comm]
      rw [hdig_ab]
      by_cases hia : i = a
      · subst hia
        rw [if_pos rfl, if_neg hab, add_zero]
        have := (Finset.mem_filter.mp haS).2; dsimp [d] at this; omega
      · by_cases hib : i = b
        · subst hib
          rw [if_neg hia, if_pos rfl, zero_add]
          have := (Finset.mem_filter.mp hbS).2; dsimp [d] at this; omega
        · rw [if_neg hia, if_neg hib]; exact Nat.zero_le _

theorem kummer_step (n : ℕ) (hn : 1 < n) (hcomp : ¬ n.Prime)
    (hall : ∀ k ∈ Finset.Icc 1 (n - 1), n ∣ (2 * n).choose (2 * k)) :
    ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s := by
  intro p hp hpn
  have h2n_ndvd : ¬ 2 ∣ n := two_not_dvd_of_composite_all_choose hn hcomp hall
  have hp2 : p ≠ 2 := by rintro rfl; exact h2n_ndvd hpn
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  rcases base_p_two_nonzero_or_big hp3 hp_odd (by omega : 0 < 2 * n) (by omega)
      (dvd_mul_of_dvd_right hpn 2) with ⟨a, b, ha1, hab, h2n_eq⟩ | ⟨j, hjpos, hjlt, hjeven, hdig⟩
  · by_cases ha2 : 2 ≤ a
    · exfalso
      have hp2_2n : p ^ 2 ∣ 2 * n := by
        rw [h2n_eq]
        exact dvd_add (pow_dvd_pow p (by omega)) (pow_dvd_pow p ha2)
      have hcop : Nat.Coprime (p ^ 2) 2 :=
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hp_odd)).pow_left 2
      have hp2_n : p ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hp2_2n
      have hk_mem : p ^ (a - 1) ∈ Finset.Icc 1 (n - 1) := by
        rw [Finset.mem_Icc]
        have h1 : 1 ≤ p ^ (a - 1) := Nat.one_le_pow _ _ hp.pos
        have h2 : 2 * p ^ (a - 1) < 2 * n := by
          rw [h2n_eq]
          have hlt1 : p ^ (a - 1) < p ^ a := Nat.pow_lt_pow_right hp.one_lt (by omega)
          have hle1 : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
          omega
        omega
      have hdvd : p ^ 2 ∣ (2 * n).choose (2 * p ^ (a - 1)) := dvd_trans hp2_n (hall _ hk_mem)
      exact not_sq_dvd_choose_two_pows hp hp2 ha2 hab h2n_eq hdvd
    · have ha_eq : a = 1 := by omega
      subst ha_eq
      rw [pow_one] at h2n_eq
      by_cases hb1 : b = 1
      · subst hb1
        rw [pow_one] at h2n_eq
        have hnp : n = p := by omega
        exact absurd (hnp ▸ hp) hcomp
      · exact ⟨b, by omega, by omega⟩
  · exfalso
    set k := j / 2
    have hjk : 2 * k = j := by omega
    have hkmem : k ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hdvd : p ∣ (2 * n).choose j := by
      rw [← hjk]; exact dvd_trans hpn (hall k hkmem)
    exact not_dvd_choose_of_digits_le hp hdig hdvd

end OMA.A265402.Step1

-- ==================== Step2_Structure.lean ====================

namespace OMA.A265402.Step2

def AllGood (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s

lemma sq_not_dvd {n p s : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (h : 2 * n = p + p ^ s)
    (h2 : p ^ 2 ∣ 2 * n) : False := by
  have h3 : p ^ 2 ∣ p ^ s := pow_dvd_pow p hs
  have h4 : p ^ 2 ∣ p := by
    have h5 : p ^ 2 ∣ 2 * n - p ^ s := Nat.dvd_sub h2 h3
    rwa [h, Nat.add_sub_cancel] at h5
  have h6 := Nat.le_of_dvd hp.pos h4
  have h7 : p ^ 2 = p * p := sq p
  have h8 := hp.two_le
  nlinarith

lemma odd_of_allGood {n : ℕ} (h : AllGood n) : Odd n := by
  by_contra hn
  rw [Nat.not_odd_iff_even] at hn
  obtain ⟨m, hm⟩ := hn
  have h2 : 2 ∣ n := ⟨m, by omega⟩
  obtain ⟨s, hs, hps⟩ := h.2.2 2 Nat.prime_two h2
  exact sq_not_dvd Nat.prime_two hs hps ⟨m, by omega⟩

lemma squarefree_of_allGood {n : ℕ} (h : AllGood n) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpsq : p ^ 2 ∣ n := by rwa [sq]
  obtain ⟨s, hs, hps⟩ := h.2.2 p hp (dvd_trans (dvd_pow_self p (by norm_num)) hpsq)
  exact sq_not_dvd hp hs hps (Dvd.dvd.mul_left hpsq 2)

lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  refine Nat.eq_of_factorization_eq
    (Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero) hn0 fun q => ?_
  rw [Nat.factorization_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  simp only [Finsupp.finsetSum_apply]
  by_cases hq : q ∈ n.primeFactors
  · rw [Finset.sum_eq_single q]
    · have hqp := Nat.prime_of_mem_primeFactors hq
      rw [hqp.factorization_self]
      have hge1 : 1 ≤ n.factorization q :=
        (hqp.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hq)
      have hlt2 : n.factorization q < 2 := by
        by_contra h2
        have hq2 : q ^ 2 ∣ n := (hqp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
        exact (Nat.squarefree_iff_prime_squarefree.mp hsq) q hqp (by rwa [← sq])
      omega
    · intro p hp hpq
      have hpp := Nat.prime_of_mem_primeFactors hp
      rw [hpp.factorization, Finsupp.single_apply, if_neg hpq]
    · intro h; exact absurd hq h
  · rw [Finset.sum_eq_zero]
    · by_cases hqp : q.Prime
      · symm; exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
          hq (Nat.mem_primeFactors.mpr ⟨hqp, hd, hn0⟩)
      · symm; exact Nat.factorization_eq_zero_of_not_prime n hqp
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      rw [hpp.factorization, Finsupp.single_apply, if_neg (by rintro rfl; exact hq hp)]

lemma two_le_primeFactors_card {n : ℕ} (h : AllGood n) : 2 ≤ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by have := h.1; omega
  have hsq := squarefree_of_allGood h
  have hprod := prod_primeFactors_eq_of_squarefree hn0 hsq
  by_contra hlt
  rcases Nat.eq_zero_or_pos n.primeFactors.card with h0 | h1
  · have hE : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    rw [hE, Finset.prod_empty] at hprod
    have := h.1; omega
  · have hc1 : n.primeFactors.card = 1 := by omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    have hp_mem : p ∈ n.primeFactors := by simp [hp]
    rw [hp, Finset.prod_singleton] at hprod
    exact h.2.1 (hprod ▸ Nat.prime_of_mem_primeFactors hp_mem)

lemma giuga_sum_gt_half {n : ℕ} (h : AllGood n) :
    (1 : ℝ) / 2 < ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) := by
  have hn0 : n ≠ 0 := by have := h.1; omega
  have hsq := squarefree_of_allGood h
  have hprod := prod_primeFactors_eq_of_squarefree hn0 hsq
  set D := ∑ p ∈ n.primeFactors, (2 * n) / p
  have hD_gt1 : 1 < D := by
    have hcard := two_le_primeFactors_card h
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
    have hp_le : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
    have hq_le : q ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    have hq_pos : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
    have h1 : 1 ≤ (2 * n) / p := (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
    have h2 : 1 ≤ (2 * n) / q := (Nat.le_div_iff_mul_le hq_pos).mpr (by omega)
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset (f := fun x => (2 * n) / x) hsub
    rw [Finset.sum_pair hpq] at hle
    omega
  have hD_sub : ∀ p ∈ n.primeFactors, p ∣ D - 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨s, hs, hps⟩ := h.2.2 p hpp hpn
    have hterm : (2 * n) / p = 1 + p ^ (s - 1) := by
      apply Nat.div_eq_of_eq_mul_left hpp.pos
      have : p ^ (s - 1) * p = p ^ s := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      linarith
    have hD_split : D = (2 * n) / p + ∑ q ∈ n.primeFactors.erase p, (2 * n) / q :=
      (Finset.add_sum_erase _ _ hp).symm
    have hrest : p ∣ ∑ q ∈ n.primeFactors.erase p, (2 * n) / q := by
      apply Finset.dvd_sum
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
      have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
      have hqn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
      have hcop : Nat.Coprime p q := (hpp.coprime_iff_not_dvd).mpr fun hd =>
        hqne ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd).symm
      obtain ⟨m, hm⟩ := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
      have hdiv : (2 * n) / q = 2 * p * m := by
        apply Nat.div_eq_of_eq_mul_left hqp.pos
        rw [hm]; ring
      rw [hdiv]
      exact ⟨2 * m, by ring⟩
    have hD1 : D - 1 = p ^ (s - 1) + ∑ q ∈ n.primeFactors.erase p, (2 * n) / q := by
      rw [hD_split, hterm]; omega
    rw [hD1]
    exact dvd_add (dvd_pow_self p (by omega)) hrest
  have hn_dvd : n ∣ D - 1 := by
    rw [← hprod]
    have hcop : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, p ∣ D - 1) → (∏ p ∈ S, p) ∣ D - 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => intros; simp
      | insert a T ha ih =>
        intro hpr hdvd
        rw [Finset.prod_insert ha]
        have hap := hpr a (Finset.mem_insert_self _ _)
        have hcop_a : Nat.Coprime a (∏ p ∈ T, p) := by
          refine Nat.Coprime.prod_right fun b hb => ?_
          have hbp := hpr b (Finset.mem_insert_of_mem hb)
          exact hap.coprime_iff_not_dvd.mpr fun hd =>
            ha ((Nat.prime_dvd_prime_iff_eq hap hbp).mp hd ▸ hb)
        exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self _ _))
          (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
              (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))
    exact hcop n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) hD_sub
  have hn_le : n ≤ D - 1 := Nat.le_of_dvd (by omega) hn_dvd
  have hD_ge : n + 1 ≤ D := by omega
  have hD_real : (D : ℝ) = (2 * n : ℝ) * ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    push_cast [D]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 2
    have hpos : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
    rw [Nat.cast_div hpn hpos]
    push_cast; ring
  have hD_ge_r : (n : ℝ) + 1 ≤ (D : ℝ) := by exact_mod_cast hD_ge
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := h.1; omega : 0 < n)
  rw [hD_real] at hD_ge_r
  nlinarith

lemma exp_half_lt : Real.exp (1 / 2 : ℝ) < 33 / 20 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith

lemma subset_prod_sum_lt_half :
    ∀ (S : Finset ℕ) (p0 : ℕ), p0 ∈ S → 7 ≤ p0 →
    (∀ p ∈ S, p.Prime) →
    (∀ q ∈ S, q ≠ p0 → ∃ A ∈ (S.filter (· < q)).powerset, A.Nonempty ∧ q = 2 * (∏ p ∈ A, p) - 1) →
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) < 1 / 2 := by
  intro S
  induction hcard : S.card using Nat.strongRecOn generalizing S with
  | ind k ih =>
    intro p0 hp0 hp0_7 hpr hgen
    have hmin : ∀ q ∈ S, p0 ≤ q := by
      intro q hq
      induction q using Nat.strongRecOn with
      | ind q ihq =>
        by_cases hqp : q = p0
        · omega
        · obtain ⟨A, hA_mem, hA_ne, _⟩ := hgen q hq hqp
          obtain ⟨r, hrA⟩ := hA_ne
          have hrS := Finset.mem_filter.mp (Finset.mem_powerset.mp hA_mem hrA)
          have := ihq r hrS.2 hrS.1
          omega
    by_cases hk1 : k ≤ 1
    · have hS_eq : S = {p0} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨hp0, fun q hq => ?_⟩
        by_contra hne
        have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨q, hq, p0, hp0, hne⟩
        omega
      rw [hS_eq, Finset.sum_singleton]
      have hp0_r : (7 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hp0_7
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    · have hS_ne : S.Nonempty := ⟨p0, hp0⟩
      set m := S.max' hS_ne
      have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
      have hm_ne : m ≠ p0 := by
        intro heq
        obtain ⟨q, hq, hqne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) p0
        have hle1 : q ≤ m := Finset.le_max' S q hq
        have hle2 : p0 ≤ q := hmin q hq
        omega
      set T := S.erase m
      have hT_card : T.card = k - 1 := by rw [Finset.card_erase_of_mem hm_mem, hcard]
      have hp0_T : p0 ∈ T := Finset.mem_erase.mpr ⟨hm_ne.symm, hp0⟩
      have hT_sum : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) < 1 / 2 := by
        apply ih (k - 1) (by omega) T hT_card p0 hp0_T hp0_7
          (fun p hp => hpr p (Finset.mem_of_mem_erase hp))
        intro q hq hqne
        obtain ⟨A, hA_pow, hA_ne, hq_eq⟩ := hgen q (Finset.mem_of_mem_erase hq) hqne
        refine ⟨A, Finset.mem_powerset.mpr fun r hr => ?_, hA_ne, hq_eq⟩
        have hrS := Finset.mem_filter.mp (Finset.mem_powerset.mp hA_pow hr)
        have hq_le_m : q ≤ m := Finset.le_max' S q (Finset.mem_of_mem_erase hq)
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, hrS.1⟩, hrS.2⟩
      have hchoice : ∀ q ∈ S.erase p0, ∃ A ∈ T.powerset.erase ∅, q = 2 * (∏ p ∈ A, p) - 1 := by
        intro q hq
        have hqS := Finset.mem_of_mem_erase hq
        have hqne := (Finset.mem_erase.mp hq).1
        obtain ⟨A, hA_pow, hA_ne, hq_eq⟩ := hgen q hqS hqne
        have hq_le_m : q ≤ m := Finset.le_max' S q hqS
        refine ⟨A, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hA_ne,
          Finset.mem_powerset.mpr fun r hr => ?_⟩, hq_eq⟩
        have hrS := Finset.mem_filter.mp (Finset.mem_powerset.mp hA_pow hr)
        exact Finset.mem_erase.mpr ⟨by omega, hrS.1⟩
      choose f hf_mem hf_eq using hchoice
      have hf_inj : ∀ q1 (h1 : q1 ∈ S.erase p0) q2 (h2 : q2 ∈ S.erase p0), f q1 h1 = f q2 h2 → q1 = q2 := by
        intro q1 h1 q2 h2 heq
        rw [hf_eq q1 h1, hf_eq q2 h2, heq]
      have hterm_le : ∀ q (hq : q ∈ S.erase p0),
          (1 : ℝ) / (q : ℝ) ≤ (7 / 13 : ℝ) * ∏ p ∈ f q hq, ((1 : ℝ) / (p : ℝ)) := by
        intro q hq
        set A := f q hq
        have hA_mem := hf_mem q hq
        have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA_mem).1
        have hA_sub : A ⊆ T := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hA_mem)
        set d := ∏ p ∈ A, p
        have hd_ge7 : 7 ≤ d := by
          obtain ⟨r, hrA⟩ := hA_ne
          have hrS : r ∈ S := Finset.mem_of_mem_erase (hA_sub hrA)
          have hr7 : 7 ≤ r := le_trans hp0_7 (hmin r hrS)
          have hdvd : r ∣ d := Finset.dvd_prod_of_mem _ hrA
          have hdpos : 0 < d := Finset.prod_pos fun p hp => (hpr p (Finset.mem_of_mem_erase (hA_sub hp))).pos
          exact le_trans hr7 (Nat.le_of_dvd hdpos hdvd)
        have hq_eq : q = 2 * d - 1 := hf_eq q hq
        have hprod_inv : (∏ p ∈ A, ((1 : ℝ) / (p : ℝ))) = (1 : ℝ) / (d : ℝ) := by
          rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
        rw [hprod_inv]
        have hd_r : (7 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge7
        have hq_r : (q : ℝ) = 2 * (d : ℝ) - 1 := by
          rw [hq_eq, Nat.cast_sub (by omega)]; push_cast; ring
        rw [hq_r, div_mul_div_comm, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have hsum_er : ∑ q ∈ S.erase p0, (1 : ℝ) / (q : ℝ) ≤
          (7 / 13 : ℝ) * ∑ A ∈ T.powerset.erase ∅, ∏ p ∈ A, ((1 : ℝ) / (p : ℝ)) := by
        rw [Finset.mul_sum]
        calc ∑ q ∈ S.erase p0, (1 : ℝ) / (q : ℝ)
            = ∑ q ∈ (S.erase p0).attach, (1 : ℝ) / (q.1 : ℝ) := (Finset.sum_attach _ _).symm
          _ ≤ ∑ q ∈ (S.erase p0).attach, (7 / 13 : ℝ) * ∏ p ∈ f q.1 q.2, ((1 : ℝ) / (p : ℝ)) :=
              Finset.sum_le_sum fun q _ => hterm_le q.1 q.2
          _ = ∑ A ∈ (S.erase p0).attach.image (fun q => f q.1 q.2),
                (7 / 13 : ℝ) * ∏ p ∈ A, ((1 : ℝ) / (p : ℝ)) := by
              rw [Finset.sum_image]
              intro x _ y _ hxy
              exact Subtype.ext (hf_inj x.1 x.2 y.1 y.2 hxy)
          _ ≤ ∑ A ∈ T.powerset.erase ∅, (7 / 13 : ℝ) * ∏ p ∈ A, ((1 : ℝ) / (p : ℝ)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro A hA
                obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hA
                exact hf_mem q.1 q.2
              · intro A _ _
                positivity
      have hpow_sum : ∑ A ∈ T.powerset.erase ∅, ∏ p ∈ A, ((1 : ℝ) / (p : ℝ)) =
          (∏ p ∈ T, (1 + (1 : ℝ) / (p : ℝ))) - 1 := by
        have h0 : (∅ : Finset ℕ) ∈ T.powerset := Finset.empty_mem_powerset T
        have hadd := Finset.add_sum_erase T.powerset (fun A => ∏ p ∈ A, ((1 : ℝ) / (p : ℝ))) h0
        rw [Finset.prod_empty, ← Finset.prod_one_add] at hadd
        linarith
      have hprod_le_exp : ∏ p ∈ T, (1 + (1 : ℝ) / (p : ℝ)) ≤ Real.exp (∑ p ∈ T, (1 : ℝ) / (p : ℝ)) := by
        rw [Real.exp_sum]
        exact Finset.prod_le_prod (fun p _ => by positivity) (fun p _ => by
          rw [add_comm]; exact Real.add_one_le_exp _)
      have hexp_lt : Real.exp (∑ p ∈ T, (1 : ℝ) / (p : ℝ)) < 33 / 20 :=
        lt_trans (Real.exp_lt_exp.mpr hT_sum) exp_half_lt
      have hS_split : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) = (1 : ℝ) / (p0 : ℝ) + ∑ q ∈ S.erase p0, (1 : ℝ) / (q : ℝ) :=
        (Finset.add_sum_erase S (fun p => (1 : ℝ) / (p : ℝ)) hp0).symm
      have hp0_inv : (1 : ℝ) / (p0 : ℝ) ≤ 1 / 7 := by
        have hp0_r : (7 : ℝ) ≤ (p0 : ℝ) := by exact_mod_cast hp0_7
        exact one_div_le_one_div_of_le (by norm_num) hp0_r
      rw [hS_split]
      linarith

-- Divisibility lemma: if a is odd and d >= 1, then x + 1 ∣ x^a + 1!
lemma add_one_dvd_pow_add_one_of_odd {x a : ℕ} (ha : Odd a) : x + 1 ∣ x ^ a + 1 := by
  have hz : ((x : ℤ) + 1) ∣ (x : ℤ) ^ a + 1 := by
    have := ha.nat_add_dvd_pow_add_pow x 1
    simpa using (Int.natCast_dvd_natCast.mpr this)
  exact Int.natCast_dvd_natCast.mp (by push_cast at hz ⊢; exact hz)

-- Even simpler: if q ∈ n.primeFactors, 2*n = q + q^s, and s - 1 is odd, then (q + 1) / 2 ∣ n
-- and (q + 1) / 2 is a nonempty subset product of n.primeFactors.filter (· < q).
lemma half_succ_subset_prod {n q s : ℕ} (h : AllGood n) (hq : q ∈ n.primeFactors)
    (hs : 2 ≤ s) (hqs : 2 * n = q + q ^ s) (hodd_a : Odd (s - 1)) :
    ∃ A ∈ (n.primeFactors.filter (· < q)).powerset, A.Nonempty ∧ q = 2 * (∏ p ∈ A, p) - 1 := by
  have hn0 : n ≠ 0 := by have := h.1; omega
  have hsq := squarefree_of_allGood h
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := Odd.of_dvd_nat (odd_of_allGood h) (Nat.dvd_of_mem_primeFactors hq)
  set d := (q + 1) / 2
  have hd_eq : 2 * d = q + 1 := by obtain ⟨t, ht⟩ := hq_odd; omega
  have hd_gt1 : 1 < d := by have := hqp.two_le; obtain ⟨t, ht⟩ := hq_odd; omega
  have hd_lt : d < q := by obtain ⟨t, ht⟩ := hq_odd; omega
  have hq1_dvd : q + 1 ∣ 1 + q ^ (s - 1) := by
    rw [add_comm 1]; exact add_one_dvd_pow_add_one_of_odd hodd_a
  have h2n_eq : 2 * n = q * (1 + q ^ (s - 1)) := by
    have : q * q ^ (s - 1) = q ^ s := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    linarith
  have hd_dvd_2n : 2 * d ∣ 2 * n := by
    rw [hd_eq, h2n_eq]; exact dvd_mul_of_dvd_right hq1_dvd q
  have hd_dvd_n : d ∣ n := (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp hd_dvd_2n
  have hd_sq : Squarefree d := Squarefree.squarefree_of_dvd hd_dvd_n hsq
  have hd_prod : ∏ p ∈ d.primeFactors, p = d := prod_primeFactors_eq_of_squarefree (by omega) hd_sq
  refine ⟨d.primeFactors, Finset.mem_powerset.mpr fun p hp => ?_, ?_, ?_⟩
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp_le : p ≤ d := Nat.le_of_dvd (by omega) hpd
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hpd hd_dvd_n, hn0⟩, by omega⟩
  · obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩⟩
  · rw [hd_prod]; omega

-- If P % 4 = 3 divides n (AllGood n), then every q ∈ n.primeFactors with q ≠ P has s_q - 1 odd!
lemma odd_exp_sub_one_of_mod4_three {n P q s : ℕ} (hP : P ∈ n.primeFactors)
    (hP4 : P % 4 = 3) (hq : q ∈ n.primeFactors) (hqP : q ≠ P)
    (hs : 2 ≤ s) (hqs : 2 * n = q + q ^ s) : Odd (s - 1) := by
  have hPp := Nat.prime_of_mem_primeFactors hP
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hPn : P ∣ n := Nat.dvd_of_mem_primeFactors hP
  by_contra heven
  rw [Nat.not_odd_iff_even] at heven
  obtain ⟨k, hk⟩ := heven
  have h2n_eq : 2 * n = q * (1 + (q ^ k) ^ 2) := by
    have h1 : q ^ s = q * q ^ (s - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h2 : q ^ (s - 1) = (q ^ k) ^ 2 := by rw [hk, ← two_mul, mul_comm, pow_mul]
    rw [hqs, h1, h2]; ring
  have hP_dvd_2n : P ∣ q * (1 + (q ^ k) ^ 2) := h2n_eq ▸ dvd_mul_of_dvd_right hPn 2
  have hP_ndvd_q : ¬ P ∣ q := fun hd => hqP ((Nat.prime_dvd_prime_iff_eq hPp hqp).mp hd).symm
  have hP_dvd : P ∣ 1 + (q ^ k) ^ 2 := (hPp.dvd_mul.mp hP_dvd_2n).resolve_left hP_ndvd_q
  have : Fact P.Prime := ⟨hPp⟩
  have hneg1 : IsSquare (-1 : ZMod P) := by
    refine ⟨((q ^ k : ℕ) : ZMod P), ?_⟩
    have hz : ((1 + (q ^ k) ^ 2 : ℕ) : ZMod P) = 0 :=
      (ZMod.natCast_eq_zero_iff (1 + (q ^ k) ^ 2) P).mpr hP_dvd
    push_cast at hz ⊢
    linear_combination -hz
  rw [ZMod.exists_sq_eq_neg_one_iff] at hneg1
  omega

-- Helper: 3^a ≡ 28 [MOD 29] implies 14 ∣ a and Odd (a / 14)!
lemma three_pow_mod_29 {a : ℕ} (h : 3 ^ a % 29 = 28) : ∃ m : ℕ, Odd m ∧ a = 14 * m := by
  have h28 : 3 ^ 28 % 29 = 1 := by decide
  have hred : 3 ^ (a % 28) % 29 = 28 := by
    have hdiv : a = 28 * (a / 28) + a % 28 := (Nat.div_add_mod a 28).symm
    have hpow : 3 ^ a % 29 = (3 ^ (28 * (a / 28)) * 3 ^ (a % 28)) % 29 := by
      rw [← pow_add, ← hdiv]
    rw [hpow, Nat.mul_mod, pow_mul, Nat.pow_mod, h28, one_pow] at h
    simpa using h
  have hrem : a % 28 = 14 := by
    have hlt : a % 28 < 28 := Nat.mod_lt a (by norm_num)
    have hfin : ∀ r : Fin 28, 3 ^ r.1 % 29 = 28 → r.1 = 14 := by decide
    exact hfin ⟨a % 28, hlt⟩ hred
  refine ⟨2 * (a / 28) + 1, ⟨a / 28, rfl⟩, by omega⟩

-- Complete elimination of any prime P ≡ 3 (mod 4) dividing n (except n = 15)!
theorem eq_15_of_mod4_three {n P : ℕ} (h : AllGood n) (hP : P ∈ n.primeFactors) (hP4 : P % 4 = 3) :
    n = 15 := by
  have hPp := Nat.prime_of_mem_primeFactors hP
  have hgen : ∀ q ∈ n.primeFactors, q ≠ P →
      ∃ A ∈ (n.primeFactors.filter (· < q)).powerset, A.Nonempty ∧ q = 2 * (∏ p ∈ A, p) - 1 := by
    intro q hq hqP
    obtain ⟨s, hs, hqs⟩ := h.2.2 q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
    have hodd := odd_exp_sub_one_of_mod4_three hP hP4 hq hqP hs hqs
    exact half_succ_subset_prod h hq hs hqs hodd
  by_cases hP7 : 7 ≤ P
  · exfalso
    have hlt := subset_prod_sum_lt_half n.primeFactors P hP hP7
      (fun p hp => Nat.prime_of_mem_primeFactors hp) hgen
    have hgt := giuga_sum_gt_half h
    linarith
  · have hP3 : P = 3 := by
      have := hPp.two_le; omega
    subst hP3
    have hn0 : n ≠ 0 := by have := h.1; omega
    have hsq := squarefree_of_allGood h
    have hprod := prod_primeFactors_eq_of_squarefree hn0 hsq
    -- Every q ≠ 3 in n.primeFactors satisfies q % 3 = 2!
    have hq_mod3 : ∀ q ∈ n.primeFactors, q ≠ 3 → q % 3 = 2 := by
      intro q hq hq3
      have hqp := Nat.prime_of_mem_primeFactors hq
      obtain ⟨s, hs, hqs⟩ := h.2.2 q hqp (Nat.dvd_of_mem_primeFactors hq)
      have hodd := odd_exp_sub_one_of_mod4_three hP hP4 hq hq3 hs hqs
      have h3n : 3 ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hP) 2
      have h3ndvd : ¬ 3 ∣ q := fun hd => hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp hd).symm
      have hqmod_ne0 : q % 3 ≠ 0 := fun h0 => h3ndvd (Nat.dvd_of_mod_eq_zero h0)
      have h2n_mod : (2 * n) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3n
      obtain ⟨t, ht⟩ := hodd
      have hq_pow : q ^ s % 3 = 1 := by
        have hs_eq : s = 2 * (t + 1) := by omega
        have hsq1 : q ^ 2 % 3 = 1 := by
          rw [Nat.pow_mod]
          have : q % 3 = 1 ∨ q % 3 = 2 := by omega
          rcases this with h1 | h1 <;> simp [h1]
        rw [hs_eq, pow_mul, Nat.pow_mod, hsq1]; simp
      have hadd : (q + q ^ s) % 3 = 0 := hqs ▸ h2n_mod
      rw [Nat.add_mod, hq_pow] at hadd
      omega
    -- Every q ∈ n.primeFactors satisfies 3 ≤ q (since n is odd)
    have hge3 : ∀ q ∈ n.primeFactors, 3 ≤ q := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hq_odd := Odd.of_dvd_nat (odd_of_allGood h) (Nat.dvd_of_mem_primeFactors hq)
      obtain ⟨t, ht⟩ := hq_odd; have := hqp.two_le; omega
    -- Show 5 ∈ n.primeFactors: take min of n.primeFactors.erase 3!
    have hcard := two_le_primeFactors_card h
    have her_ne : (n.primeFactors.erase 3).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hP]; omega
    set q2 := (n.primeFactors.erase 3).min' her_ne
    have hq2_er : q2 ∈ n.primeFactors.erase 3 := Finset.min'_mem _ her_ne
    have hq2_mem : q2 ∈ n.primeFactors := Finset.mem_of_mem_erase hq2_er
    have hq2_ne3 : q2 ≠ 3 := (Finset.mem_erase.mp hq2_er).1
    have hq2_eq5 : q2 = 5 := by
      obtain ⟨A, hA_pow, hA_ne, hq2_eq⟩ := hgen q2 hq2_mem hq2_ne3
      have hA_sub : A ⊆ {3} := by
        intro r hr
        have hrF := Finset.mem_filter.mp (Finset.mem_powerset.mp hA_pow hr)
        by_contra hr3
        simp only [Finset.mem_singleton] at hr3
        have hr_er : r ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨hr3, hrF.1⟩
        have hle := Finset.min'_le _ r hr_er
        omega
      have hA_eq : A = {3} := by
        obtain ⟨r, hr⟩ := hA_ne
        have hr3 : r = 3 := Finset.mem_singleton.mp (hA_sub hr)
        exact Finset.Subset.antisymm hA_sub (Finset.singleton_subset_iff.mpr (hr3 ▸ hr))
      rw [hA_eq, Finset.prod_singleton] at hq2_eq
      omega
    have h5_mem : 5 ∈ n.primeFactors := hq2_eq5 ▸ hq2_mem
    -- If card = 2, then n.primeFactors = {3, 5}, so n = 15!
    by_cases hc2 : n.primeFactors.card = 2
    · have hsub : ({3, 5} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hS_eq : n.primeFactors = {3, 5} :=
        (Finset.eq_of_subset_of_card_le hsub (by rw [hc2, Finset.card_pair (by norm_num)])).symm
      rw [← hprod, hS_eq, Finset.prod_pair (by norm_num)]; norm_num
    · -- card >= 3: take min of n.primeFactors \ {3, 5}
      exfalso
      set R := (n.primeFactors.erase 3).erase 5
      have hR_ne : R.Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by norm_num, h5_mem⟩),
            Finset.card_erase_of_mem hP]
        omega
      set q3 := R.min' hR_ne
      have hq3_R : q3 ∈ R := Finset.min'_mem R hR_ne
      have hq3_ne5 : q3 ≠ 5 := (Finset.mem_erase.mp hq3_R).1
      have hq3_er3 : q3 ∈ n.primeFactors.erase 3 := Finset.mem_of_mem_erase hq3_R
      have hq3_ne3 : q3 ≠ 3 := (Finset.mem_erase.mp hq3_er3).1
      have hq3_mem : q3 ∈ n.primeFactors := Finset.mem_of_mem_erase hq3_er3
      have hq3_eq29 : q3 = 29 := by
        obtain ⟨A, hA_pow, hA_ne, hq3_eq⟩ := hgen q3 hq3_mem hq3_ne3
        have hA_sub : A ⊆ {3, 5} := by
          intro r hr
          have hrF := Finset.mem_filter.mp (Finset.mem_powerset.mp hA_pow hr)
          by_contra hr35
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr35
          push Not at hr35
          have hrR : r ∈ R := Finset.mem_erase.mpr ⟨hr35.2, Finset.mem_erase.mpr ⟨hr35.1, hrF.1⟩⟩
          have hle := Finset.min'_le R r hrR
          omega
        have hA_cases : A = {3} ∨ A = {5} ∨ A = {3, 5} := by
          by_cases h3A : 3 ∈ A <;> by_cases h5A : 5 ∈ A
          · right; right; apply Finset.Subset.antisymm hA_sub
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · left; apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h3A)
            intro x hx; have := hA_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl
            · rfl
            · exact absurd hx h5A
          · right; left; apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h5A)
            intro x hx; have := hA_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl
            · exact absurd hx h3A
            · rfl
          · exfalso; obtain ⟨r, hr⟩ := hA_ne
            have := hA_sub hr; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction
        rcases hA_cases with rfl | rfl | rfl
        · rw [Finset.prod_singleton] at hq3_eq; omega
        · rw [Finset.prod_singleton] at hq3_eq
          have h9 : q3 = 9 := by omega
          have h9p : Nat.Prime 9 := h9 ▸ Nat.prime_of_mem_primeFactors hq3_mem
          norm_num at h9p
        · rw [Finset.prod_pair (by norm_num)] at hq3_eq; omega
      have h29_mem : 29 ∈ n.primeFactors := hq3_eq29 ▸ hq3_mem
      have h29_dvd : 29 ∣ n := Nat.dvd_of_mem_primeFactors h29_mem
      -- Look at p = 3: 2 * n = 3 + 3 ^ s3, so 29 ∣ 1 + 3 ^ (s3 - 1)
      obtain ⟨s3, hs3, h3eq⟩ := h.2.2 3 Nat.prime_three (Nat.dvd_of_mem_primeFactors hP)
      have h2n3 : 2 * n = 3 * (1 + 3 ^ (s3 - 1)) := by
        have : 3 * 3 ^ (s3 - 1) = 3 ^ s3 := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        linarith
      have h29_dvd_sum : 29 ∣ 1 + 3 ^ (s3 - 1) := by
        have h1 : 29 ∣ 3 * (1 + 3 ^ (s3 - 1)) := h2n3 ▸ dvd_mul_of_dvd_right h29_dvd 2
        exact ((by norm_num : Nat.Prime 29).dvd_mul.mp h1).resolve_left (by norm_num)
      have hmod29 : 3 ^ (s3 - 1) % 29 = 28 := by
        have h0 : (1 + 3 ^ (s3 - 1)) % 29 = 0 := Nat.mod_eq_zero_of_dvd h29_dvd_sum
        omega
      obtain ⟨m, hm_odd, hm_eq⟩ := three_pow_mod_29 hmod29
      have hdvd14 : 3 ^ 14 + 1 ∣ 3 ^ (s3 - 1) + 1 := by
        rw [hm_eq, pow_mul]
        exact add_one_dvd_pow_add_one_of_odd hm_odd
      have h16493_dvd : 16493 ∣ 3 ^ 14 + 1 := by norm_num
      have h16493_prime : Nat.Prime 16493 := by norm_num
      have h16493_2n : 16493 ∣ 2 * n := by
        rw [h2n3, add_comm 1]
        exact dvd_mul_of_dvd_right (dvd_trans h16493_dvd hdvd14) 3
      have h16493_n : 16493 ∣ n := (h16493_prime.dvd_mul.mp h16493_2n).resolve_left (by norm_num)
      have h16493_mem : 16493 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h16493_prime, h16493_n, hn0⟩
      -- Now (16493 + 1) / 2 = 3 * 2749 divides n!
      obtain ⟨s16, hs16, h16eq⟩ := h.2.2 16493 h16493_prime h16493_n
      have hodd16 := odd_exp_sub_one_of_mod4_three hP hP4 h16493_mem (by norm_num) hs16 h16eq
      obtain ⟨A, hA_pow, _, h16_prod⟩ := half_succ_subset_prod h h16493_mem hs16 h16eq hodd16
      have hprod_eq : ∏ p ∈ A, p = 8247 := by omega
      have h8247_dvd : 8247 ∣ n := by
        rw [← hprod_eq, ← hprod]
        apply Finset.prod_dvd_prod_of_subset
        intro r hr
        exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hA_pow hr)).1
      have h2749_dvd : 2749 ∣ n := dvd_trans (by norm_num : 2749 ∣ 8247) h8247_dvd
      have h2749_prime : Nat.Prime 2749 := by norm_num
      have h2749_mem : 2749 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h2749_prime, h2749_dvd, hn0⟩
      have hbad := hq_mod3 2749 h2749_mem (by norm_num)
      norm_num at hbad

-- Now if AllGood n and n ≠ 15, every p ∈ n.primeFactors has p % 4 = 1,
-- and either all p % 12 = 1 or all p % 12 = 5!
lemma all_mod4_one {n : ℕ} (h : AllGood n) (hn15 : n ≠ 15) :
    ∀ p ∈ n.primeFactors, p % 4 = 1 := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp_odd := Odd.of_dvd_nat (odd_of_allGood h) (Nat.dvd_of_mem_primeFactors hp)
  have hne3 : p % 4 ≠ 3 := fun h3 => hn15 (eq_15_of_mod4_three h hp h3)
  obtain ⟨t, ht⟩ := hp_odd; omega

lemma all_mod12_same {n : ℕ} (h : AllGood n) (hn15 : n ≠ 15) :
    (∀ p ∈ n.primeFactors, p % 12 = 1) ∨ (∀ p ∈ n.primeFactors, p % 12 = 5) := by
  have h4 := all_mod4_one h hn15
  have hno3 : 3 ∉ n.primeFactors := fun h3 => by have := h4 3 h3; omega
  have h2n_mod3 : (2 * n) % 3 = 1 ∨ (2 * n) % 3 = 2 := by
    have h3ndvd : ¬ 3 ∣ 2 * n := fun hd =>
      hno3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
        (Nat.prime_three.dvd_mul.mp hd).resolve_left (by norm_num), by have := h.1; omega⟩)
    have : (2 * n) % 3 ≠ 0 := fun h0 => h3ndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  rcases h2n_mod3 with h1 | h2
  · right
    intro p hp
    have hp4 := h4 p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨s, hs, hps⟩ := h.2.2 p hpp (Nat.dvd_of_mem_primeFactors hp)
    have h3ne : p % 3 ≠ 0 := fun h0 =>
      hno3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h0) ▸ hp)
    have hmod : (p + p ^ s) % 3 = 1 := hps ▸ h1
    by_cases hp3 : p % 3 = 1
    · exfalso
      rw [Nat.add_mod, Nat.pow_mod, hp3] at hmod
      norm_num at hmod
    · omega
  · left
    intro p hp
    have hp4 := h4 p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    obtain ⟨s, hs, hps⟩ := h.2.2 p hpp (Nat.dvd_of_mem_primeFactors hp)
    have h3ne : p % 3 ≠ 0 := fun h0 =>
      hno3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h0) ▸ hp)
    have hmod : (p + p ^ s) % 3 = 2 := hps ▸ h2
    by_cases hp3 : p % 3 = 2
    · exfalso
      rw [Nat.add_mod, Nat.pow_mod, hp3] at hmod
      rcases Nat.even_or_odd s with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hsq : 2 ^ (t + t) % 3 = 1 := by
          rw [show t + t = 2 * t by ring, pow_mul, Nat.pow_mod]; norm_num
        rw [hsq] at hmod; norm_num at hmod
      · have hsq : 2 ^ (2 * t + 1) % 3 = 2 := by
          rw [pow_add, pow_one, Nat.mul_mod, pow_mul, Nat.pow_mod]; norm_num
        rw [hsq] at hmod; norm_num at hmod
    · omega

-- In the 5 mod 12 class, every s - 1 is EVEN (since 3 ∤ 2n = p(1 + p^(s-1)))!
lemma even_exp_sub_one_of_mod12_five {n p s : ℕ} (h : AllGood n) (_hn15 : n ≠ 15)
    (h5 : ∀ q ∈ n.primeFactors, q % 12 = 5) (hp : p ∈ n.primeFactors)
    (hs : 2 ≤ s) (hps : 2 * n = p + p ^ s) : Even (s - 1) := by
  have hp5 := h5 p hp
  have hno3 : 3 ∉ n.primeFactors := fun h3 => by have := h5 3 h3; omega
  have h3ndvd : ¬ 3 ∣ 2 * n := fun hd =>
    hno3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
      (Nat.prime_three.dvd_mul.mp hd).resolve_left (by norm_num), by have := h.1; omega⟩)
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  have h2n_eq : 2 * n = p * (1 + p ^ (s - 1)) := by
    have : p * p ^ (s - 1) = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    linarith
  have hdvd : p + 1 ∣ 1 + p ^ (s - 1) := by
    rw [add_comm 1]; exact add_one_dvd_pow_add_one_of_odd hnot
  have h3p1 : 3 ∣ p + 1 := by omega
  exact h3ndvd (h2n_eq ▸ dvd_mul_of_dvd_right (dvd_trans h3p1 hdvd) p)

-- LTE for p = 2: if x % 4 = 1 and a >= 1, then (x^a - 1).factorization 2 = (x - 1).factorization 2 + a.factorization 2!
lemma lte_two_odd {x m : ℕ} (hx : x % 4 = 1) (hx1 : 1 < x) (hm : Odd m) :
    (x ^ m - 1).factorization 2 = (x - 1).factorization 2 := by
  have hm_pos : 0 < m := by obtain ⟨t, rfl⟩ := hm; omega
  have hx_pos : 1 ≤ x ^ m := Nat.one_le_pow m x (by omega)
  -- x^m - 1 = (x - 1) * ∑_{i < m} x^i, and the sum is odd!
  have hgeom : (x - 1) * ∑ i ∈ Finset.range m, x ^ i = x ^ m - 1 := by
    zify [show 1 ≤ x by omega, hx_pos]
    have := geom_sum_mul (x : ℤ) m
    linarith
  have hsum_odd : (∑ i ∈ Finset.range m, x ^ i) % 2 = 1 := by
    have h1 : ∀ k, (∑ i ∈ Finset.range k, x ^ i) % 2 = k % 2 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.add_mod, ih]
        have hxk : x ^ k % 2 = 1 := by rw [Nat.pow_mod, show x % 2 = 1 by omega]; simp
        rw [hxk]; omega
    rw [h1 m]
    exact Nat.odd_iff.mp hm
  have hsum_ne : ∑ i ∈ Finset.range m, x ^ i ≠ 0 := by intro h0; rw [h0] at hsum_odd; norm_num at hsum_odd
  rw [← hgeom, Nat.factorization_mul (by omega) hsum_ne, Finsupp.add_apply]
  have h2ndvd : ¬ 2 ∣ ∑ i ∈ Finset.range m, x ^ i := by omega
  rw [Nat.factorization_eq_zero_of_not_dvd h2ndvd, add_zero]

lemma lte_two {x a : ℕ} (hx : x % 4 = 1) (hx1 : 1 < x) (ha : 0 < a) :
    (x ^ a - 1).factorization 2 = (x - 1).factorization 2 + a.factorization 2 := by
  set k := a.factorization 2
  have h2k : 2 ^ k ∣ a := Nat.ordProj_dvd a 2
  obtain ⟨m, hm⟩ := h2k
  have hcop : Nat.Coprime 2 (a / 2 ^ k) := Nat.coprime_ordCompl Nat.prime_two (by omega)
  have hm_eq : a / 2 ^ k = m := by rw [hm]; exact Nat.mul_div_cancel_left m (pow_pos (by norm_num) k)
  rw [hm_eq] at hcop
  have hm_odd : Odd m := Nat.coprime_two_left.mp hcop
  rw [hm, pow_mul]
  have hx2k_mod : x ^ (2 ^ k) % 4 = 1 := by
    rw [Nat.pow_mod, hx]; simp
  have hx2k_gt1 : 1 < x ^ (2 ^ k) := one_lt_pow₀ hx1 (by positivity)
  rw [lte_two_odd hx2k_mod hx2k_gt1 hm_odd]
  -- Now prove by induction on k that (x^(2^k) - 1).factorization 2 = (x - 1).factorization 2 + k!
  suffices hpow2 : ∀ t, (x ^ (2 ^ t) - 1).factorization 2 = (x - 1).factorization 2 + t from hpow2 k
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : x ^ (2 ^ (t + 1)) - 1 = (x ^ (2 ^ t) - 1) * (x ^ (2 ^ t) + 1) := by
      have h1 : 1 ≤ x ^ (2 ^ t) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ x ^ (2 ^ (t + 1)) := Nat.one_le_pow _ _ (by omega)
      zify [h1, h2]
      rw [pow_succ, pow_mul]
      ring
    have hxt_mod : x ^ (2 ^ t) % 4 = 1 := by rw [Nat.pow_mod, hx]; simp
    have hxt_gt1 : 1 < x ^ (2 ^ t) := one_lt_pow₀ hx1 (by positivity)
    have hadd_v2 : (x ^ (2 ^ t) + 1).factorization 2 = 1 := by
      have h2dvd : 2 ∣ x ^ (2 ^ t) + 1 := by omega
      have h4ndvd : ¬ 2 ^ 2 ∣ x ^ (2 ^ t) + 1 := by omega
      have hge1 : 1 ≤ (x ^ (2 ^ t) + 1).factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2dvd
      have hlt2 : ¬ 2 ≤ (x ^ (2 ^ t) + 1).factorization 2 := fun hle =>
        h4ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hle)
      omega
    rw [hsplit, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, ih, hadd_v2]
    omega

-- Order lemma: if p^a ≡ -1 (mod q) for odd prime q, then a.factorization 2 + 1 ≤ (q - 1).factorization 2!
lemma v2_le_of_pow_add_one_dvd {p q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : 0 < a)
    (hdvd : q ∣ p ^ a + 1) : a.factorization 2 + 1 ≤ (q - 1).factorization 2 := by
  have : Fact q.Prime := ⟨hq⟩
  set k := a.factorization 2
  have h2k : 2 ^ k ∣ a := Nat.ordProj_dvd a 2
  obtain ⟨m, hm⟩ := h2k
  have hcop : Nat.Coprime 2 (a / 2 ^ k) := Nat.coprime_ordCompl Nat.prime_two (by omega)
  have hm_eq : a / 2 ^ k = m := by rw [hm]; exact Nat.mul_div_cancel_left m (pow_pos (by norm_num) k)
  rw [hm_eq] at hcop
  have hm_odd : Odd m := Nat.coprime_two_left.mp hcop
  set z : ZMod q := (p : ZMod q)
  have hz_pow : z ^ a = -1 := by
    have h0 : ((p ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at h0
    linear_combination h0
  have hz_2a : z ^ (2 * a) = 1 := by
    rw [mul_comm, pow_mul, hz_pow]; norm_num
  have hord_dvd_2a : orderOf z ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr hz_2a
  have hord_ndvd_a : ¬ orderOf z ∣ a := by
    intro hd
    have h1 : z ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hz_pow] at h1
    have h2 : (2 : ZMod q) = 0 := by linear_combination -h1
    have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num) hq2'
    have := hq.two_le; omega
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hz_pow
    exact one_ne_zero (by linear_combination hz_pow : (1 : ZMod q) = 0)
  have hord_pos : 0 < orderOf z := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * a, by omega, hz_2a⟩)
  have h2k1_dvd_ord : 2 ^ (k + 1) ∣ orderOf z := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (by omega)]
    by_contra hlt
    have hle : (orderOf z).factorization 2 ≤ k := by omega
    apply hord_ndvd_a
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    intro r
    by_cases hr2 : r = 2
    · subst hr2; exact hle
    · have hle2a := (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hord_dvd_2a r
      rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
          Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hr2), zero_add] at hle2a
      exact hle2a
  have hfermat : z ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz_ne
  have hord_dvd_q1 : orderOf z ∣ q - 1 := orderOf_dvd_iff_pow_eq_one.mpr hfermat
  have h2k1_dvd_q1 : 2 ^ (k + 1) ∣ q - 1 := dvd_trans h2k1_dvd_ord hord_dvd_q1
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by have := hq.two_le; omega)).mp h2k1_dvd_q1

-- MAIN 2-ADIC STRUCTURAL THEOREM:
-- For ALL p ∈ n.primeFactors (AllGood n, n ≠ 15), if 2n = p + p^s (s ≥ 2),
-- then (s - 1).factorization 2 < (p - 1).factorization 2!
theorem v2_exp_lt_v2_sub_one {n p s : ℕ} (h : AllGood n) (hn15 : n ≠ 15)
    (hp : p ∈ n.primeFactors) (hs : 2 ≤ s) (hps : 2 * n = p + p ^ s) :
    (s - 1).factorization 2 < (p - 1).factorization 2 := by
  have h4 := all_mod4_one h hn15
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp4 := h4 p hp
  have hn0 : n ≠ 0 := by have := h.1; omega
  have hsq := squarefree_of_allGood h
  have hprod := prod_primeFactors_eq_of_squarefree hn0 hsq
  set e := (p - 1).factorization 2
  set k := (s - 1).factorization 2
  have he2 : 2 ≤ e :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by have := hpp.two_le; omega)).mp (by omega : 2 ^ 2 ∣ p - 1)
  by_contra hge
  have hke : e ≤ k := by omega
  -- Every q ∈ n.primeFactors with q ≠ p has q ≡ 1 (mod 2^(e+1))!
  have hq_mod : ∀ q ∈ n.primeFactors, q ≠ p → 2 ^ (e + 1) ∣ q - 1 := by
    intro q hq hqp
    have hqq := Nat.prime_of_mem_primeFactors hq
    have hqn := Nat.dvd_of_mem_primeFactors hq
    have h2n_eq : 2 * n = p * (1 + p ^ (s - 1)) := by
      have : p * p ^ (s - 1) = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      linarith
    have hq_2n : q ∣ p * (1 + p ^ (s - 1)) := h2n_eq ▸ dvd_mul_of_dvd_right hqn 2
    have hq_ndvd_p : ¬ q ∣ p := fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hqq hpp).mp hd)
    have hq_dvd : q ∣ p ^ (s - 1) + 1 := by
      rw [add_comm]; exact (hqq.dvd_mul.mp hq_2n).resolve_left hq_ndvd_p
    have hv := v2_le_of_pow_add_one_dvd hqq (by have := h4 q hq; omega) (by omega) hq_dvd
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by have := hqq.two_le; omega)).mpr (by omega)
  -- Wait: for EVERY q ∈ n.primeFactors with q ≠ p, compute (n / q) mod 2^(e+1)!
  -- Since n = p * q * (∏ r ∈ (n.primeFactors.erase p).erase q, r), and every r ≡ 1 (mod 2^(e+1)),
  -- we have n / q ≡ p (mod 2^(e+1)), so ¬ (2^(e+1) ∣ n / q - 1)!
  have hnq_not_dvd : ∀ q ∈ n.primeFactors, q ≠ p → ¬ 2 ^ (e + 1) ∣ n / q - 1 := by
    intro q hq hqp hdvd
    have hqq := Nat.prime_of_mem_primeFactors hq
    set R := (n.primeFactors.erase p).erase q
    have hnq_eq : n / q = p * ∏ r ∈ R, r := by
      apply Nat.div_eq_of_eq_mul_left hqq.pos
      have h1 := Finset.mul_prod_erase n.primeFactors id hp
      have hq_er : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
      have h2 := Finset.mul_prod_erase (n.primeFactors.erase p) id hq_er
      simp only [id] at h1 h2
      rw [← hprod, ← h1, ← h2]
      ring
    have hR_mod : (∏ r ∈ R, r) % 2 ^ (e + 1) = 1 := by
      have hgen : ∀ T : Finset ℕ, (∀ r ∈ T, r % 2 ^ (e + 1) = 1) → (∏ r ∈ T, r) % 2 ^ (e + 1) = 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _; simp
        | insert a T ha ih =>
          intro hT
          rw [Finset.prod_insert ha, Nat.mul_mod, hT a (Finset.mem_insert_self _ _),
              ih (fun r hr => hT r (Finset.mem_insert_of_mem hr)), one_mul]
          exact Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ e + 1); omega)
      apply hgen R
      intro r hr
      have hr_er := Finset.mem_of_mem_erase hr
      have hr_mem := Finset.mem_of_mem_erase hr_er
      have hr_nep : r ≠ p := (Finset.mem_erase.mp hr_er).1
      have hdiv := hq_mod r hr_mem hr_nep
      have hr_ge1 : 1 ≤ r := (Nat.prime_of_mem_primeFactors hr_mem).pos
      obtain ⟨c, hc⟩ := hdiv
      have hreq : r = 2 ^ (e + 1) * c + 1 := by omega
      rw [hreq, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ e + 1); omega)
    have hnq_mod : (n / q) % 2 ^ (e + 1) = p % 2 ^ (e + 1) := by
      rw [hnq_eq, Nat.mul_mod, hR_mod, mul_one, Nat.mod_mod]
    have hnq_ge1 : 1 ≤ n / q := by
      rw [hnq_eq]; exact Nat.mul_pos hpp.pos (Finset.prod_pos fun r hr =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).pos)
    obtain ⟨c, hc⟩ := hdvd
    have hnq1 : n / q = 2 ^ (e + 1) * c + 1 := by omega
    have hnq_mod1 : (n / q) % 2 ^ (e + 1) = 1 := by
      rw [hnq1, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ e + 1); omega)
    rw [hnq_mod1] at hnq_mod
    have hp_dvd : 2 ^ (e + 1) ∣ p - 1 := by
      have hp1 : 1 ≤ p := hpp.pos
      have hsub : (p - 1) % 2 ^ (e + 1) = 0 := by
        have hp_eq : p = 2 ^ (e + 1) * (p / 2 ^ (e + 1)) + p % 2 ^ (e + 1) := (Nat.div_add_mod p _).symm
        rw [← hnq_mod] at hp_eq
        have : p - 1 = 2 ^ (e + 1) * (p / 2 ^ (e + 1)) := by omega
        rw [this]; exact Nat.mul_mod_right _ _
      exact Nat.dvd_of_mod_eq_zero hsub
    have he1 : e + 1 ≤ e :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by have := hpp.two_le; omega)).mp hp_dvd
    omega
  -- Now for EVERY q ∈ n.primeFactors with q ≠ p, its exponent s_q - 1 MUST be odd!
  -- Because if 2 ∣ s_q - 1, then v2(n / q - 1) = v2(q^(s_q-1) - 1) - 1 = v2(q - 1) + v2(s_q - 1) - 1 >= (e+1) + 1 - 1 = e + 1!
  have hall_odd : ∀ q ∈ n.primeFactors, q ≠ p →
      ∃ A ∈ (n.primeFactors.filter (· < q)).powerset, A.Nonempty ∧ q = 2 * (∏ r ∈ A, r) - 1 := by
    intro q hq hqp
    have hqq := Nat.prime_of_mem_primeFactors hq
    obtain ⟨sq, hsq2, hqeq⟩ := h.2.2 q hqq (Nat.dvd_of_mem_primeFactors hq)
    have hodd_sq : Odd (sq - 1) := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      have h2dvd_sq : 2 ∣ sq - 1 := even_iff_two_dvd.mp hnot
      have hv2_sq : 1 ≤ (sq - 1).factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2dvd_sq
      have hv2_q1 : e + 1 ≤ (q - 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by have := hqq.two_le; omega)).mp (hq_mod q hq hqp)
      have hlte := lte_two (h4 q hq) hqq.one_lt (by omega : 0 < sq - 1)
      have hnq_id : 2 * (n / q - 1) = q ^ (sq - 1) - 1 := by
        have hqpow : q * q ^ (sq - 1) = q ^ sq := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hnq_eq : 2 * (n / q) = 1 + q ^ (sq - 1) := by
          apply Nat.eq_of_mul_eq_mul_left hqq.pos
          have hqn : q * (n / q) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
          linarith
        have hnq_ge1 : 1 ≤ n / q := by
          have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
          exact (Nat.le_div_iff_mul_le hqq.pos).mpr (by omega)
        have hqp1 : 1 ≤ q ^ (sq - 1) := Nat.one_le_pow _ _ hqq.pos
        omega
      have hv2_nq : (n / q - 1).factorization 2 + 1 = (q ^ (sq - 1) - 1).factorization 2 := by
        have hne0 : n / q - 1 ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hnq_id
          have : 1 < q ^ (sq - 1) := one_lt_pow₀ hqq.one_lt (by omega)
          omega
        rw [← hnq_id, Nat.factorization_mul (by norm_num) hne0, Finsupp.add_apply,
            Nat.prime_two.factorization_self, add_comm]
      have hdvd_e1 : 2 ^ (e + 1) ∣ n / q - 1 := by
        have hne0 : n / q - 1 ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hnq_id
          have : 1 < q ^ (sq - 1) := one_lt_pow₀ hqq.one_lt (by omega)
          omega
        exact (Nat.prime_two.pow_dvd_iff_le_factorization hne0).mpr (by omega)
      exact hnq_not_dvd q hq hqp hdvd_e1
    exact half_succ_subset_prod h hq hsq2 hqeq hodd_sq
  -- Now apply subset_prod_sum_lt_half! Wait: need 7 ≤ p!
  -- Could p = 5? If p = 5, then we are in the 5 mod 12 class, where every sq - 1 is EVEN (contradicting hall_odd)!
  by_cases hp7 : 7 ≤ p
  · have hlt := subset_prod_sum_lt_half n.primeFactors p hp hp7
      (fun r hr => Nat.prime_of_mem_primeFactors hr) hall_odd
    have hgt := giuga_sum_gt_half h
    linarith
  · have hp5 : p = 5 := by have := hpp.two_le; omega
    subst hp5
    -- Since 5 ∈ n.primeFactors and 5 % 12 = 5, we are in the 5 mod 12 class!
    have h5class : ∀ q ∈ n.primeFactors, q % 12 = 5 := by
      rcases all_mod12_same h hn15 with h1 | h5
      · have := h1 5 hp; omega
      · exact h5
    -- Since card ≥ 2, pick q ≠ 5 in n.primeFactors; hall_odd says sq - 1 is odd, contradicting even_exp_sub_one_of_mod12_five!
    have hcard := two_le_primeFactors_card h
    obtain ⟨q, hq, hq5⟩ := Finset.exists_mem_ne (by omega : 1 < n.primeFactors.card) 5
    have hqq := Nat.prime_of_mem_primeFactors hq
    obtain ⟨sq, hsq2, hqeq⟩ := h.2.2 q hqq (Nat.dvd_of_mem_primeFactors hq)
    have heven := even_exp_sub_one_of_mod12_five h hn15 h5class hq hsq2 hqeq
    -- Wait: repeat the contradiction from hnq_not_dvd directly!
    have h2dvd_sq : 2 ∣ sq - 1 := even_iff_two_dvd.mp heven
    have hv2_sq : 1 ≤ (sq - 1).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2dvd_sq
    have hv2_q1 : e + 1 ≤ (q - 1).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by have := hqq.two_le; omega)).mp (hq_mod q hq hq5)
    have hlte := lte_two (h4 q hq) hqq.one_lt (by omega : 0 < sq - 1)
    have hnq_id : 2 * (n / q - 1) = q ^ (sq - 1) - 1 := by
      have hqpow : q * q ^ (sq - 1) = q ^ sq := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hnq_eq : 2 * (n / q) = 1 + q ^ (sq - 1) := by
        apply Nat.eq_of_mul_eq_mul_left hqq.pos
        have hqn : q * (n / q) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
        linarith
      have hnq_ge1 : 1 ≤ n / q := (Nat.le_div_iff_mul_le hqq.pos).mpr
        (by have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq); omega)
      have hqp1 : 1 ≤ q ^ (sq - 1) := Nat.one_le_pow _ _ hqq.pos
      omega
    have hne0 : n / q - 1 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hnq_id
      have : 1 < q ^ (sq - 1) := one_lt_pow₀ hqq.one_lt (by omega); omega
    have hv2_nq : (n / q - 1).factorization 2 + 1 = (q ^ (sq - 1) - 1).factorization 2 := by
      rw [← hnq_id, Nat.factorization_mul (by norm_num) hne0, Finsupp.add_apply,
          Nat.prime_two.factorization_self, add_comm]
    exact hnq_not_dvd q hq hq5 ((Nat.prime_two.pow_dvd_iff_le_factorization hne0).mpr (by omega))

-- Corollary: every prime p ∈ n.primeFactors has (p^(2^k) + 1) / 2 ∣ n for some k < v2(p-1)
-- (and 1 ≤ k in the 5 mod 12 class)!
lemma pow_two_pow_add_one_dvd {n p : ℕ} (h : AllGood n) (hn15 : n ≠ 15) (hp : p ∈ n.primeFactors) :
    ∃ k, k < (p - 1).factorization 2 ∧
      ((∀ q ∈ n.primeFactors, q % 12 = 5) → 1 ≤ k) ∧
      (p ^ (2 ^ k) + 1) / 2 ∣ n := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  obtain ⟨s, hs, hps⟩ := h.2.2 p hpp (Nat.dvd_of_mem_primeFactors hp)
  set k := (s - 1).factorization 2
  have hk_lt : k < (p - 1).factorization 2 := v2_exp_lt_v2_sub_one h hn15 hp hs hps
  have h2k : 2 ^ k ∣ s - 1 := Nat.ordProj_dvd (s - 1) 2
  obtain ⟨m, hm⟩ := h2k
  have hcop : Nat.Coprime 2 ((s - 1) / 2 ^ k) := Nat.coprime_ordCompl Nat.prime_two (by omega)
  have hm_eq : (s - 1) / 2 ^ k = m := by rw [hm]; exact Nat.mul_div_cancel_left m (pow_pos (by norm_num) k)
  rw [hm_eq] at hcop
  have hm_odd : Odd m := Nat.coprime_two_left.mp hcop
  have hdvd_pow : p ^ (2 ^ k) + 1 ∣ p ^ (s - 1) + 1 := by
    rw [hm, pow_mul]; exact add_one_dvd_pow_add_one_of_odd hm_odd
  have h2n_eq : 2 * n = p * (p ^ (s - 1) + 1) := by
    have : p * p ^ (s - 1) = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    linarith
  have heven_p : 2 ∣ p ^ (2 ^ k) + 1 := by
    have hp_odd := Odd.of_dvd_nat (odd_of_allGood h) (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨t, ht⟩ := hp_odd
    have : p ^ (2 ^ k) % 2 = 1 := by rw [Nat.pow_mod, show p % 2 = 1 by omega]; simp
    omega
  have h2_mul : 2 * ((p ^ (2 ^ k) + 1) / 2) = p ^ (2 ^ k) + 1 := Nat.mul_div_cancel' heven_p
  have hdvd_2n : 2 * ((p ^ (2 ^ k) + 1) / 2) ∣ 2 * n := by
    rw [h2_mul, h2n_eq]; exact dvd_mul_of_dvd_right hdvd_pow p
  refine ⟨k, hk_lt, ?_, (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp hdvd_2n⟩
  intro h5
  have hev := even_exp_sub_one_of_mod12_five h hn15 h5 hp hs hps
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (even_iff_two_dvd.mp hev)

-- Immediate consequence: 5 ∉ n.primeFactors!
lemma five_not_mem_primeFactors {n : ℕ} (h : AllGood n) (hn15 : n ≠ 15) :
    5 ∉ n.primeFactors := by
  intro h5
  rcases all_mod12_same h hn15 with h1 | h5c
  · have := h1 5 h5; omega
  · obtain ⟨k, hk_lt, hk1, hdvd⟩ := pow_two_pow_add_one_dvd h hn15 h5
    have he5 : (5 - 1).factorization 2 = 2 := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [show 5 - 1 = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have hk_eq : k = 1 := by have := hk1 h5c; omega
    subst hk_eq
    have h13 : 13 ∣ n := by norm_num at hdvd; exact hdvd
    have h13m : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h13, by have := h.1; omega⟩
    have := h5c 13 h13m; omega

end OMA.A265402.Step2

-- ==================== Step3_Sieve.lean ====================

namespace OMA.A265402.Step3

-- ============================================================================
-- Part A: Elementary Selberg upper bound sieve on (B, t] for p ≡ a (mod 12)
-- ============================================================================

def Dset (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter (fun d => Nat.Coprime d 12 ∧ Squarefree d)

noncomputable def Gval (z : ℕ) : ℝ :=
  ∑ d ∈ Dset z, (1 : ℝ) / (Nat.totient d : ℝ)

lemma one_mem_Dset {z : ℕ} (hz : 1 ≤ z) : 1 ∈ Dset z := by
  simp [Dset, hz]

lemma Dset_pos {z d : ℕ} (hd : d ∈ Dset z) : 0 < d := by
  have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega

lemma Dset_le {z d : ℕ} (hd : d ∈ Dset z) : d ≤ z :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2

lemma Dset_cop {z d : ℕ} (hd : d ∈ Dset z) : Nat.Coprime d 12 :=
  (Finset.mem_filter.mp hd).2.1

lemma Dset_sqfree {z d : ℕ} (hd : d ∈ Dset z) : Squarefree d :=
  (Finset.mem_filter.mp hd).2.2

lemma Dset_dvd_mem {z d r : ℕ} (hr : r ∈ Dset z) (hdr : d ∣ r) : d ∈ Dset z := by
  have hrpos := Dset_pos hr
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdr hrpos
  have hdle : d ≤ z := le_trans (Nat.le_of_dvd hrpos hdr) (Dset_le hr)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle⟩,
    (Dset_cop hr).coprime_dvd_left hdr, (Dset_sqfree hr).squarefree_of_dvd hdr⟩

lemma Gval_pos {z : ℕ} (hz : 1 ≤ z) : 0 < Gval z := by
  have h1 : 1 ∈ Dset z := one_mem_Dset hz
  have hle : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ Gval z :=
    Finset.single_le_sum (f := fun d => (1 : ℝ) / (Nat.totient d : ℝ))
      (fun d _ => by positivity) h1
  norm_num at hle
  linarith

lemma totient_div_eq_sum_divisors {d : ℕ} (hd0 : d ≠ 0) (hsq : Squarefree d) :
    (d : ℝ) / (Nat.totient d : ℝ) = ∑ e ∈ d.divisors, (1 : ℝ) / (Nat.totient e : ℝ) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1; simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨m, rfl⟩ := hpd
      have hm0 : m ≠ 0 := by intro h; simp [h] at hd0
      have hmsq : Squarefree m := hsq.squarefree_of_dvd (dvd_mul_left m p)
      have hpm_ndvd : ¬ p ∣ m := fun hpm =>
        (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp (mul_dvd_mul_left p hpm)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm_ndvd
      have hm_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      have hih := ih m hm_lt hm0 hmsq
      have htot : Nat.totient (p * m) = (p - 1) * Nat.totient m := by
        rw [Nat.totient_mul hcop, Nat.totient_prime hp]
      have hdiv_eq : (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
        ext e
        simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨he, _⟩
          by_cases hpe : p ∣ e
          · right
            obtain ⟨e', rfl⟩ := hpe
            exact ⟨e', ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp he, hm0⟩, rfl⟩
          · left
            exact ⟨(hp.coprime_iff_not_dvd.mpr hpe).symm.dvd_of_dvd_mul_left he, hm0⟩
        · rintro (⟨he, _⟩ | ⟨e', ⟨he', _⟩, rfl⟩)
          · exact ⟨dvd_mul_of_dvd_right he p, hd0⟩
          · exact ⟨mul_dvd_mul_left p he', hd0⟩
      have hdisj : Disjoint m.divisors (m.divisors.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he2
        exact hpm_ndvd (dvd_trans (dvd_mul_right p e') (Nat.mem_divisors.mp he1).1)
      rw [hdiv_eq, Finset.sum_union hdisj,
          Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ hp.ne_zero hxy)]
      have hsum_img : ∑ x ∈ m.divisors, (1 : ℝ) / (Nat.totient (p * x) : ℝ) =
          (1 : ℝ) / ((p : ℝ) - 1) * ∑ x ∈ m.divisors, (1 : ℝ) / (Nat.totient x : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx_cop : Nat.Coprime p x := hcop.coprime_dvd_right (Nat.mem_divisors.mp hx).1
        rw [Nat.totient_mul hx_cop, Nat.totient_prime hp]
        have hp1 : 1 ≤ p := hp.pos
        rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one, one_div_mul_one_div]
      rw [hsum_img, ← hih, htot]
      have hp1 : 1 ≤ p := hp.pos
      have hp_ne : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        linarith
      have htm_ne : (Nat.totient m : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)).ne'
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
      field_simp
      ring

lemma sum_recip_rad_le_inv_totient {z d : ℕ} (hd : d ∈ Dset z) :
    ∑ m ∈ (Finset.Icc 1 z).filter (fun m => ∏ p ∈ m.primeFactors, p = d), (1 : ℝ) / (m : ℝ) ≤
      (1 : ℝ) / (Nat.totient d : ℝ) := by
  have hdpos := Dset_pos hd
  have hdsq := Dset_sqfree hd
  set F := (Finset.Icc 1 z).filter (fun m => ∏ p ∈ m.primeFactors, p = d)
  have hF_prop : ∀ m ∈ F, 0 < m ∧ m.primeFactors = d.primeFactors := by
    intro m hm
    have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hrad := (Finset.mem_filter.mp hm).2
    refine ⟨hm1, ?_⟩
    rw [← hrad]
    symm
    ext q
    rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hqd, _⟩
      obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqd
      have hpp := Nat.prime_of_mem_primeFactors hp
      have heq := (Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp
      subst heq
      exact Nat.mem_primeFactors.mp hp
    · rintro ⟨hq, hqm, _⟩
      refine ⟨hq, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩),
        (Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)⟩
  have hgen : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) →
      ∀ (M : Finset ℕ), (∀ m ∈ M, 0 < m ∧ m.primeFactors = T) →
      ∑ m ∈ M, (1 : ℝ) / (m : ℝ) ≤ ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) - 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ M hM
      rw [Finset.prod_empty]
      have hMsub : M ⊆ {1} := by
        intro m hm
        have ⟨hmpos, hmpf⟩ := hM m hm
        rw [Finset.mem_singleton]
        by_contra hm1
        obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
        have : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
        rw [hmpf] at this; exact Finset.notMem_empty p this
      calc ∑ m ∈ M, (1 : ℝ) / (m : ℝ) ≤ ∑ m ∈ ({1} : Finset ℕ), (1 : ℝ) / (m : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => by positivity)
        _ = 1 := by simp
    | insert p T hpT ih =>
      intro hpr M hM
      have hpp := hpr p (Finset.mem_insert_self _ _)
      rw [Finset.prod_insert hpT]
      set K := M.sup (fun m => m.factorization p)
      set M' := M.image (fun m => m / p ^ (m.factorization p))
      have hM'_prop : ∀ u ∈ M', 0 < u ∧ u.primeFactors = T := by
        intro u hu
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
        have ⟨hmpos, hmpf⟩ := hM m hm
        have hdiv : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
        have hupos : 0 < m / p ^ m.factorization p :=
          Nat.div_pos (Nat.le_of_dvd hmpos hdiv) (pow_pos hpp.pos _)
        refine ⟨hupos, ?_⟩
        ext q
        rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hq, hqu, _⟩
          have hqm : q ∣ m := dvd_trans hqu (Nat.div_dvd_of_dvd hdiv)
          have hqmem : q ∈ insert p T := hmpf ▸ Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩
          rcases Finset.mem_insert.mp hqmem with rfl | hqT
          · exfalso
            have hcop := Nat.coprime_ordCompl hpp (by omega : m ≠ 0)
            exact absurd (Nat.Coprime.coprime_dvd_right hqu hcop) (by
              rw [Nat.coprime_self]; exact hpp.ne_one)
          · exact hqT
        · intro hqT
          have hqp := hpr q (Finset.mem_insert_of_mem hqT)
          have hqmem : q ∈ m.primeFactors := hmpf.symm ▸ Finset.mem_insert_of_mem hqT
          have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hqmem
          have hqp_ne : q ≠ p := fun heq => hpT (heq ▸ hqT)
          have hcop : Nat.Coprime q (p ^ m.factorization p) :=
            (hqp.coprime_iff_not_dvd.mpr fun hd => hqp_ne ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp hd)).pow_right _
          have hqu : q ∣ m / p ^ m.factorization p := by
            have hm_eq : p ^ m.factorization p * (m / p ^ m.factorization p) = m := Nat.mul_div_cancel' hdiv
            exact hcop.dvd_of_dvd_mul_left (hm_eq.symm ▸ hqm)
          exact ⟨hqp, hqu, by omega⟩
      have hM_sub : M ⊆ (Finset.Icc 1 K).biUnion (fun k => M'.image (fun u => p ^ k * u)) := by
        intro m hm
        have ⟨hmpos, hmpf⟩ := hM m hm
        have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors (hmpf.symm ▸ Finset.mem_insert_self _ _)
        have hk1 : 1 ≤ m.factorization p := (hpp.dvd_iff_one_le_factorization (by omega)).mp hpm
        have hkK : m.factorization p ≤ K := Finset.le_sup (f := fun x => x.factorization p) hm
        rw [Finset.mem_biUnion]
        refine ⟨m.factorization p, Finset.mem_Icc.mpr ⟨hk1, hkK⟩, Finset.mem_image.mpr ?_⟩
        refine ⟨m / p ^ m.factorization p, Finset.mem_image_of_mem _ hm, ?_⟩
        exact Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hdisj_k : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) (fun k => M'.image (fun u => p ^ k * u)) := by
        intro k1 _ k2 _ hk12
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨u2, hu2, heq⟩ := Finset.mem_image.mp hx2
        have h1 : (p ^ k1 * u1).factorization p = k1 := by
          have ⟨hu1pos, hu1pf⟩ := hM'_prop u1 hu1
          have hndvd : ¬ p ∣ u1 := fun hd => hpT (hu1pf ▸ Nat.mem_primeFactors.mpr ⟨hpp, hd, by omega⟩)
          rw [Nat.factorization_mul (pow_ne_zero k1 hpp.ne_zero) (by omega), Finsupp.add_apply,
              Nat.Prime.factorization_pow hpp, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
        have h2 : (p ^ k2 * u2).factorization p = k2 := by
          have ⟨hu2pos, hu2pf⟩ := hM'_prop u2 hu2
          have hndvd : ¬ p ∣ u2 := fun hd => hpT (hu2pf ▸ Nat.mem_primeFactors.mpr ⟨hpp, hd, by omega⟩)
          rw [Nat.factorization_mul (pow_ne_zero k2 hpp.ne_zero) (by omega), Finsupp.add_apply,
              Nat.Prime.factorization_pow hpp, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
        rw [← heq] at h1
        exact hk12 (h1.symm.trans h2)
      have hstep1 : ∑ m ∈ M, (1 : ℝ) / (m : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 K, ∑ u ∈ M', (1 : ℝ) / ((p ^ k * u : ℕ) : ℝ) := by
        calc ∑ m ∈ M, (1 : ℝ) / (m : ℝ)
            ≤ ∑ m ∈ (Finset.Icc 1 K).biUnion (fun k => M'.image (fun u => p ^ k * u)), (1 : ℝ) / (m : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hM_sub (fun _ _ _ => by positivity)
          _ = ∑ k ∈ Finset.Icc 1 K, ∑ m ∈ M'.image (fun u => p ^ k * u), (1 : ℝ) / (m : ℝ) :=
              Finset.sum_biUnion hdisj_k
          _ = ∑ k ∈ Finset.Icc 1 K, ∑ u ∈ M', (1 : ℝ) / ((p ^ k * u : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ (pow_ne_zero k hpp.ne_zero) hxy)]
      have hfactor : ∑ k ∈ Finset.Icc 1 K, ∑ u ∈ M', (1 : ℝ) / ((p ^ k * u : ℕ) : ℝ) =
          (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((p : ℝ) ^ k)) * ∑ u ∈ M', (1 : ℝ) / (u : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        push_cast; ring
      have hgeom : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((p : ℝ) ^ k) ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
        have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
        have hinv_lt1 : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hp_gt1
        have hsum_eq : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((p : ℝ) ^ k) =
            ((1 : ℝ) / (p : ℝ)) * ∑ j ∈ Finset.range K, ((1 : ℝ) / (p : ℝ)) ^ j := by
          rw [Finset.mul_sum]
          symm
          apply Finset.sum_nbij (fun j => j + 1)
          · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
          · intro a _ b _ h; dsimp at h; omega
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_Icc] at hk
            exact ⟨k - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
          · intro j _; rw [pow_succ', one_div_pow]; ring
        rw [hsum_eq, geom_sum_eq (ne_of_lt hinv_lt1)]
        have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ K := by positivity
        have hp_ne : (p : ℝ) ≠ 0 := by linarith
        have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hrew : (1 : ℝ) / (p : ℝ) * (((1 : ℝ) / (p : ℝ)) ^ K - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
            (1 - ((1 : ℝ) / (p : ℝ)) ^ K) / ((p : ℝ) - 1) := by
          have hden : (1 : ℝ) / (p : ℝ) - 1 = -(((p : ℝ) - 1) / (p : ℝ)) := by field_simp; ring
          rw [hden]; field_simp; ring
        rw [mul_div_assoc', hrew]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hsub_pos)
      have hih_M' := ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq)) M' hM'_prop
      have hsum_nn : 0 ≤ ∑ u ∈ M', (1 : ℝ) / (u : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
        linarith
      calc ∑ m ∈ M, (1 : ℝ) / (m : ℝ)
          ≤ (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((p : ℝ) ^ k)) * ∑ u ∈ M', (1 : ℝ) / (u : ℝ) := hfactor ▸ hstep1
        _ ≤ ((1 : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ T, (1 : ℝ) / ((q : ℝ) - 1) :=
            mul_le_mul hgeom hih_M' hsum_nn (by positivity)
  have htot_prod : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    have hnat : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) := by
      have hprod_d : ∏ p ∈ d.primeFactors, p = d := by
        refine Nat.eq_of_factorization_eq
          (Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero) (by omega) fun q => ?_
        rw [Nat.factorization_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)]
        simp only [Finsupp.finsetSum_apply]
        by_cases hq : q ∈ d.primeFactors
        · rw [Finset.sum_eq_single q]
          · have hqp := Nat.prime_of_mem_primeFactors hq
            rw [hqp.factorization_self]
            have h1 : 1 ≤ d.factorization q :=
              (hqp.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hq)
            have h2 : d.factorization q < 2 := by
              by_contra hlt
              exact (Nat.squarefree_iff_prime_squarefree.mp hdsq) q hqp
                (by rw [← sq]; exact (hqp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
            omega
          · intro p hp hpq
            rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply, if_neg hpq]
          · intro h; exact absurd hq h
        · rw [Finset.sum_eq_zero]
          · by_cases hqp : q.Prime
            · symm; exact Nat.factorization_eq_zero_of_not_dvd fun hd' =>
                hq (Nat.mem_primeFactors.mpr ⟨hqp, hd', by omega⟩)
            · symm; exact Nat.factorization_eq_zero_of_not_prime d hqp
          · intro p hp
            rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply,
                if_neg (by rintro rfl; exact hq hp)]
      conv_lhs => rw [← hprod_d]
      have hgen_tot : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a S ha ih =>
          intro hS
          have hap := hS a (Finset.mem_insert_self _ _)
          have hcop : Nat.Coprime a (∏ p ∈ S, p) :=
            Nat.Coprime.prod_right fun b hb => hap.coprime_iff_not_dvd.mpr fun hd =>
              ha ((Nat.prime_dvd_prime_iff_eq hap (hS b (Finset.mem_insert_of_mem hb))).mp hd ▸ hb)
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime hap,
              ih (fun b hb => hS b (Finset.mem_insert_of_mem hb))]
      exact hgen_tot d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [hnat, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).pos]; simp
  calc ∑ m ∈ F, (1 : ℝ) / (m : ℝ)
      ≤ ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) :=
        hgen d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) F hF_prop
    _ = (1 : ℝ) / (Nat.totient d : ℝ) := by
        rw [htot_prod, Finset.prod_div_distrib, Finset.prod_const_one]

lemma Gval_ge_sum_coprime {z : ℕ} :
    ∑ m ∈ (Finset.Icc 1 z).filter (fun m => Nat.Coprime m 12), (1 : ℝ) / (m : ℝ) ≤ Gval z := by
  set M := (Finset.Icc 1 z).filter (fun m => Nat.Coprime m 12)
  have hrad_mem : ∀ m ∈ M, ∏ p ∈ m.primeFactors, p ∈ Dset z := by
    intro m hm
    have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hm_cop := (Finset.mem_filter.mp hm).2
    set d := ∏ p ∈ m.primeFactors, p
    have hd_dvd : d ∣ m := Nat.prod_primeFactors_dvd m
    have hd_pos : 0 < d := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hd_le : d ≤ z := le_trans (Nat.le_of_dvd (by omega) hd_dvd) hm_icc.2
    have hd_cop : Nat.Coprime d 12 := hm_cop.coprime_dvd_left hd_dvd
    have hd_sq : Squarefree d := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq hqq
      have hqd : q ∣ d := dvd_trans (dvd_mul_right q q) hqq
      have hqm : q ∈ m.primeFactors := by
        obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqd
        rwa [(Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors hp)).mp hqp]
      have hd_split : d = q * ∏ p ∈ m.primeFactors.erase q, p :=
        (Finset.mul_prod_erase m.primeFactors id hqm).symm
      rw [hd_split] at hqq
      have hq_rest : q ∣ ∏ p ∈ m.primeFactors.erase q, p := (mul_dvd_mul_iff_left hq.ne_zero).mp hqq
      obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hq_rest
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      exact (Finset.mem_erase.mp hp).1 ((Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_cop, hd_sq⟩
  calc ∑ m ∈ M, (1 : ℝ) / (m : ℝ)
      = ∑ d ∈ Dset z, ∑ m ∈ M.filter (fun m => ∏ p ∈ m.primeFactors, p = d), (1 : ℝ) / (m : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
    _ ≤ ∑ d ∈ Dset z, (1 : ℝ) / (Nat.totient d : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hsub : M.filter (fun m => ∏ p ∈ m.primeFactors, p = d) ⊆
            (Finset.Icc 1 z).filter (fun m => ∏ p ∈ m.primeFactors, p = d) := by
          intro m hm
          rw [Finset.mem_filter] at hm ⊢
          exact ⟨(Finset.mem_filter.mp hm.1).1, hm.2⟩
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
          (sum_recip_rad_le_inv_totient hd)

lemma Gval_ge_blocks {z : ℕ} (hz : 36 ≤ z) :
    (1 : ℝ) / 3 * Real.log (((2 * (z / 12) + 1 : ℕ) : ℝ) / 7) + 1761 / 1000 ≤ Gval z := by
  refine le_trans ?_ Gval_ge_sum_coprime
  set K := z / 12
  have hK3 : 3 ≤ K := by omega
  have hsub : (Finset.range K).biUnion (fun j => ({12 * j + 1, 12 * j + 5, 12 * j + 7, 12 * j + 11} : Finset ℕ)) ⊆
      (Finset.Icc 1 z).filter (fun m => Nat.Coprime m 12) := by
    intro m hm
    obtain ⟨j, hj, hm4⟩ := Finset.mem_biUnion.mp hm
    rw [Finset.mem_range] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm4
    rw [Finset.mem_filter, Finset.mem_Icc]
    rcases hm4 with rfl | rfl | rfl | rfl
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.coprime_comm, add_comm, mul_comm 12 j, Nat.coprime_add_mul_right_right]; decide
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.coprime_comm, add_comm, mul_comm 12 j, Nat.coprime_add_mul_right_right]; decide
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.coprime_comm, add_comm, mul_comm 12 j, Nat.coprime_add_mul_right_right]; decide
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.coprime_comm, add_comm, mul_comm 12 j, Nat.coprime_add_mul_right_right]; decide
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
      (fun j => ({12 * j + 1, 12 * j + 5, 12 * j + 7, 12 * j + 11} : Finset ℕ)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj
    omega
  have hblock_sum : ∑ j ∈ Finset.range K,
        ((1 : ℝ) / (12 * j + 1 : ℝ) + (1 : ℝ) / (12 * j + 5 : ℝ) +
         (1 : ℝ) / (12 * j + 7 : ℝ) + (1 : ℝ) / (12 * j + 11 : ℝ)) ≤
      ∑ m ∈ (Finset.Icc 1 z).filter (fun m => Nat.Coprime m 12), (1 : ℝ) / (m : ℝ) := by
    calc ∑ j ∈ Finset.range K,
          ((1 : ℝ) / (12 * j + 1 : ℝ) + (1 : ℝ) / (12 * j + 5 : ℝ) +
           (1 : ℝ) / (12 * j + 7 : ℝ) + (1 : ℝ) / (12 * j + 11 : ℝ))
        = ∑ j ∈ Finset.range K, ∑ m ∈ ({12 * j + 1, 12 * j + 5, 12 * j + 7, 12 * j + 11} : Finset ℕ), (1 : ℝ) / (m : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
              Finset.sum_insert (by simp), Finset.sum_singleton]
          push_cast; ring
      _ = ∑ m ∈ (Finset.range K).biUnion (fun j => ({12 * j + 1, 12 * j + 5, 12 * j + 7, 12 * j + 11} : Finset ℕ)), (1 : ℝ) / (m : ℝ) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  refine le_trans ?_ hblock_sum
  have hsplit : Finset.range K = Finset.range 3 ∪ Finset.Ico 3 K := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj2 : Disjoint (Finset.range 3) (Finset.Ico 3 K) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj2]
  have h012 : (1761 : ℝ) / 1000 ≤ ∑ j ∈ Finset.range 3,
      ((1 : ℝ) / (12 * j + 1 : ℝ) + (1 : ℝ) / (12 * j + 5 : ℝ) +
       (1 : ℝ) / (12 * j + 7 : ℝ) + (1 : ℝ) / (12 * j + 11 : ℝ)) := by
    simp [Finset.sum_range_succ]; norm_num
  have hstep : ∀ j : ℕ, (1 : ℝ) / 3 * (Real.log ((2 * (j + 1) + 1 : ℕ) : ℝ) - Real.log ((2 * j + 1 : ℕ) : ℝ)) ≤
      (1 : ℝ) / (12 * j + 1 : ℝ) + (1 : ℝ) / (12 * j + 5 : ℝ) +
      (1 : ℝ) / (12 * j + 7 : ℝ) + (1 : ℝ) / (12 * j + 11 : ℝ) := by
    intro j
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hlog : Real.log ((2 * (j + 1) + 1 : ℕ) : ℝ) - Real.log ((2 * j + 1 : ℕ) : ℝ) ≤
        2 / (2 * (j : ℝ) + 1) := by
      have hpos1 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by linarith
      have hpos2 : (0 : ℝ) < 2 * (j : ℝ) + 3 := by linarith
      have hcast1 : ((2 * (j + 1) + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 3 := by push_cast; ring
      have hcast2 : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
      rw [hcast1, hcast2, ← Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
      have hle := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have heq : (2 * (j : ℝ) + 3) / (2 * (j : ℝ) + 1) - 1 = 2 / (2 * (j : ℝ) + 1) := by
        field_simp; ring
      linarith
    have h1 : 2 / (12 * (j : ℝ) + 6) ≤ 1 / (12 * (j : ℝ) + 1) + 1 / (12 * (j : ℝ) + 11) := by
      rw [one_div_add_one_div (by linarith) (by linarith), div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have h2 : 2 / (12 * (j : ℝ) + 6) ≤ 1 / (12 * (j : ℝ) + 5) + 1 / (12 * (j : ℝ) + 7) := by
      rw [one_div_add_one_div (by linarith) (by linarith), div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have h3 : (1 : ℝ) / 3 * (2 / (2 * (j : ℝ) + 1)) = 2 / (12 * (j : ℝ) + 6) + 2 / (12 * (j : ℝ) + 6) := by
      field_simp; ring
    linarith
  have htel : ∑ j ∈ Finset.Ico 3 K,
        ((1 : ℝ) / 3 * (Real.log ((2 * (j + 1) + 1 : ℕ) : ℝ) - Real.log ((2 * j + 1 : ℕ) : ℝ))) =
      (1 : ℝ) / 3 * Real.log (((2 * K + 1 : ℕ) : ℝ) / 7) := by
    rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    have htele : ∀ n : ℕ, ∑ i ∈ Finset.range n,
        (Real.log ((2 * (3 + i + 1) + 1 : ℕ) : ℝ) - Real.log ((2 * (3 + i) + 1 : ℕ) : ℝ)) =
        Real.log ((2 * (3 + n) + 1 : ℕ) : ℝ) - Real.log (7 : ℝ) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : 3 + (n + 1) = 3 + n + 1 := by omega
        rw [h1]; ring
    rw [htele (K - 3), Nat.add_sub_of_le hK3, Real.log_div (by positivity) (by norm_num)]
  have hIco_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.Ico 3 K) => hstep j
  rw [htel] at hIco_le
  linarith

lemma Gval_32_ge : (177 : ℝ) / 100 ≤ Gval 32 := by
  refine le_trans ?_ Gval_ge_sum_coprime
  have hsub : ({1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31} : Finset ℕ) ⊆
      (Finset.Icc 1 32).filter (fun m => Nat.Coprime m 12) := by decide
  calc (177 : ℝ) / 100
      ≤ ∑ m ∈ ({1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31} : Finset ℕ), (1 : ℝ) / (m : ℝ) := by
        simp; norm_num
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

-- Count error bound: |#{n ∈ (B, t] : n % 12 = a ∧ m ∣ n} - (t - B) / (12 * m)| ≤ 1!
lemma card_mod12_dvd_error (B t a m : ℕ) (hBt : B ≤ t) (ha : a < 12) (hm : 0 < m)
    (hcop : Nat.Coprime m 12) :
    |(((Finset.Ioc B t).filter (fun n => n % 12 = a ∧ m ∣ n)).card : ℝ) -
      ((t - B : ℕ) : ℝ) / ((12 * m : ℕ) : ℝ)| ≤ 1 := by
  set S := (Finset.Ioc B t).filter (fun n => n % 12 = a ∧ m ∣ n)
  set M := 12 * m
  have hMpos : 0 < M := by omega
  -- By CRT, there is a unique residue r0 < M such that r0 % 12 = a and m ∣ r0.
  obtain ⟨r0, hr0_mod12, hr0_modm⟩ := Nat.chineseRemainder hcop.symm a 0
  set r := r0 % M
  have hr_lt : r < M := Nat.mod_lt r0 hMpos
  have hr_mod12 : r % 12 = a := by
    have h1 : r ≡ r0 [MOD 12] := (Nat.mod_modEq r0 M).of_dvd (dvd_mul_right 12 m)
    have h2 : r0 ≡ a [MOD 12] := hr0_mod12
    have h3 : r % 12 = a % 12 := h1.trans h2
    rwa [Nat.mod_eq_of_lt ha] at h3
  have hr_dvd : m ∣ r := by
    have h1 : r ≡ r0 [MOD m] := (Nat.mod_modEq r0 M).of_dvd (dvd_mul_left m 12)
    have h2 : r0 ≡ 0 [MOD m] := hr0_modm
    have h3 : r % m = 0 % m := h1.trans h2
    exact Nat.dvd_of_mod_eq_zero (by simpa using h3)
  have hiff : ∀ n, (n % 12 = a ∧ m ∣ n) ↔ n % M = r := by
    intro n
    constructor
    · rintro ⟨hn12, hnm⟩
      have h1 : n ≡ r [MOD 12] := by change n % 12 = r % 12; rw [hn12, hr_mod12]
      have h2 : n ≡ r [MOD m] := by
        change n % m = r % m
        rw [Nat.mod_eq_zero_of_dvd hnm, Nat.mod_eq_zero_of_dvd hr_dvd]
      have h3 : n ≡ r [MOD M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop.symm).mp ⟨h1, h2⟩
      change n % M = r % M at h3
      rwa [Nat.mod_eq_of_lt hr_lt] at h3
    · intro hnr
      have h1 : n ≡ r [MOD M] := by change n % M = r % M; rw [hnr, Nat.mod_eq_of_lt hr_lt]
      refine ⟨?_, ?_⟩
      · have h12 : n % 12 = r % 12 := h1.of_dvd (dvd_mul_right 12 m)
        rw [h12, hr_mod12]
      · have hm' : n % m = r % m := h1.of_dvd (dvd_mul_left m 12)
        exact Nat.dvd_of_mod_eq_zero (by rw [hm', Nat.mod_eq_zero_of_dvd hr_dvd])
  -- Now count {n ∈ Ioc B t : n % M = r}!
  -- Write n = M * k + r. Then B < M * k + r ≤ t iff (B + M - r) / M ≤ k < (t + M - r) / M!
  -- Actually even simpler: split (B, t] into q = (t - B) / M full blocks of length M plus remainder < M!
  -- Every block (x, x + M] contains EXACTLY ONE integer ≡ r (mod M)!
  set q := (t - B) / M
  have hblk : ∀ x, ((Finset.Ioc x (x + M)).filter (fun n => n % M = r)).card = 1 := by
    intro x
    apply Finset.card_eq_one.mpr
    -- The unique element is x + 1 + ((r + M - (x + 1) % M) % M)!
    set off := (r + M - (x + 1) % M) % M
    use x + 1 + off
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
    have hoff_lt : off < M := Nat.mod_lt _ hMpos
    have hx_mod : (x + 1 + off) % M = r := by
      have hlt : (x + 1) % M < M := Nat.mod_lt _ hMpos
      have h1 : (x + 1 + off) % M = ((x + 1) % M + (r + M - (x + 1) % M)) % M := by
        simp only [off, Nat.add_mod_mod, Nat.mod_add_mod]
      have h2 : (x + 1) % M + (r + M - (x + 1) % M) = r + M := by omega
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hmod_eq : n % M = (x + 1 + off) % M := h3.trans hx_mod.symm
      have hdvd_diff : M ∣ (max n (x + 1 + off) - min n (x + 1 + off)) := by
        rcases le_total n (x + 1 + off) with hle | hle
        · rw [max_eq_right hle, min_eq_left hle]
          exact (Nat.modEq_iff_dvd' hle).mp hmod_eq
        · rw [max_eq_left hle, min_eq_right hle]
          exact (Nat.modEq_iff_dvd' hle).mp hmod_eq.symm
      have hdiff_lt : max n (x + 1 + off) - min n (x + 1 + off) < M := by omega
      have hdiff0 : max n (x + 1 + off) - min n (x + 1 + off) = 0 := by
        by_contra hne
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd_diff; omega
      omega
    · rintro rfl
      exact ⟨⟨by omega, by omega⟩, hx_mod⟩
  have hrem : ∀ x y, x ≤ y → y ≤ x + M →
      ((Finset.Ioc x y).filter (fun n => n % M = r)).card ≤ 1 := by
    intro x y hxy hy
    have hsub : (Finset.Ioc x y).filter (fun n => n % M = r) ⊆
        (Finset.Ioc x (x + M)).filter (fun n => n % M = r) :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hy)
    exact le_trans (Finset.card_le_card hsub) (le_of_eq (hblk x))
  have hblocks : ∀ k, ((Finset.Ioc B (B + k * M)).filter (fun n => n % M = r)).card = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Ioc B (B + (k + 1) * M) =
          Finset.Ioc B (B + k * M) ∪ Finset.Ioc (B + k * M) (B + k * M + M) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_union]
        have : B + (k + 1) * M = B + k * M + M := by ring
        omega
      have hdisj : Disjoint (Finset.Ioc B (B + k * M)) (Finset.Ioc (B + k * M) (B + k * M + M)) := by
        rw [Finset.disjoint_left]; intro n h1 h2; simp at h1 h2; omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          ih, hblk]
  have hS_eq : S = (Finset.Ioc B t).filter (fun n => n % M = r) := by
    ext n; simp only [S, Finset.mem_filter, hiff]
  have hqM_le : B + q * M ≤ t := by
    have : q * M ≤ t - B := Nat.div_mul_le_self (t - B) M
    omega
  have ht_le : t ≤ B + q * M + M := by
    have : t - B < q * M + M := Nat.lt_div_mul_add (a := t - B) hMpos
    omega
  have hS_split : S = (Finset.Ioc B (B + q * M)).filter (fun n => n % M = r) ∪
      (Finset.Ioc (B + q * M) t).filter (fun n => n % M = r) := by
    rw [hS_eq, ← Finset.filter_union]
    congr 1
    ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj_S : Disjoint ((Finset.Ioc B (B + q * M)).filter (fun n => n % M = r))
      ((Finset.Ioc (B + q * M) t).filter (fun n => n % M = r)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp at h1 h2; omega
  have hScard : S.card = q + ((Finset.Ioc (B + q * M) t).filter (fun n => n % M = r)).card := by
    rw [hS_split, Finset.card_union_of_disjoint hdisj_S, hblocks q]
  have hr_le1 := hrem (B + q * M) t hqM_le ht_le
  have hq_le_div : (q : ℝ) ≤ ((t - B : ℕ) : ℝ) / (M : ℝ) := Nat.cast_div_le
  have hdiv_lt_q1 : ((t - B : ℕ) : ℝ) / (M : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ (by exact_mod_cast hMpos)]
    have hnat : t - B < (q + 1) * M := by
      have := Nat.lt_div_mul_add (a := t - B) hMpos
      change t - B < q * M + M at this
      linarith
    have : ((t - B : ℕ) : ℝ) < (((q + 1) * M : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this; linarith
  have hS_ge_q : (q : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (by omega : q ≤ S.card)
  have hS_le_q1 : (S.card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast (by omega : S.card ≤ q + 1)
  rw [abs_le]
  constructor <;> linarith

-- Selberg weights λ_d for d ∈ Dset z:
-- λ_d = (d / G(z)) * ∑_{r ∈ Dset z, d ∣ r} μ(r / d) * μ(r) / φ(r)
-- where μ(k) = (-1)^(k.primeFactors.card) for squarefree k!
noncomputable def muSq (k : ℕ) : ℝ := (-1 : ℝ) ^ k.primeFactors.card

lemma muSq_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    muSq (a * b) = muSq a * muSq b := by
  unfold muSq
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors hcop), pow_add]

lemma sum_muSq_divisors {k : ℕ} (hk0 : k ≠ 0) (hsq : Squarefree k) :
    ∑ d ∈ k.divisors, muSq d = if k = 1 then 1 else 0 := by
  -- Since k is squarefree, divisors of k biject with powerset of k.primeFactors!
  have hbij : ∑ d ∈ k.divisors, muSq d = ∑ A ∈ k.primeFactors.powerset, (-1 : ℝ) ^ A.card := by
    symm
    apply Finset.sum_nbij (fun A => ∏ p ∈ A, p)
    · intro A hA
      rw [Nat.mem_divisors]
      refine ⟨?_, hk0⟩
      exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.mem_powerset.mp hA)) (Nat.prod_primeFactors_dvd k)
    · intro A hA B hB hAB
      dsimp at hAB
      have hpf : ∀ C ∈ k.primeFactors.powerset, (∏ p ∈ C, p).primeFactors = C := by
        intro C hC
        have hCpr : ∀ p ∈ C, p.Prime := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hC hp)
        ext q
        rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hq, hqd, _⟩
          obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqd
          rwa [(Nat.prime_dvd_prime_iff_eq hq (hCpr p hp)).mp hqp]
        · intro hq
          exact ⟨hCpr q hq, Finset.dvd_prod_of_mem _ hq,
            Finset.prod_ne_zero_iff.mpr fun p hp => (hCpr p hp).ne_zero⟩
      rw [← hpf A hA, ← hpf B hB, hAB]
    · intro d hd
      rw [Finset.mem_coe, Nat.mem_divisors] at hd
      have hd0 : d ≠ 0 := fun h0 => hk0 (by rw [h0, zero_dvd_iff] at hd; exact hd.1)
      have hdsq : Squarefree d := hsq.squarefree_of_dvd hd.1
      have hsub : d.primeFactors ∈ k.primeFactors.powerset := by
        rw [Finset.mem_powerset]
        exact Nat.primeFactors_mono hd.1 hk0
      refine ⟨d.primeFactors, Finset.mem_coe.mpr hsub, ?_⟩
      -- prod of primeFactors of squarefree d is d!
      refine Nat.eq_of_factorization_eq
        (Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero) hd0 fun q => ?_
      rw [Nat.factorization_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      simp only [Finsupp.finsetSum_apply]
      by_cases hq : q ∈ d.primeFactors
      · rw [Finset.sum_eq_single q]
        · have hqp := Nat.prime_of_mem_primeFactors hq
          rw [hqp.factorization_self]
          have h1 : 1 ≤ d.factorization q :=
            (hqp.dvd_iff_one_le_factorization hd0).mp (Nat.dvd_of_mem_primeFactors hq)
          have h2 : d.factorization q < 2 := by
            by_contra hlt
            exact (Nat.squarefree_iff_prime_squarefree.mp hdsq) q hqp
              (by rw [← sq]; exact (hqp.pow_dvd_iff_le_factorization hd0).mpr (by omega))
          omega
        · intro p hp hpq
          rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply, if_neg hpq]
        · intro h; exact absurd hq h
      · rw [Finset.sum_eq_zero]
        · by_cases hqp : q.Prime
          · symm; exact Nat.factorization_eq_zero_of_not_dvd fun hd' =>
              hq (Nat.mem_primeFactors.mpr ⟨hqp, hd', hd0⟩)
          · symm; exact Nat.factorization_eq_zero_of_not_prime d hqp
        · intro p hp
          rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply,
              if_neg (by rintro rfl; exact hq hp)]
    · intro A hA
      have hCpr : ∀ p ∈ A, p.Prime := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hA hp)
      have hpf : (∏ p ∈ A, p).primeFactors = A := by
        ext q; rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hq, hqd, _⟩
          obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqd
          rwa [(Nat.prime_dvd_prime_iff_eq hq (hCpr p hp)).mp hqp]
        · intro hq
          exact ⟨hCpr q hq, Finset.dvd_prod_of_mem _ hq,
            Finset.prod_ne_zero_iff.mpr fun p hp => (hCpr p hp).ne_zero⟩
      simp [muSq, hpf]
  rw [hbij]
  have hprod : ∑ A ∈ k.primeFactors.powerset, (-1 : ℝ) ^ A.card = ∏ _p ∈ k.primeFactors, ((1 : ℝ) + (-1 : ℝ)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp
  rw [hprod]
  split_ifs with hk1
  · subst hk1; simp
  · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
    have hpm : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, hk0⟩
    rw [Finset.prod_eq_zero hpm (by norm_num)]

noncomputable def selbergLam (z d : ℕ) : ℝ :=
  ((d : ℝ) / Gval z) * ∑ r ∈ (Dset z).filter (fun r => d ∣ r), muSq (r / d) * muSq r / (Nat.totient r : ℝ)

lemma selbergLam_one {z : ℕ} (hz : 1 ≤ z) : selbergLam z 1 = 1 := by
  unfold selbergLam
  have hfilt : (Dset z).filter (fun r => 1 ∣ r) = Dset z := by
    ext r; simp
  rw [hfilt, Nat.cast_one]
  have hsum : ∑ r ∈ Dset z, muSq (r / 1) * muSq r / (Nat.totient r : ℝ) = Gval z := by
    unfold Gval
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Nat.div_one, muSq, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsum, one_div, inv_mul_cancel₀ (ne_of_gt (Gval_pos hz))]

lemma selbergLam_abs_le_one {z d : ℕ} (hz : 1 ≤ z) (hd : d ∈ Dset z) :
    |selbergLam z d| ≤ 1 := by
  unfold selbergLam
  have hdpos := Dset_pos hd
  have hdsq := Dset_sqfree hd
  have hGpos := Gval_pos hz
  -- Rewrite sum over r = d * s where s ∈ Dset (z / d) and gcd(s, d) = 1:
  have hsum_eq : ∑ r ∈ (Dset z).filter (fun r => d ∣ r), muSq (r / d) * muSq r / (Nat.totient r : ℝ) =
      (muSq d / (Nat.totient d : ℝ)) *
        ∑ s ∈ (Dset (z / d)).filter (fun s => Nat.Coprime s d), (1 : ℝ) / (Nat.totient s : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_nbij (fun r => r / d)
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter] at hr ⊢
      obtain ⟨hrD, hdr⟩ := hr
      have hrpos := Dset_pos hrD
      have hrsq := Dset_sqfree hrD
      have hdiv_pos : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hrpos hdr) hdpos
      have hdiv_le : r / d ≤ z / d := Nat.div_le_div_right (Dset_le hrD)
      have hdiv_dvd : r / d ∣ r := Nat.div_dvd_of_dvd hdr
      have hcop_sd : Nat.Coprime (r / d) d := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
        have hq1 : q ∣ r / d := dvd_trans hqg (Nat.gcd_dvd_left _ _)
        have hq2 : q ∣ d := dvd_trans hqg (Nat.gcd_dvd_right _ _)
        have hqq : q * q ∣ r := by
          rw [← Nat.mul_div_cancel' hdr]; exact mul_dvd_mul hq2 hq1
        exact (Nat.squarefree_iff_prime_squarefree.mp hrsq) q hq hqq
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdiv_pos, hdiv_le⟩,
        (Dset_cop hrD).coprime_dvd_left hdiv_dvd, hrsq.squarefree_of_dvd hdiv_dvd⟩, hcop_sd⟩
    · intro r1 hr1 r2 hr2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hr1 hr2
      dsimp at heq
      rw [← Nat.mul_div_cancel' hr1.2, ← Nat.mul_div_cancel' hr2.2, heq]
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter] at hs
      obtain ⟨hsD, hcop_sd⟩ := hs
      have hspos := Dset_pos hsD
      have hsle : d * s ≤ z := by
        have h1 := Dset_le hsD
        calc d * s ≤ d * (z / d) := Nat.mul_le_mul_left d h1
          _ ≤ z := Nat.mul_div_le z d
      have hds_sq : Squarefree (d * s) :=
        (Nat.squarefree_mul hcop_sd.symm).mpr ⟨hdsq, Dset_sqfree hsD⟩
      have hds_D : d * s ∈ Dset z :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hdpos hspos, hsle⟩,
          (Dset_cop hd).mul_left (Dset_cop hsD), hds_sq⟩
      exact ⟨d * s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hds_D, dvd_mul_right d s⟩),
        Nat.mul_div_cancel_left s hdpos⟩
    · intro r hr
      simp only [Finset.mem_filter] at hr
      obtain ⟨hrD, hdr⟩ := hr
      have hrpos := Dset_pos hrD
      have hrsq := Dset_sqfree hrD
      have hdiv_pos : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hrpos hdr) hdpos
      have hcop_sd : Nat.Coprime (r / d) d := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
        have hqq : q * q ∣ r := by
          rw [← Nat.mul_div_cancel' hdr]
          exact mul_dvd_mul (dvd_trans hqg (Nat.gcd_dvd_right _ _)) (dvd_trans hqg (Nat.gcd_dvd_left _ _))
        exact (Nat.squarefree_iff_prime_squarefree.mp hrsq) q hq hqq
      have hreq : r = d * (r / d) := (Nat.mul_div_cancel' hdr).symm
      conv_lhs => rw [hreq]
      rw [Nat.mul_div_cancel_left _ hdpos, muSq_mul_of_coprime (by omega) (by omega) hcop_sd.symm,
          Nat.totient_mul hcop_sd.symm, Nat.cast_mul]
      have hmu_sq : muSq (r / d) * muSq (r / d) = 1 := by
        simp only [muSq, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have : muSq (r / d) * (muSq d * muSq (r / d)) = muSq d := by
        calc muSq (r / d) * (muSq d * muSq (r / d)) = muSq d * (muSq (r / d) * muSq (r / d)) := by ring
          _ = muSq d := by rw [hmu_sq, mul_one]
      rw [this]; ring
  rw [hsum_eq]
  have habs_mu : |muSq d| = 1 := by simp [muSq]
  have hS_nn : 0 ≤ ∑ s ∈ (Dset (z / d)).filter (fun s => Nat.Coprime s d), (1 : ℝ) / (Nat.totient s : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have habs_eq : |(d : ℝ) / Gval z * (muSq d / (Nat.totient d : ℝ) *
        ∑ s ∈ (Dset (z / d)).filter (fun s => Nat.Coprime s d), (1 : ℝ) / (Nat.totient s : ℝ))| =
      (1 / Gval z) * (((d : ℝ) / (Nat.totient d : ℝ)) *
        ∑ s ∈ (Dset (z / d)).filter (fun s => Nat.Coprime s d), (1 : ℝ) / (Nat.totient s : ℝ)) := by
    rw [abs_mul, abs_mul, abs_div, abs_div, habs_mu,
        abs_of_pos (by exact_mod_cast hdpos : (0 : ℝ) < d),
        abs_of_pos hGpos,
        abs_of_pos (by exact_mod_cast Nat.totient_pos.mpr hdpos : (0 : ℝ) < Nat.totient d),
        abs_of_nonneg hS_nn]
    ring
  rw [habs_eq, totient_div_eq_sum_divisors (by omega) hdsq]
  -- Now (∑ e ∈ d.divisors, 1/phi(e)) * (∑ s ∈ S, 1/phi(s)) ≤ Gval z!
  set S := (Dset (z / d)).filter (fun s => Nat.Coprime s d)
  have hprod_le : (∑ e ∈ d.divisors, (1 : ℝ) / (Nat.totient e : ℝ)) *
      (∑ s ∈ S, (1 : ℝ) / (Nat.totient s : ℝ)) ≤ Gval z := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    set P := d.divisors ×ˢ S
    have hmap : ∀ x ∈ P, x.1 * x.2 ∈ Dset z := by
      rintro ⟨e, s⟩ h
      rw [Finset.mem_product, Nat.mem_divisors] at h
      obtain ⟨⟨hed, _⟩, hs⟩ := h
      have hsD := (Finset.mem_filter.mp hs).1
      have hcop_sd := (Finset.mem_filter.mp hs).2
      have heD := Dset_dvd_mem hd hed
      have hcop_es : Nat.Coprime e s := hcop_sd.symm.coprime_dvd_left hed
      have hle : e * s ≤ z := by
        calc e * s ≤ d * (z / d) := Nat.mul_le_mul (Nat.le_of_dvd hdpos hed) (Dset_le hsD)
          _ ≤ z := Nat.mul_div_le z d
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (Dset_pos heD) (Dset_pos hsD), hle⟩,
        (Dset_cop heD).mul_left (Dset_cop hsD),
        (Nat.squarefree_mul hcop_es).mpr ⟨Dset_sqfree heD, Dset_sqfree hsD⟩⟩
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) P := by
      rintro ⟨e1, s1⟩ h1 ⟨e2, s2⟩ h2 heq
      dsimp at heq
      rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
      have hcop1 : Nat.Coprime s1 d := (Finset.mem_filter.mp h1.2).2
      have hcop2 : Nat.Coprime s2 d := (Finset.mem_filter.mp h2.2).2
      have hg1 : Nat.gcd (e1 * s1) d = e1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel e1 hcop1, Nat.gcd_eq_left h1.1.1]
      have hg2 : Nat.gcd (e2 * s2) d = e2 := by
        rw [Nat.Coprime.gcd_mul_right_cancel e2 hcop2, Nat.gcd_eq_left h2.1.1]
      have he : e1 = e2 := by rw [← hg1, ← hg2, heq]
      have he1pos : 0 < e1 := Nat.pos_of_dvd_of_pos h1.1.1 hdpos
      have hs : s1 = s2 := mul_left_cancel₀ (by omega) (he ▸ heq)
      exact Prod.ext he hs
    calc ∑ x ∈ P, (1 : ℝ) / (Nat.totient x.1 : ℝ) * ((1 : ℝ) / (Nat.totient x.2 : ℝ))
        = ∑ x ∈ P, (1 : ℝ) / (Nat.totient (x.1 * x.2) : ℝ) := by
          refine Finset.sum_congr rfl fun ⟨e, s⟩ h => ?_
          rw [Finset.mem_product, Nat.mem_divisors] at h
          have hcop_es : Nat.Coprime e s := (Finset.mem_filter.mp h.2).2.symm.coprime_dvd_left h.1.1
          rw [Nat.totient_mul hcop_es, Nat.cast_mul, one_div_mul_one_div]
      _ = ∑ t ∈ P.image (fun x => x.1 * x.2), (1 : ℝ) / (Nat.totient t : ℝ) :=
          (Finset.sum_image (f := fun t => (1 : ℝ) / (Nat.totient t : ℝ)) hinj).symm
      _ ≤ ∑ t ∈ Dset z, (1 : ℝ) / (Nat.totient t : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro t ht; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht; exact hmap x hx
          · intro _ _ _; positivity
  calc 1 / Gval z * ((∑ e ∈ d.divisors, (1 : ℝ) / (Nat.totient e : ℝ)) *
        ∑ s ∈ S, (1 : ℝ) / (Nat.totient s : ℝ))
      ≤ 1 / Gval z * Gval z := mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = 1 := one_div_mul_cancel (ne_of_gt hGpos)

-- Diagonalization identity: ∑ d1 ∈ Dset z, ∑ d2 ∈ Dset z, lam d1 * lam d2 / lcm(d1, d2) = 1 / Gval z!
lemma selberg_diag {z : ℕ} (hz : 1 ≤ z) :
    ∑ d1 ∈ Dset z, ∑ d2 ∈ Dset z,
      selbergLam z d1 * selbergLam z d2 / (Nat.lcm d1 d2 : ℝ) = 1 / Gval z := by
  -- First prove: for every r ∈ Dset z, ∑_{d ∈ Dset z, r ∣ d} lam(d) / d = muSq r / (Gval z * phi(r))!
  have hy : ∀ r ∈ Dset z,
      ∑ d ∈ (Dset z).filter (fun d => r ∣ d), selbergLam z d / (d : ℝ) =
        muSq r / (Gval z * (Nat.totient r : ℝ)) := by
    intro r hr
    have hstep1 : ∑ d ∈ (Dset z).filter (fun d => r ∣ d), selbergLam z d / (d : ℝ) =
        (1 / Gval z) * ∑ d ∈ (Dset z).filter (fun d => r ∣ d),
          ∑ m ∈ (Dset z).filter (fun m => d ∣ m), muSq (m / d) * muSq m / (Nat.totient m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Dset_pos (Finset.mem_filter.mp hd).1
      unfold selbergLam
      field_simp
    rw [hstep1]
    -- Swap sums over d and m: r ∣ d ∣ m ↔ r ∣ m and d ∈ {d : r ∣ d ∧ d ∣ m}!
    have hswap : ∑ d ∈ (Dset z).filter (fun d => r ∣ d),
          ∑ m ∈ (Dset z).filter (fun m => d ∣ m), muSq (m / d) * muSq m / (Nat.totient m : ℝ) =
        ∑ m ∈ (Dset z).filter (fun m => r ∣ m),
          (∑ d ∈ (m / r).divisors, muSq d) * (muSq m / (Nat.totient m : ℝ)) := by
      trans ∑ m ∈ (Dset z).filter (fun m => r ∣ m),
            ∑ d ∈ (Dset z).filter (fun d => r ∣ d ∧ d ∣ m), muSq (m / d) * muSq m / (Nat.totient m : ℝ)
      · rw [Finset.sum_sigma', Finset.sum_sigma']
        apply Finset.sum_nbij (fun x => ⟨x.2, x.1⟩)
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hx ⊢
          exact ⟨⟨hx.2.1, dvd_trans hx.1.2 hx.2.2⟩, ⟨hx.1.1, hx.1.2, hx.2.2⟩⟩
        · intro x _ y _ h; cases x; cases y; simp at h; obtain ⟨rfl, rfl⟩ := h; rfl
        · intro y hy
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hy
          refine ⟨⟨y.2, y.1⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr ⟨hy.2.1, hy.2.2.1⟩, Finset.mem_filter.mpr ⟨hy.1.1, hy.2.2.2⟩⟩), rfl⟩
        · intro _ _; rfl
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hmD := (Finset.mem_filter.mp hm).1
        have hrm := (Finset.mem_filter.mp hm).2
        have hmpos := Dset_pos hmD
        have hrpos := Dset_pos hr
        rw [Finset.sum_mul]
        apply Finset.sum_nbij (fun d => m / d)
        · intro d hd
          simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
          have hmr_ne : m / r ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hmpos hrm) hrpos).ne'
          refine ⟨?_, hmr_ne⟩
          obtain ⟨a, ha⟩ := hd.2.1
          obtain ⟨b, hb⟩ := hd.2.2
          have hmb : m / d = b := by rw [hb]; exact Nat.mul_div_cancel_left b (Dset_pos hd.1)
          have hmr : m / r = a * b := by
            rw [hb, ha, mul_assoc]; exact Nat.mul_div_cancel_left (a * b) hrpos
          rw [hmb, hmr]; exact dvd_mul_left b a
        · intro d1 hd1 d2 hd2 heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hd1 hd2
          dsimp at heq
          have h1 := Nat.mul_div_cancel' hd1.2.2
          have h2 := Nat.mul_div_cancel' hd2.2.2
          rw [heq] at h1
          have hpos : 0 < m / d2 := Nat.div_pos (Nat.le_of_dvd hmpos hd2.2.2) (Dset_pos hd2.1)
          exact mul_right_cancel₀ (by omega) (h1.trans h2.symm)
        · intro e he
          rw [Finset.mem_coe, Nat.mem_divisors] at he
          have he_dvd_m : e ∣ m := dvd_trans he.1 (Nat.div_dvd_of_dvd hrm)
          have hepos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd_m hmpos
          set d := m / e
          have hd_dvd_m : d ∣ m := Nat.div_dvd_of_dvd he_dvd_m
          have hr_dvd_d : r ∣ d := by
            obtain ⟨a, ha⟩ := he.1
            have h1 : m = r * (a * e) := by rw [mul_comm a e, ← ha, Nat.mul_div_cancel' hrm]
            have h2 : m / e = r * a := by rw [h1, ← mul_assoc]; exact Nat.mul_div_cancel (r * a) hepos
            exact ⟨a, h2⟩
          refine ⟨d, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Dset_dvd_mem hmD hd_dvd_m, hr_dvd_d, hd_dvd_m⟩), ?_⟩
          have hd_eq : m / d = e := Nat.div_div_self he_dvd_m (by omega)
          exact hd_eq
        · intro d _; ring
    rw [hswap]
    have hcollapse : ∑ m ∈ (Dset z).filter (fun m => r ∣ m),
          (∑ d ∈ (m / r).divisors, muSq d) * (muSq m / (Nat.totient m : ℝ)) =
        muSq r / (Nat.totient r : ℝ) := by
      rw [Finset.sum_eq_single r]
      · rw [Nat.div_self (Dset_pos hr), sum_muSq_divisors (by norm_num) squarefree_one, if_pos rfl, one_mul]
      · intro m hm hmr
        have hmD := (Finset.mem_filter.mp hm).1
        have hrm := (Finset.mem_filter.mp hm).2
        have hpos : 0 < m / r := Nat.div_pos (Nat.le_of_dvd (Dset_pos hmD) hrm) (Dset_pos hr)
        have hsq' : Squarefree (m / r) := (Dset_sqfree hmD).squarefree_of_dvd (Nat.div_dvd_of_dvd hrm)
        have hne1 : m / r ≠ 1 := by
          intro h1
          have := Nat.mul_div_cancel' hrm
          rw [h1, mul_one] at this
          exact hmr this.symm
        rw [sum_muSq_divisors (by omega) hsq', if_neg hne1, zero_mul]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hr, dvd_refl r⟩) h
    rw [hcollapse]; ring
  -- Now expand 1 / lcm(d1, d2) = gcd(d1, d2) / (d1 * d2) = (∑ r ∣ gcd(d1, d2), phi(r)) / (d1 * d2)!
  have hlcm_id : ∀ d1 ∈ Dset z, ∀ d2 ∈ Dset z,
      selbergLam z d1 * selbergLam z d2 / (Nat.lcm d1 d2 : ℝ) =
      ∑ r ∈ Dset z, if r ∣ d1 ∧ r ∣ d2 then
        (Nat.totient r : ℝ) * (selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ)) else 0 := by
    intro d1 hd1 d2 hd2
    have hpos1 : (0 : ℝ) < (d1 : ℝ) := by exact_mod_cast Dset_pos hd1
    have hpos2 : (0 : ℝ) < (d2 : ℝ) := by exact_mod_cast Dset_pos hd2
    have hg_pos : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 (Dset_pos hd1)
    have hlg : (Nat.gcd d1 d2 : ℝ) * (Nat.lcm d1 d2 : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d1 d2
    have hsum_phi : (Nat.gcd d1 d2 : ℝ) =
        ∑ r ∈ Dset z, if r ∣ d1 ∧ r ∣ d2 then (Nat.totient r : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      have hfilt_eq : (Dset z).filter (fun r => r ∣ d1 ∧ r ∣ d2) = (Nat.gcd d1 d2).divisors := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
        · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨Dset_dvd_mem hd1 h1, h1, h2⟩
      rw [hfilt_eq]
      exact_mod_cast (Nat.sum_totient (Nat.gcd d1 d2)).symm
    have hrew : ∑ r ∈ Dset z, (if r ∣ d1 ∧ r ∣ d2 then
          (Nat.totient r : ℝ) * (selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ)) else 0) =
        (∑ r ∈ Dset z, if r ∣ d1 ∧ r ∣ d2 then (Nat.totient r : ℝ) else 0) *
          ((selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    rw [hrew, ← hsum_phi]
    have hlcm_ne : (Nat.lcm d1 d2 : ℝ) ≠ 0 := by
      exact_mod_cast Nat.lcm_ne_zero (by have := Dset_pos hd1; omega) (by have := Dset_pos hd2; omega)
    field_simp
    linear_combination selbergLam z d1 * selbergLam z d2 * hlg.symm
  calc ∑ d1 ∈ Dset z, ∑ d2 ∈ Dset z, selbergLam z d1 * selbergLam z d2 / (Nat.lcm d1 d2 : ℝ)
      = ∑ d1 ∈ Dset z, ∑ d2 ∈ Dset z, ∑ r ∈ Dset z,
          if r ∣ d1 ∧ r ∣ d2 then
            (Nat.totient r : ℝ) * (selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ)) else 0 := by
        refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => hlcm_id d1 hd1 d2 hd2
    _ = ∑ r ∈ Dset z, (Nat.totient r : ℝ) *
          (∑ d ∈ (Dset z).filter (fun d => r ∣ d), selbergLam z d / (d : ℝ)) ^ 2 := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext d2
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        conv_rhs =>
          arg 2; ext d1
          rw [Finset.mul_sum]
        symm
        calc ∑ d1 ∈ (Dset z).filter (fun d => r ∣ d), ∑ d2 ∈ (Dset z).filter (fun d => r ∣ d),
              (Nat.totient r : ℝ) * (selbergLam z d1 / (d1 : ℝ) * (selbergLam z d2 / (d2 : ℝ)))
            = ∑ d1 ∈ Dset z, ∑ d2 ∈ Dset z,
                if r ∣ d1 ∧ r ∣ d2 then
                  (Nat.totient r : ℝ) * (selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ)) else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun d1 _ => ?_
              by_cases h1 : r ∣ d1
              · rw [if_pos h1, Finset.sum_filter]
                refine Finset.sum_congr rfl fun d2 _ => by
                  by_cases h2 : r ∣ d2 <;> simp [h1, h2, mul_assoc]
              · rw [if_neg h1]
                symm; apply Finset.sum_eq_zero; intro d2 _; simp [h1]
          _ = ∑ d2 ∈ Dset z, ∑ d1 ∈ Dset z,
                if r ∣ d1 ∧ r ∣ d2 then
                  (Nat.totient r : ℝ) * (selbergLam z d1 / (d1 : ℝ)) * (selbergLam z d2 / (d2 : ℝ)) else 0 :=
              Finset.sum_comm
    _ = ∑ r ∈ Dset z, (Nat.totient r : ℝ) * (muSq r / (Gval z * (Nat.totient r : ℝ))) ^ 2 := by
        refine Finset.sum_congr rfl fun r hr => by rw [hy r hr]
    _ = (1 / (Gval z) ^ 2) * ∑ r ∈ Dset z, (1 : ℝ) / (Nat.totient r : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hmu2 : (muSq r) ^ 2 = 1 := by simp [muSq, sq, ← pow_add, ← two_mul, pow_mul]
        have hphi_ne : (Nat.totient r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Dset_pos hr)).ne'
        have hG_ne : Gval z ≠ 0 := ne_of_gt (Gval_pos hz)
        rw [div_pow, hmu2, mul_pow]
        field_simp
    _ = 1 / Gval z := by
        change (1 / (Gval z) ^ 2) * Gval z = 1 / Gval z
        have hG_ne : Gval z ≠ 0 := ne_of_gt (Gval_pos hz)
        field_simp

-- Cardinality of Dset z is at most z / 3 + 4!
lemma card_Dset_le (z : ℕ) : ((Dset z).card : ℝ) ≤ (z : ℝ) / 3 + 4 := by
  have hsub : Dset z ⊆
      (Finset.Ioc 0 z).filter (fun n => n % 12 = 1) ∪
      (Finset.Ioc 0 z).filter (fun n => n % 12 = 5) ∪
      (Finset.Ioc 0 z).filter (fun n => n % 12 = 7) ∪
      (Finset.Ioc 0 z).filter (fun n => n % 12 = 11) := by
    intro d hd
    have hd_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    have hcop := Dset_cop hd
    have hlt : d % 12 < 12 := Nat.mod_lt d (by norm_num)
    have hcop_mod : Nat.Coprime (d % 12) 12 := by
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec 12 d, Nat.gcd_comm]
      exact hcop
    have hfin : ∀ r : Fin 12, Nat.Coprime r.1 12 → r.1 = 1 ∨ r.1 = 5 ∨ r.1 = 7 ∨ r.1 = 11 := by decide
    have h4 := hfin ⟨d % 12, hlt⟩ hcop_mod
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    rcases h4 with h | h | h | h
    · left; left; left; exact ⟨⟨by omega, hd_icc.2⟩, h⟩
    · left; left; right; exact ⟨⟨by omega, hd_icc.2⟩, h⟩
    · left; right; exact ⟨⟨by omega, hd_icc.2⟩, h⟩
    · right; exact ⟨⟨by omega, hd_icc.2⟩, h⟩
  have h4 : ∀ r < 12, (((Finset.Ioc 0 z).filter (fun n => n % 12 = r)).card : ℝ) ≤ (z : ℝ) / 12 + 1 := by
    intro r hr
    have h := card_mod12_dvd_error 0 z r 1 (Nat.zero_le z) hr (by norm_num) (Nat.coprime_one_left 12)
    simp only [one_dvd, and_true, Nat.sub_zero, mul_one, Nat.cast_ofNat] at h
    linarith [(abs_le.mp h).2]
  have hcard_le : (Dset z).card ≤
      ((Finset.Ioc 0 z).filter (fun n => n % 12 = 1)).card +
      ((Finset.Ioc 0 z).filter (fun n => n % 12 = 5)).card +
      ((Finset.Ioc 0 z).filter (fun n => n % 12 = 7)).card +
      ((Finset.Ioc 0 z).filter (fun n => n % 12 = 11)).card := by
    calc (Dset z).card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := by
        have h1 := Finset.card_union_le
          ((Finset.Ioc 0 z).filter (fun n => n % 12 = 1) ∪ (Finset.Ioc 0 z).filter (fun n => n % 12 = 5) ∪
            (Finset.Ioc 0 z).filter (fun n => n % 12 = 7))
          ((Finset.Ioc 0 z).filter (fun n => n % 12 = 11))
        have h2 := Finset.card_union_le
          ((Finset.Ioc 0 z).filter (fun n => n % 12 = 1) ∪ (Finset.Ioc 0 z).filter (fun n => n % 12 = 5))
          ((Finset.Ioc 0 z).filter (fun n => n % 12 = 7))
        have h3 := Finset.card_union_le
          ((Finset.Ioc 0 z).filter (fun n => n % 12 = 1))
          ((Finset.Ioc 0 z).filter (fun n => n % 12 = 5))
        omega
  have hr : ((Dset z).card : ℝ) ≤
      (((Finset.Ioc 0 z).filter (fun n => n % 12 = 1)).card : ℝ) +
      (((Finset.Ioc 0 z).filter (fun n => n % 12 = 5)).card : ℝ) +
      (((Finset.Ioc 0 z).filter (fun n => n % 12 = 7)).card : ℝ) +
      (((Finset.Ioc 0 z).filter (fun n => n % 12 = 11)).card : ℝ) := by exact_mod_cast hcard_le
  linarith [h4 1 (by norm_num), h4 5 (by norm_num), h4 7 (by norm_num), h4 11 (by norm_num)]

-- MAIN SELBERG SIEVE BOUND ON (B, t] for p ≡ a (mod 12)!
theorem selberg_interval_bound {B t a z : ℕ} (ha : a < 12) (hz1 : 1 ≤ z) (hzB : z ≤ B) (hBt : B ≤ t) :
    (((Finset.Ioc B t).filter (fun p => p.Prime ∧ p % 12 = a)).card : ℝ) ≤
      ((t - B : ℕ) : ℝ) / (12 * Gval z) + ((z : ℝ) / 3 + 4) ^ 2 := by
  set P := (Finset.Ioc B t).filter (fun p => p.Prime ∧ p % 12 = a)
  set A := (Finset.Ioc B t).filter (fun n => n % 12 = a)
  have hP_sub : P ⊆ A := by
    intro p hp; rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
  -- For every prime p ∈ P, the ONLY d ∈ Dset z dividing p is d = 1 (since p > B ≥ z)!
  have hprime_sq : ∀ p ∈ P, (∑ d ∈ (Dset z).filter (fun d => d ∣ p), selbergLam z d) ^ 2 = 1 := by
    intro p hp
    have hp_icc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hpp := (Finset.mem_filter.mp hp).2.1
    have hfilt : (Dset z).filter (fun d => d ∣ p) = {1} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hdD, hdp⟩
        rcases hpp.eq_one_or_self_of_dvd d hdp with rfl | rfl
        · rfl
        · have := Dset_le hdD; omega
      · rintro rfl; exact ⟨one_mem_Dset hz1, one_dvd p⟩
    rw [hfilt, Finset.sum_singleton, selbergLam_one hz1, one_pow]
  -- Hence P.card ≤ ∑ n ∈ A, (∑ d ∈ Dset z, if d ∣ n then lam d else 0)^2!
  have hstep1 : (P.card : ℝ) ≤
      ∑ n ∈ A, (∑ d ∈ (Dset z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 := by
    calc (P.card : ℝ) = ∑ p ∈ P, (1 : ℝ) := by simp
      _ = ∑ p ∈ P, (∑ d ∈ (Dset z).filter (fun d => d ∣ p), selbergLam z d) ^ 2 :=
          Finset.sum_congr rfl fun p hp => (hprime_sq p hp).symm
      _ ≤ ∑ n ∈ A, (∑ d ∈ (Dset z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => sq_nonneg _)
  -- Expand the square and swap sums!
  have hexpand : ∑ n ∈ A, (∑ d ∈ (Dset z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 =
      ∑ d1 ∈ Dset z, ∑ d2 ∈ Dset z, selbergLam z d1 * selbergLam z d2 *
        (((Finset.Ioc B t).filter (fun n => n % 12 = a ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) := by
    have h1 : ∀ n ∈ A, (∑ d ∈ (Dset z).filter (fun d => d ∣ n), selbergLam z d) ^ 2 =
        ∑ d1 ∈ Dset z, ∑ d2 ∈ Dset z, if Nat.lcm d1 d2 ∣ n then selbergLam z d1 * selbergLam z d2 else 0 := by
      intro n _
      rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      by_cases h1 : d1 ∣ n
      · rw [if_pos h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun d2 _ => ?_
        by_cases h2 : d2 ∣ n
        · rw [if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_neg h2, if_neg (fun hl => h2 (dvd_trans (Nat.dvd_lcm_right d1 d2) hl))]
      · rw [if_neg h1]
        symm; apply Finset.sum_eq_zero; intro d2 _
        rw [if_neg (fun hl => h1 (dvd_trans (Nat.dvd_lcm_left d1 d2) hl))]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    exact congrArg (fun S : Finset ℕ => (S.card : ℝ)) (by ext n; simp only [A, Finset.mem_filter]; tauto)
  rw [hexpand] at hstep1
  -- Split each count = (t - B) / (12 * lcm(d1, d2)) + error (|error| ≤ 1)!
  have hbound : ∑ d1 ∈ Dset z, ∑ d2 ∈ Dset z, selbergLam z d1 * selbergLam z d2 *
        (((Finset.Ioc B t).filter (fun n => n % 12 = a ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) ≤
      ((t - B : ℕ) : ℝ) / (12 * Gval z) + ((Dset z).card : ℝ) ^ 2 := by
    have hterm : ∀ d1 ∈ Dset z, ∀ d2 ∈ Dset z,
        selbergLam z d1 * selbergLam z d2 *
          (((Finset.Ioc B t).filter (fun n => n % 12 = a ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) ≤
        ((t - B : ℕ) : ℝ) / 12 * (selbergLam z d1 * selbergLam z d2 / (Nat.lcm d1 d2 : ℝ)) + 1 := by
      intro d1 hd1 d2 hd2
      have hlcm_pos : 0 < Nat.lcm d1 d2 := Nat.lcm_pos (Dset_pos hd1) (Dset_pos hd2)
      have hlcm_cop : Nat.Coprime (Nat.lcm d1 d2) 12 :=
        ((Dset_cop hd1).mul_left (Dset_cop hd2)).coprime_dvd_left (Nat.lcm_dvd_mul d1 d2)
      have herr := card_mod12_dvd_error B t a (Nat.lcm d1 d2) hBt ha hlcm_pos hlcm_cop
      set c := (((Finset.Ioc B t).filter (fun n => n % 12 = a ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ)
      set m := ((t - B : ℕ) : ℝ) / ((12 * Nat.lcm d1 d2 : ℕ) : ℝ)
      have hlam1 := selbergLam_abs_le_one hz1 hd1
      have hlam2 := selbergLam_abs_le_one hz1 hd2
      have hprod_le1 : |selbergLam z d1 * selbergLam z d2| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (selbergLam z d1), abs_nonneg (selbergLam z d2)]
      have hdiff : selbergLam z d1 * selbergLam z d2 * (c - m) ≤ 1 := by
        have h1 : selbergLam z d1 * selbergLam z d2 * (c - m) ≤ |selbergLam z d1 * selbergLam z d2 * (c - m)| :=
          le_abs_self _
        rw [abs_mul] at h1
        nlinarith [abs_nonneg (c - m), abs_nonneg (selbergLam z d1 * selbergLam z d2)]
      have hm_eq : selbergLam z d1 * selbergLam z d2 * m =
          ((t - B : ℕ) : ℝ) / 12 * (selbergLam z d1 * selbergLam z d2 / (Nat.lcm d1 d2 : ℝ)) := by
        simp only [m, Nat.cast_mul, Nat.cast_ofNat]; ring
      linarith
    calc ∑ d1 ∈ Dset z, ∑ d2 ∈ Dset z, selbergLam z d1 * selbergLam z d2 *
            (((Finset.Ioc B t).filter (fun n => n % 12 = a ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ)
        ≤ ∑ d1 ∈ Dset z, ∑ d2 ∈ Dset z,
            (((t - B : ℕ) : ℝ) / 12 * (selbergLam z d1 * selbergLam z d2 / (Nat.lcm d1 d2 : ℝ)) + 1) :=
          Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => hterm d1 hd1 d2 hd2
      _ = ((t - B : ℕ) : ℝ) / 12 * (∑ d1 ∈ Dset z, ∑ d2 ∈ Dset z,
            selbergLam z d1 * selbergLam z d2 / (Nat.lcm d1 d2 : ℝ)) + ((Dset z).card : ℝ) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, sq]
      _ = ((t - B : ℕ) : ℝ) / (12 * Gval z) + ((Dset z).card : ℝ) ^ 2 := by
          rw [selberg_diag hz1]; ring
  have hD_le := card_Dset_le z
  have hD_sq : ((Dset z).card : ℝ) ^ 2 ≤ ((z : ℝ) / 3 + 4) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ((Dset z).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  linarith

end OMA.A265402.Step3

-- ==================== Step3b_Numeric.lean ====================

namespace OMA.A265402.Step3b

lemma sum_Ioc_recip_eq_sbp (S : Finset ℕ) (B Y : ℕ) (hBY : B ≤ Y) :
    ∑ p ∈ S.filter (fun p => B < p ∧ p ≤ Y), (1 : ℝ) / (p : ℝ) =
      (((S.filter (fun p => B < p ∧ p ≤ Y)).card : ℕ) : ℝ) / (Y : ℝ) +
      ∑ t ∈ Finset.Ico B Y,
        (((S.filter (fun p => B < p ∧ p ≤ t)).card : ℕ) : ℝ) *
          ((1 : ℝ) / (t : ℝ) - (1 : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
  induction Y, hBY using Nat.le_induction with
  | base =>
    have hE : S.filter (fun p => B < p ∧ p ≤ B) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
    simp [hE]
  | succ k hBk ih =>
    have hIco : Finset.Ico B (k + 1) = insert k (Finset.Ico B k) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hk_not : k ∉ Finset.Ico B k := by simp
    rw [hIco, Finset.sum_insert hk_not]
    set Fk := S.filter (fun p => B < p ∧ p ≤ k)
    set Fk1 := S.filter (fun p => B < p ∧ p ≤ k + 1)
    by_cases hk1_mem : k + 1 ∈ S
    · have hF_eq : Fk1 = insert (k + 1) Fk := by
        ext p; simp only [Fk1, Fk, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hpS, h1, h2⟩
          by_cases heq : p = k + 1
          · left; exact heq
          · right; exact ⟨hpS, h1, by omega⟩
        · rintro (rfl | ⟨hpS, h1, h2⟩)
          · exact ⟨hk1_mem, by omega, le_refl _⟩
          · exact ⟨hpS, h1, by omega⟩
      have hk1_not : k + 1 ∉ Fk := by simp [Fk]
      rw [hF_eq, Finset.sum_insert hk1_not, Finset.card_insert_of_notMem hk1_not, ih]
      push_cast
      ring
    · have hF_eq : Fk1 = Fk := by
        ext p; simp only [Fk1, Fk, Finset.mem_filter]
        constructor
        · rintro ⟨hpS, h1, h2⟩
          have hne : p ≠ k + 1 := fun heq => hk1_mem (heq ▸ hpS)
          exact ⟨hpS, h1, by omega⟩
        · rintro ⟨hpS, h1, h2⟩
          exact ⟨hpS, h1, by omega⟩
      rw [hF_eq, ih]
      ring

lemma sbp_piece_bound (A : ℕ → ℕ) (B T1 T2 : ℕ) (g C : ℝ)
    (hB1 : 1 ≤ B) (hBT1 : B ≤ T1) (hT12 : T1 ≤ T2) (hg : 0 < g)
    (hA : ∀ t ∈ Finset.Ico T1 T2, (A t : ℝ) ≤ ((t - B : ℕ) : ℝ) / (12 * g) + C) :
    ∑ t ∈ Finset.Ico T1 T2, (A t : ℝ) * ((1 : ℝ) / (t : ℝ) - (1 : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤
      (Real.log ((T2 : ℝ) / (T1 : ℝ)) - (B : ℝ) * ((1 : ℝ) / (T1 : ℝ) - (1 : ℝ) / (T2 : ℝ))) / (12 * g) +
      C * ((1 : ℝ) / (T1 : ℝ) - (1 : ℝ) / (T2 : ℝ)) := by
  have hterm : ∀ t ∈ Finset.Ico T1 T2,
      (A t : ℝ) * ((1 : ℝ) / (t : ℝ) - (1 : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤
      (1 / (12 * g)) * (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) +
      (C - (B : ℝ) / (12 * g)) * ((1 : ℝ) / (t : ℝ) - (1 : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
    intro t ht
    have ht1 := (Finset.mem_Ico.mp ht).1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t + 1)
    have hdiff_nn : (0 : ℝ) ≤ (1 : ℝ) / (t : ℝ) - (1 : ℝ) / ((t + 1 : ℕ) : ℝ) := by
      have : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ t)
      have := one_div_le_one_div_of_le ht_pos this
      linarith
    have h1 := mul_le_mul_of_nonneg_right (hA t ht) hdiff_nn
    have hsub_cast : ((t - B : ℕ) : ℝ) = (t : ℝ) - (B : ℝ) := Nat.cast_sub (by omega)
    have halg : (((t - B : ℕ) : ℝ) / (12 * g) + C) * ((1 : ℝ) / (t : ℝ) - (1 : ℝ) / ((t + 1 : ℕ) : ℝ)) =
        (1 / (12 * g)) * (1 / ((t + 1 : ℕ) : ℝ)) +
        (C - (B : ℝ) / (12 * g)) * ((1 : ℝ) / (t : ℝ) - (1 : ℝ) / ((t + 1 : ℕ) : ℝ)) := by
      rw [hsub_cast]
      have ht_ne : (t : ℝ) ≠ 0 := ne_of_gt ht_pos
      have ht1_ne : ((t + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt ht1_pos
      have hg_ne : (12 : ℝ) * g ≠ 0 := by positivity
      have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      rw [hcast] at ht1_ne ⊢
      field_simp
      ring
    have hlog : (1 : ℝ) / ((t + 1 : ℕ) : ℝ) ≤ Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) := by
      rw [← Real.log_div (ne_of_gt ht1_pos) (ne_of_gt ht_pos)]
      have h := Real.one_sub_inv_le_log_of_pos (div_pos ht1_pos ht_pos)
      have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      have heq : 1 - (((t + 1 : ℕ) : ℝ) / (t : ℝ))⁻¹ = 1 / ((t + 1 : ℕ) : ℝ) := by
        rw [hcast]; field_simp; ring
      linarith
    have hlog_mul : (1 / (12 * g)) * (1 / ((t + 1 : ℕ) : ℝ)) ≤
        (1 / (12 * g)) * (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  have htel_log : ∑ t ∈ Finset.Ico T1 T2, (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) =
      Real.log ((T2 : ℝ) / (T1 : ℝ)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hgen : ∀ n : ℕ, ∑ i ∈ Finset.range n,
        (Real.log ((T1 + i + 1 : ℕ) : ℝ) - Real.log ((T1 + i : ℕ) : ℝ)) =
        Real.log ((T1 + n : ℕ) : ℝ) - Real.log (T1 : ℝ) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have : T1 + (n + 1) = T1 + n + 1 := by omega
        rw [this]; ring
    rw [hgen (T2 - T1), Nat.add_sub_of_le hT12,
        Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
  have htel_inv : ∑ t ∈ Finset.Ico T1 T2, ((1 : ℝ) / (t : ℝ) - (1 : ℝ) / ((t + 1 : ℕ) : ℝ)) =
      (1 : ℝ) / (T1 : ℝ) - (1 : ℝ) / (T2 : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hgen : ∀ n : ℕ, ∑ i ∈ Finset.range n,
        ((1 : ℝ) / ((T1 + i : ℕ) : ℝ) - (1 : ℝ) / ((T1 + i + 1 : ℕ) : ℝ)) =
        (1 : ℝ) / (T1 : ℝ) - (1 : ℝ) / ((T1 + n : ℕ) : ℝ) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have : T1 + (n + 1) = T1 + n + 1 := by omega
        rw [this]; ring
    rw [hgen (T2 - T1), Nat.add_sub_of_le hT12]
  rw [htel_log, htel_inv] at hsum_le
  have hrhs : 1 / (12 * g) * Real.log ((T2 : ℝ) / (T1 : ℝ)) +
      (C - (B : ℝ) / (12 * g)) * ((1 : ℝ) / (T1 : ℝ) - (1 : ℝ) / (T2 : ℝ)) =
      (Real.log ((T2 : ℝ) / (T1 : ℝ)) - (B : ℝ) * ((1 : ℝ) / (T1 : ℝ) - (1 : ℝ) / (T2 : ℝ))) / (12 * g) +
      C * ((1 : ℝ) / (T1 : ℝ) - (1 : ℝ) / (T2 : ℝ)) := by ring
  linarith

lemma log_three_gt : (19 : ℝ) / 12 * Real.log 2 < Real.log 3 := by
  have h : ((2 : ℝ) ^ 19) < ((3 : ℝ) ^ 12) := by norm_num
  have hlog := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma log_eleven_div_seven_gt : (7 : ℝ) / 11 * Real.log 2 < Real.log ((11 : ℝ) / 7) := by
  have h : ((2 : ℝ) ^ 7) < (((11 : ℝ) / 7) ^ 11) := by norm_num
  have hlog := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

-- Seven-interval Selberg tail bound from B = 20000 to Y = 81920000!
-- Parametrized by the Selberg bound hSelb and Gval bounds so it plugs straight into Step3!
lemma selberg_tail_le_351 (S : Finset ℕ) (a : ℕ) (G : ℕ → ℝ)
    (hSelb : ∀ t z, 1 ≤ z → z ≤ 20000 → 20000 ≤ t →
      (((S.filter (fun p => 20000 < p ∧ p ≤ t)).card : ℕ) : ℝ) ≤
        ((t - 20000 : ℕ) : ℝ) / (12 * G z) + ((z : ℝ) / 3 + 4) ^ 2)
    (hG32 : (177 : ℝ) / 100 ≤ G 32)
    (hG64 : (1905 : ℝ) / 1000 ≤ G 64)
    (hG128 : (2126 : ℝ) / 1000 ≤ G 128)
    (hG256 : (2357 : ℝ) / 1000 ≤ G 256)
    (hG512 : (2588 : ℝ) / 1000 ≤ G 512)
    (hG1024 : (2819 : ℝ) / 1000 ≤ G 1024)
    (hG2048 : (3050 : ℝ) / 1000 ≤ G 2048) :
    ∑ p ∈ S.filter (fun p => 20000 < p ∧ p ≤ 81920000), (1 : ℝ) / (p : ℝ) ≤ 351 / 1000 := by
  let _ := a
  set A : ℕ → ℕ := fun t => (S.filter (fun p => 20000 < p ∧ p ≤ t)).card
  rw [sum_Ioc_recip_eq_sbp S 20000 81920000 (by norm_num)]
  have hlog2_lt : Real.log 2 < 693148 / 1000000 := by
    have := Real.log_two_lt_d9; linarith
  -- Split Ico 20000 81920000 into 7 intervals!
  have hsplit : ∀ f : ℕ → ℝ,
      ∑ t ∈ Finset.Ico 20000 81920000, f t =
        (∑ t ∈ Finset.Ico 20000 40000, f t) +
        (∑ t ∈ Finset.Ico 40000 160000, f t) +
        (∑ t ∈ Finset.Ico 160000 640000, f t) +
        (∑ t ∈ Finset.Ico 640000 2560000, f t) +
        (∑ t ∈ Finset.Ico 2560000 10240000, f t) +
        (∑ t ∈ Finset.Ico 10240000 40960000, f t) +
        (∑ t ∈ Finset.Ico 40960000 81920000, f t) := by
    intro f
    have hcat : ∀ a b c : ℕ, a ≤ b → b ≤ c →
        ∑ t ∈ Finset.Ico a c, f t = (∑ t ∈ Finset.Ico a b, f t) + ∑ t ∈ Finset.Ico b c, f t :=
      fun a b c hab hbc => (Finset.sum_Ico_consecutive f hab hbc).symm
    rw [hcat 20000 40960000 81920000 (by norm_num) (by norm_num),
        hcat 20000 10240000 40960000 (by norm_num) (by norm_num),
        hcat 20000 2560000 10240000 (by norm_num) (by norm_num),
        hcat 20000 640000 2560000 (by norm_num) (by norm_num),
        hcat 20000 160000 640000 (by norm_num) (by norm_num),
        hcat 20000 40000 160000 (by norm_num) (by norm_num)]
  rw [hsplit]
  have hA_g : ∀ t z (g : ℝ), 1 ≤ z → z ≤ 20000 → 20000 ≤ t → 0 < g → g ≤ G z →
      (A t : ℝ) ≤ ((t - 20000 : ℕ) : ℝ) / (12 * g) + ((z : ℝ) / 3 + 4) ^ 2 := by
    intro t z g hz1 hzB ht hg hgG
    have h1 := hSelb t z hz1 hzB ht
    have hdiv : ((t - 20000 : ℕ) : ℝ) / (12 * G z) ≤ ((t - 20000 : ℕ) : ℝ) / (12 * g) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    linarith
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hp1 := sbp_piece_bound A 20000 20000 40000 (177 / 100) (((32 : ℝ) / 3 + 4) ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => hA_g t 32 _ (by norm_num) (by norm_num) (Finset.mem_Ico.mp ht).1 (by norm_num) hG32)
  have hp2 := sbp_piece_bound A 20000 40000 160000 (1905 / 1000) (((64 : ℝ) / 3 + 4) ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => hA_g t 64 _ (by norm_num) (by norm_num) (by have := (Finset.mem_Ico.mp ht).1; omega) (by norm_num) hG64)
  have hp3 := sbp_piece_bound A 20000 160000 640000 (2126 / 1000) (((128 : ℝ) / 3 + 4) ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => hA_g t 128 _ (by norm_num) (by norm_num) (by have := (Finset.mem_Ico.mp ht).1; omega) (by norm_num) hG128)
  have hp4 := sbp_piece_bound A 20000 640000 2560000 (2357 / 1000) (((256 : ℝ) / 3 + 4) ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => hA_g t 256 _ (by norm_num) (by norm_num) (by have := (Finset.mem_Ico.mp ht).1; omega) (by norm_num) hG256)
  have hp5 := sbp_piece_bound A 20000 2560000 10240000 (2588 / 1000) (((512 : ℝ) / 3 + 4) ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => hA_g t 512 _ (by norm_num) (by norm_num) (by have := (Finset.mem_Ico.mp ht).1; omega) (by norm_num) hG512)
  have hp6 := sbp_piece_bound A 20000 10240000 40960000 (2819 / 1000) (((1024 : ℝ) / 3 + 4) ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => hA_g t 1024 _ (by norm_num) (by norm_num) (by have := (Finset.mem_Ico.mp ht).1; omega) (by norm_num) hG1024)
  have hp7 := sbp_piece_bound A 20000 40960000 81920000 (3050 / 1000) (((2048 : ℝ) / 3 + 4) ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => hA_g t 2048 _ (by norm_num) (by norm_num) (by have := (Finset.mem_Ico.mp ht).1; omega) (by norm_num) hG2048)
  have hend : (A 81920000 : ℝ) / (81920000 : ℝ) ≤
      ((((81920000 - 20000 : ℕ) : ℝ) / (12 * (3050 / 1000 : ℝ))) + ((2048 : ℝ) / 3 + 4) ^ 2) / 81920000 :=
    div_le_div_of_nonneg_right
      (hA_g 81920000 2048 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hG2048) (by norm_num)
  norm_num at hp1 hp2 hp3 hp4 hp5 hp6 hp7 hend
  rw [hlog4] at hp2 hp3 hp4 hp5 hp6
  simp only [one_div, Nat.cast_add, Nat.cast_one]
  change (A 81920000 : ℝ) / 81920000 + _ ≤ 351 / 1000
  linarith

-- ============================================================================
-- Part C: Binary-tree scaled sum for B = 20000
-- ============================================================================

def smallDivs : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

def bad1 : List ℕ :=
  [13, 5, 17, 29, 41, 53, 89, 101, 113, 137, 149, 173, 197, 233, 257, 269,
   281, 293, 317, 353, 389, 401, 449, 461]

def bad5 : List ℕ :=
  [5, 17, 29, 13, 37, 61, 73, 97, 109, 157, 181, 193, 229, 241, 277, 313,
   337, 349, 373, 397, 409, 421, 433, 457]

def isCand1 (p : ℕ) : Bool :=
  p ≥ 13 && p != 61 &&
  smallDivs.all (fun d => d >= p || p % d != 0) &&
  (p % 8 != 5 || bad1.all (fun q => ((p * p + 1) / 2) % q != 0))

def isCand5 (p : ℕ) : Bool :=
  p ≥ 17 && p != 17 && p != 41 && p != 101 && p != 137 && p != 233 && p != 401 &&
  smallDivs.all (fun d => d >= p || p % d != 0) &&
  (p % 8 != 5 || bad5.all (fun q => ((p * p + 1) / 2) % q != 0))

def scaledTerm (f : ℕ → Bool) (p : ℕ) : ℕ :=
  if f p then (1000000000 + p - 1) / p else 0

def binSum (f : ℕ → Bool) (res stop : ℕ) : ℕ → ℕ → ℕ
  | start, 0 => if start < stop then scaledTerm f (12 * start + res) else 0
  | start, d + 1 => binSum f res stop start d + binSum f res stop (start + 2 ^ d) d

lemma binSum_eq_sum (f : ℕ → Bool) (res stop : ℕ) :
    ∀ d start, binSum f res stop start d =
      ∑ k ∈ (Finset.Ico start (start + 2 ^ d)).filter (· < stop), scaledTerm f (12 * k + res) := by
  intro d
  induction d with
  | zero =>
    intro start
    simp only [binSum, pow_zero]
    have hIco : Finset.Ico start (start + 1) = {start} := by ext k; simp
    rw [hIco]
    by_cases h : start < stop
    · rw [if_pos h, Finset.filter_singleton, if_pos h, Finset.sum_singleton]
    · rw [if_neg h, Finset.filter_singleton, if_neg h, Finset.sum_empty]
  | succ d ih =>
    intro start
    simp only [binSum, ih]
    rw [← Finset.sum_union]
    · congr 1
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      omega
    · rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2
      omega

lemma binSum_1_le : binSum isCand1 1 1667 1 11 ≤ 122000000 := by decide
lemma binSum_5_le : binSum isCand5 5 1667 1 11 ≤ 111000000 := by decide

-- Soundness: if ∀ p ∈ S, p.Prime ∧ p % 12 = res ∧ (p ≤ 20000 → f p = true), then
-- ∑ p ∈ S.filter (· ≤ 20000), 1 / p ≤ (binSum f res 1667 1 11 : ℝ) / 10^9!
lemma small_sum_le_of_cand (S : Finset ℕ) (res : ℕ) (f : ℕ → Bool)
    (hres : res = 1 ∨ res = 5)
    (hS : ∀ p ∈ S, p.Prime ∧ p % 12 = res)
    (hf : ∀ p ∈ S, p ≤ 20000 → f p = true)
    (h5not : res = 5 → 5 ∉ S) :
    ∑ p ∈ S.filter (· ≤ 20000), (1 : ℝ) / (p : ℝ) ≤ (binSum f res 1667 1 11 : ℝ) / 1000000000 := by
  have hsum_eq : binSum f res 1667 1 11 =
      ∑ k ∈ Finset.Ico 1 1667, scaledTerm f (12 * k + res) := by
    rw [binSum_eq_sum]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [hsum_eq, Nat.cast_sum, Finset.sum_div]
  have hmap : ∀ p ∈ S.filter (· ≤ 20000), p / 12 ∈ Finset.Ico 1 1667 := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have hple := (Finset.mem_filter.mp hp).2
    have ⟨hpp, hpm⟩ := hS p hpS
    rw [Finset.mem_Ico]
    have hp_ge13 : 12 ≤ p := by
      rcases hres with rfl | rfl
      · have := hpp.two_le; omega
      · have hne5 : p ≠ 5 := fun h5 => h5not rfl (h5 ▸ hpS)
        have := hpp.two_le; omega
    omega
  have hinj : Set.InjOn (fun p => p / 12) (S.filter (· ≤ 20000)) := by
    intro p1 h1 p2 h2 heq
    have hm1 := (hS p1 (Finset.mem_filter.mp h1).1).2
    have hm2 := (hS p2 (Finset.mem_filter.mp h2).1).2
    dsimp at heq
    omega
  calc ∑ p ∈ S.filter (· ≤ 20000), (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ S.filter (· ≤ 20000), (scaledTerm f (12 * (p / 12) + res) : ℝ) / 1000000000 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpS := (Finset.mem_filter.mp hp).1
        have hple := (Finset.mem_filter.mp hp).2
        have ⟨hpp, hpm⟩ := hS p hpS
        have hpeq : 12 * (p / 12) + res = p := by omega
        rw [hpeq, scaledTerm, if_pos (hf p hpS hple)]
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        rw [div_le_div_iff₀ hp_pos (by norm_num)]
        have hceil : 1000000000 ≤ ((1000000000 + p - 1) / p) * p := by
          have := Nat.lt_div_mul_add (a := 1000000000 + p - 1) hpp.pos
          omega
        have hceil_r : (1000000000 : ℝ) ≤ (((1000000000 + p - 1) / p : ℕ) : ℝ) * (p : ℝ) := by
          exact_mod_cast hceil
        linarith
    _ = ∑ k ∈ (S.filter (· ≤ 20000)).image (· / 12), (scaledTerm f (12 * k + res) : ℝ) / 1000000000 :=
        (Finset.sum_image (f := fun k => (scaledTerm f (12 * k + res) : ℝ) / 1000000000) hinj).symm
    _ ≤ ∑ k ∈ Finset.Ico 1 1667, (scaledTerm f (12 * k + res) : ℝ) / 1000000000 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk; exact hmap p hp
        · intro _ _ _; exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

-- Fast primality certificate for q < 22^2 = 484!
def isPrime22 (q : ℕ) : Bool :=
  q ≥ 2 && (List.range 22).all (fun d => d < 2 || d * d > q || q % d != 0)

lemma prime_of_isPrime22 {q : ℕ} (hqlt : q < 484) (h : isPrime22 q = true) : q.Prime := by
  simp only [isPrime22, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm2 hmlt hdvd => ?_⟩
  have hq2 : 2 ≤ q := h.1
  have hmin := Nat.minFac_prime (by omega : q ≠ 1)
  have hnq : ¬ q.Prime := by
    intro hp; rcases hp.eq_one_or_self_of_dvd m hdvd with h1 | h2 <;> omega
  have hm_le : q.minFac * q.minFac ≤ q := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnq
  have hm_lt22 : q.minFac < 22 := by nlinarith
  have hm_ge2 : 2 ≤ q.minFac := hmin.two_le
  have hcheck := h.2 q.minFac hm_lt22
  have hmod0 : q % q.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q)
  rcases hcheck with (h1 | h2) | h3 <;> omega

lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide
lemma bad1_spec : ∀ q ∈ bad1, q.Prime ∧ (q % 12 ≠ 1 ∨ q = 13) := by
  have h : bad1.all (fun q => q < 484 && isPrime22 q && (q % 12 != 1 || q == 13)) = true := by decide
  intro q hq
  have hq' := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hq'
  exact ⟨prime_of_isPrime22 hq'.1.1 hq'.1.2, hq'.2⟩

lemma bad5_spec : ∀ q ∈ bad5, q.Prime ∧ (q % 12 ≠ 5 ∨ q = 5 ∨ q = 17 ∨ q = 29) := by
  have h : bad5.all (fun q => q < 484 && isPrime22 q && (q % 12 != 5 || q == 5 || q == 17 || q == 29)) = true := by decide
  intro q hq
  have hq' := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hq'
  refine ⟨prime_of_isPrime22 hq'.1.1 hq'.1.2, ?_⟩
  tauto

-- General helper: if p % 8 = 5 and k < v2(p - 1) and ((p^(2^k)+1)/2 ∣ n) with all primes of n ≡ res (mod 12)
-- (res ∈ {1, 5}), then k = 1!
lemma force_k1_of_mod8_five {n p k : ℕ} (hp8 : p % 8 = 5) (hk_lt : k < (p - 1).factorization 2)
    (hall4 : ∀ q ∈ n.primeFactors, q % 4 = 1) (hn0 : n ≠ 0)
    (hdvd : (p ^ (2 ^ k) + 1) / 2 ∣ n) : k = 1 := by
  have he2 : (p - 1).factorization 2 = 2 := by
    have h4 : 2 ^ 2 ∣ p - 1 := by omega
    have h8 : ¬ 2 ^ 3 ∣ p - 1 := by omega
    have hge : 2 ≤ (p - 1).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4
    have hlt : ¬ 3 ≤ (p - 1).factorization 2 := fun h =>
      h8 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
    omega
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · exfalso
    -- (p + 1) / 2 ≡ 3 (mod 4), so it must have a prime factor ≡ 3 (mod 4)!
    set m := (p ^ (2 ^ 0) + 1) / 2
    have hm_mod : m % 4 = 3 := by simp [m]; omega
    -- Product of integers ≡ 1 (mod 4) is ≡ 1 (mod 4)!
    have hprod_mod : ∀ a : ℕ, 0 < a → (∀ q, q.Prime → q ∣ a → q % 4 = 1) → a % 4 = 1 := by
      intro a
      induction a using Nat.strongRecOn with
      | ind a ih =>
        intro hapos hq4
        by_cases ha1 : a = 1
        · subst ha1; norm_num
        · obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd ha1
          obtain ⟨b, rfl⟩ := hqa
          have hbpos : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hapos)
          have hblt : b < q * b := lt_mul_of_one_lt_left hbpos hq.one_lt
          have hb1 : b % 4 = 1 := ih b hblt hbpos (fun r hr hrb => hq4 r hr (dvd_mul_of_dvd_right hrb q))
          have hq1 : q % 4 = 1 := hq4 q hq (dvd_mul_right q b)
          rw [Nat.mul_mod, hq1, hb1]
    have hm1 : m % 4 = 1 := hprod_mod m (by simp [m]; omega) fun q hq hqm =>
      hall4 q (Nat.mem_primeFactors.mpr ⟨hq, dvd_trans hqm hdvd, hn0⟩)
    omega
  · rfl

-- Helper: v2(p - 1) for explicit primes!
lemma v2_eq_of_dvd_not_dvd {m e : ℕ} (hm : m ≠ 0) (h1 : 2 ^ e ∣ m) (h2 : ¬ 2 ^ (e + 1) ∣ m) :
    m.factorization 2 = e := by
  have hge : e ≤ m.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp h1
  have hlt : ¬ e + 1 ≤ m.factorization 2 := fun h =>
    h2 ((Nat.prime_two.pow_dvd_iff_le_factorization hm).mpr h)
  omega

-- Explicit small prime exclusions:
-- Class 1: 13 ∉ n.primeFactors, 61 ∉ n.primeFactors!
-- Class 5: 5, 17, 29, 101, 137, 41, 233, 401 ∉ n.primeFactors!
lemma elim_small_class1 {n : ℕ} (hn0 : n ≠ 0)
    (h1 : ∀ p ∈ n.primeFactors, p % 12 = 1)
    (hpow : ∀ p ∈ n.primeFactors, ∃ k < (p - 1).factorization 2, (p ^ (2 ^ k) + 1) / 2 ∣ n) :
    13 ∉ n.primeFactors ∧ 61 ∉ n.primeFactors := by
  have hall4 : ∀ q ∈ n.primeFactors, q % 4 = 1 := fun q hq => by have := h1 q hq; omega
  have h13 : 13 ∉ n.primeFactors := by
    intro hmem
    obtain ⟨k, hk_lt, hdvd⟩ := hpow 13 hmem
    have hk1 := force_k1_of_mod8_five (by norm_num : 13 % 8 = 5) hk_lt hall4 hn0 hdvd
    subst hk1
    have h5 : 5 ∣ n := dvd_trans (by norm_num : 5 ∣ (13 ^ (2 ^ 1) + 1) / 2) hdvd
    have := h1 5 (Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩)
    omega
  have h1861 : 1861 ∉ n.primeFactors := by
    intro hmem
    obtain ⟨k, hk_lt, hdvd⟩ := hpow 1861 hmem
    have hk1 := force_k1_of_mod8_five (by norm_num : 1861 % 8 = 5) hk_lt hall4 hn0 hdvd
    subst hk1
    have h1229 : 1229 ∣ n := dvd_trans (by norm_num : 1229 ∣ (1861 ^ (2 ^ 1) + 1) / 2) hdvd
    have := h1 1229 (Nat.mem_primeFactors.mpr ⟨by norm_num, h1229, hn0⟩)
    omega
  have h61 : 61 ∉ n.primeFactors := by
    intro hmem
    obtain ⟨k, hk_lt, hdvd⟩ := hpow 61 hmem
    have hk1 := force_k1_of_mod8_five (by norm_num : 61 % 8 = 5) hk_lt hall4 hn0 hdvd
    subst hk1
    have h1861_dvd : 1861 ∣ n := dvd_trans (by norm_num : 1861 ∣ (61 ^ (2 ^ 1) + 1) / 2) hdvd
    exact h1861 (Nat.mem_primeFactors.mpr ⟨by norm_num, h1861_dvd, hn0⟩)
  exact ⟨h13, h61⟩

lemma elim_small_class5 {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n)
    (h5 : ∀ p ∈ n.primeFactors, p % 12 = 5)
    (hpow : ∀ p ∈ n.primeFactors, ∃ k, 1 ≤ k ∧ k < (p - 1).factorization 2 ∧ (p ^ (2 ^ k) + 1) / 2 ∣ n) :
    5 ∉ n.primeFactors ∧ 17 ∉ n.primeFactors ∧ 29 ∉ n.primeFactors ∧
    41 ∉ n.primeFactors ∧ 101 ∉ n.primeFactors ∧ 137 ∉ n.primeFactors ∧
    233 ∉ n.primeFactors ∧ 401 ∉ n.primeFactors := by
  have hall4 : ∀ q ∈ n.primeFactors, q % 4 = 1 := fun q hq => by have := h5 q hq; omega
  have hnot5 : 5 ∉ n.primeFactors := by
    intro hmem
    obtain ⟨k, _, hk_lt, hdvd⟩ := hpow 5 hmem
    have hk1 := force_k1_of_mod8_five (by norm_num : 5 % 8 = 5) hk_lt hall4 hn0 hdvd
    subst hk1
    have h13 : 13 ∣ n := dvd_trans (by norm_num : 13 ∣ (5 ^ (2 ^ 1) + 1) / 2) hdvd
    have := h5 13 (Nat.mem_primeFactors.mpr ⟨by norm_num, h13, hn0⟩); omega
  have hnot29 : 29 ∉ n.primeFactors := by
    intro hmem
    obtain ⟨k, _, hk_lt, hdvd⟩ := hpow 29 hmem
    have hk1 := force_k1_of_mod8_five (by norm_num : 29 % 8 = 5) hk_lt hall4 hn0 hdvd
    subst hk1
    have h421 : 421 ∣ n := dvd_trans (by norm_num : 421 ∣ (29 ^ (2 ^ 1) + 1) / 2) hdvd
    have := h5 421 (Nat.mem_primeFactors.mpr ⟨by norm_num, h421, hn0⟩); omega
  have hnot101 : 101 ∉ n.primeFactors := by
    intro hmem
    obtain ⟨k, _, hk_lt, hdvd⟩ := hpow 101 hmem
    have hk1 := force_k1_of_mod8_five (by norm_num : 101 % 8 = 5) hk_lt hall4 hn0 hdvd
    subst hk1
    have h5101 : 5101 ∣ n := dvd_trans (by norm_num : 5101 ∣ (101 ^ (2 ^ 1) + 1) / 2) hdvd
    have := h5 5101 (Nat.mem_primeFactors.mpr ⟨by norm_num, h5101, hn0⟩); omega
  have hnot17 : 17 ∉ n.primeFactors := by
    intro hmem
    obtain ⟨k, hk1, hk_lt, hdvd⟩ := hpow 17 hmem
    have he : (17 - 1).factorization 2 = 4 := v2_eq_of_dvd_not_dvd (by norm_num) (by norm_num) (by norm_num)
    rw [he] at hk_lt
    interval_cases k
    · exact hnot5 (Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_trans (by norm_num) hdvd, hn0⟩)
    · have h41761 : 41761 ∣ n := dvd_trans (by norm_num) hdvd
      have := h5 41761 (Nat.mem_primeFactors.mpr ⟨by norm_num, h41761, hn0⟩); omega
    · have h18913 : 18913 ∣ n := dvd_trans (by norm_num) hdvd
      have := h5 18913 (Nat.mem_primeFactors.mpr ⟨by norm_num, h18913, hn0⟩); omega
  have hnot137 : 137 ∉ n.primeFactors := by
    intro hmem
    obtain ⟨k, hk1, hk_lt, hdvd⟩ := hpow 137 hmem
    have he : (137 - 1).factorization 2 = 3 := v2_eq_of_dvd_not_dvd (by norm_num) (by norm_num) (by norm_num)
    rw [he] at hk_lt
    interval_cases k
    · exact hnot5 (Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_trans (by norm_num) hdvd, hn0⟩)
    · have h3049 : 3049 ∣ n := dvd_trans (by norm_num) hdvd
      have := h5 3049 (Nat.mem_primeFactors.mpr ⟨by norm_num, h3049, hn0⟩); omega
  have hnot41 : 41 ∉ n.primeFactors := by
    intro hmem
    obtain ⟨k, hk1, hk_lt, hdvd⟩ := hpow 41 hmem
    have he : (41 - 1).factorization 2 = 3 := v2_eq_of_dvd_not_dvd (by norm_num) (by norm_num) (by norm_num)
    rw [he] at hk_lt
    interval_cases k
    · exact (Nat.squarefree_iff_prime_squarefree.mp hsq) 29 (by norm_num) (dvd_trans (by norm_num) hdvd)
    · exact hnot137 (Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_trans (by norm_num) hdvd, hn0⟩)
  have hnot233 : 233 ∉ n.primeFactors := by
    intro hmem
    obtain ⟨k, hk1, hk_lt, hdvd⟩ := hpow 233 hmem
    have he : (233 - 1).factorization 2 = 3 := v2_eq_of_dvd_not_dvd (by norm_num) (by norm_num) (by norm_num)
    rw [he] at hk_lt
    interval_cases k
    · exact hnot5 (Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_trans (by norm_num) hdvd, hn0⟩)
    · exact hnot137 (Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_trans (by norm_num) hdvd, hn0⟩)
  have hnot401 : 401 ∉ n.primeFactors := by
    intro hmem
    obtain ⟨k, hk1, hk_lt, hdvd⟩ := hpow 401 hmem
    have he : (401 - 1).factorization 2 = 4 := v2_eq_of_dvd_not_dvd (by norm_num) (by norm_num) (by norm_num)
    rw [he] at hk_lt
    interval_cases k
    · have h37 : 37 ∣ n := dvd_trans (by norm_num) hdvd
      have := h5 37 (Nat.mem_primeFactors.mpr ⟨by norm_num, h37, hn0⟩); omega
    · exact hnot137 (Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_trans (by norm_num) hdvd, hn0⟩)
    · exact hnot17 (Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_trans (by norm_num) hdvd, hn0⟩)
  exact ⟨hnot5, hnot17, hnot29, hnot41, hnot101, hnot137, hnot233, hnot401⟩

-- Final 5-line deduction: if sum_{p ∈ S} 1/p > 1/2 and sum_{p ∈ S, p ≤ 81920000} 1/p ≤ 473 / 1000,
-- then 30000000 ≤ ∑ p ∈ S, Real.log (p : ℝ)!
lemma log_sum_ge_30M (S : Finset ℕ) (hpr : ∀ p ∈ S, p.Prime)
    (hgt : (1 : ℝ) / 2 < ∑ p ∈ S, (1 : ℝ) / (p : ℝ))
    (hle : ∑ p ∈ S.filter (· ≤ 81920000), (1 : ℝ) / (p : ℝ) ≤ 473 / 1000) :
    (30000000 : ℝ) ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
  set S_big := S.filter (fun p => ¬ p ≤ 81920000)
  have hpart : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ S.filter (· ≤ 81920000), (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ S_big, (1 : ℝ) / (p : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not S (· ≤ 81920000) _).symm
  have hbig_gt : (27 : ℝ) / 1000 < ∑ p ∈ S_big, (1 : ℝ) / (p : ℝ) := by linarith
  -- For every p ∈ S_big: p > 81920000, and Real.log 81920000 > 18!
  -- Wait: 2^26 = 67108864 < 81920000, and 26 * log 2 > 26 * 0.693147 = 18.0218 > 18!
  have hlogY : (18 : ℝ) < Real.log (81920000 : ℝ) := by
    have h1 : (2 : ℝ) ^ 26 < (81920000 : ℝ) := by norm_num
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    push_cast at h2
    linarith
  have hterm : ∀ p ∈ S_big, (81920000 : ℝ) * 18 * ((1 : ℝ) / (p : ℝ)) ≤ Real.log (p : ℝ) := by
    intro p hp
    have hp_gt : 81920000 < p := by have := (Finset.mem_filter.mp hp).2; omega
    have hp_r : (81920000 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
    have hlogp : (18 : ℝ) < Real.log (p : ℝ) :=
      lt_trans hlogY (Real.log_lt_log (by norm_num) hp_r)
    have hmul : (81920000 : ℝ) * 18 ≤ (p : ℝ) * Real.log (p : ℝ) := by nlinarith
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hsum_big : (81920000 : ℝ) * 18 * (∑ p ∈ S_big, (1 : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ S_big, Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsub_log : ∑ p ∈ S_big, Real.log (p : ℝ) ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro p hp _
    exact Real.log_nonneg (by exact_mod_cast (hpr p hp).one_lt.le)
  linarith

end OMA.A265402.Step3b

-- ==================== Step4_ZeroEst.lean ====================

namespace OMA.A265402.Step4

open Polynomial

-- 1. Distinctness of b2 * r + b1 * s on [-Rh, Rh] x [-Sh, Sh]
lemma linear_comb_inj {b1 b2 Rh Sh : ℕ} (hcop : Nat.Coprime b1 b2)
    (hRS : 2 * Rh + 1 ≤ b1 ∨ 2 * Sh + 1 ≤ b2)
    {r1 s1 r2 s2 : ℤ} (hr1 : |r1| ≤ Rh) (hr2 : |r2| ≤ Rh) (hs1 : |s1| ≤ Sh) (hs2 : |s2| ≤ Sh)
    (heq : (b2 : ℤ) * r1 + (b1 : ℤ) * s1 = (b2 : ℤ) * r2 + (b1 : ℤ) * s2) :
    r1 = r2 ∧ s1 = s2 := by
  have hdiff : (b2 : ℤ) * (r1 - r2) = (b1 : ℤ) * (s2 - s1) := by linarith
  have hcop_z : IsCoprime (b1 : ℤ) (b2 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hb1_dvd : (b1 : ℤ) ∣ r1 - r2 := hcop_z.dvd_of_dvd_mul_left ⟨s2 - s1, hdiff⟩
  have hb2_dvd : (b2 : ℤ) ∣ s2 - s1 := hcop_z.symm.dvd_of_dvd_mul_left ⟨r1 - r2, hdiff.symm⟩
  have hr_abs : |r1 - r2| ≤ 2 * (Rh : ℤ) := by
    have := abs_sub r1 r2; linarith [abs_nonneg r1, abs_nonneg r2]
  have hs_abs : |s2 - s1| ≤ 2 * (Sh : ℤ) := by
    have := abs_sub s2 s1; linarith [abs_nonneg s1, abs_nonneg s2]
  rcases hRS with hR | hS
  · have hr0 : r1 - r2 = 0 := by
      by_contra hne
      have hdvd_abs : (b1 : ℤ) ∣ |r1 - r2| := by
        rcases le_or_gt 0 (r1 - r2) with h | h
        · rw [abs_of_nonneg h]; exact hb1_dvd
        · rw [abs_of_neg h]; exact dvd_neg.mpr hb1_dvd
      have hle := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
      omega
    have hr_eq : r1 = r2 := by omega
    have hb1_pos : (0 : ℤ) < (b1 : ℤ) := by omega
    have hs0 : s2 - s1 = 0 := by nlinarith
    exact ⟨hr_eq, by omega⟩
  · have hs0 : s2 - s1 = 0 := by
      by_contra hne
      have hdvd_abs : (b2 : ℤ) ∣ |s2 - s1| := by
        rcases le_or_gt 0 (s2 - s1) with h | h
        · rw [abs_of_nonneg h]; exact hb2_dvd
        · rw [abs_of_neg h]; exact dvd_neg.mpr hb2_dvd
      have hle := Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
      omega
    have hs_eq : s1 = s2 := by omega
    have hb2_pos : (0 : ℤ) < (b2 : ℤ) := by omega
    have hr0 : r1 - r2 = 0 := by nlinarith
    exact ⟨by omega, hs_eq⟩

-- 2. Injectivity of (r, s) ↦ p^r * q^s for distinct primes p, q
lemma prime_zpow_eq_one_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {r s : ℤ}
    (heq : (p : ℚ) ^ r * (q : ℚ) ^ s = 1) : r = 0 ∧ s = 0 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  obtain ⟨r1, r2, hr⟩ : ∃ r1 r2 : ℕ, r = (r1 : ℤ) - (r2 : ℤ) := ⟨r.toNat, (-r).toNat, by omega⟩
  obtain ⟨s1, s2, hs⟩ : ∃ s1 s2 : ℕ, s = (s1 : ℤ) - (s2 : ℤ) := ⟨s.toNat, (-s).toNat, by omega⟩
  rw [hr, hs, zpow_sub₀ hp0, zpow_sub₀ hq0, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast] at heq
  have hmul : (p : ℚ) ^ r1 * (q : ℚ) ^ s1 = (p : ℚ) ^ r2 * (q : ℚ) ^ s2 := by
    have h1 : (p : ℚ) ^ r2 ≠ 0 := pow_ne_zero r2 hp0
    have h2 : (q : ℚ) ^ s2 ≠ 0 := pow_ne_zero s2 hq0
    field_simp at heq
    linarith
  have hnat : p ^ r1 * q ^ s1 = p ^ r2 * q ^ s2 := by exact_mod_cast hmul
  have hfac := congrArg (fun n => n.factorization p) hnat
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization_pow hp, Nat.Prime.factorization_pow hp,
      Nat.Prime.factorization_pow hq, Nat.Prime.factorization_pow hq,
      Finsupp.single_eq_same, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hpq, Finsupp.single_eq_of_ne hpq,
      add_zero, add_zero] at hfac
  have hfacq := congrArg (fun n => n.factorization q) hnat
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization_pow hp, Nat.Prime.factorization_pow hp,
      Nat.Prime.factorization_pow hq, Nat.Prime.factorization_pow hq,
      Finsupp.single_eq_same, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hpq.symm, Finsupp.single_eq_of_ne hpq.symm,
      zero_add, zero_add] at hfacq
  omega

-- 3. Shift automorphism on ℚ[X] and ℚ[X][Y]
noncomputable def shiftX (a : ℚ) : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C a)

lemma shiftX_apply (a : ℚ) (f : Polynomial ℚ) :
    shiftX a f = Polynomial.eval₂ Polynomial.C (Polynomial.X + Polynomial.C a) f := rfl

lemma shiftX_eval (a x : ℚ) (f : Polynomial ℚ) :
    (shiftX a f).eval x = f.eval (x + a) := by
  induction f using Polynomial.induction_on' with
  | add f1 f2 ih1 ih2 => simp only [map_add, eval_add, ih1, ih2]
  | monomial n c => rw [shiftX_apply, Polynomial.eval₂_monomial]; simp

lemma shiftX_comp (a b : ℚ) (f : Polynomial ℚ) :
    shiftX a (shiftX b f) = shiftX (a + b) f := by
  apply Polynomial.funext
  intro x
  rw [shiftX_eval, shiftX_eval, shiftX_eval]; ring_nf

lemma shiftX_zero (f : Polynomial ℚ) : shiftX 0 f = f := by
  apply Polynomial.funext
  intro x
  rw [shiftX_eval, add_zero]

lemma shiftX_natDegree (a : ℚ) (f : Polynomial ℚ) : (shiftX a f).natDegree = f.natDegree := by
  have hle : ∀ b (g : Polynomial ℚ), (shiftX b g).natDegree ≤ g.natDegree := by
    intro b g
    rw [shiftX_apply, Polynomial.eval₂_eq_sum_range]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (g.coeff i)) (q := (Polynomial.X + Polynomial.C b) ^ i)
    have h2 : ((Polynomial.X + Polynomial.C b : Polynomial ℚ) ^ i).natDegree ≤ i := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    have h3 : (Polynomial.C (g.coeff i)).natDegree = 0 := Polynomial.natDegree_C _
    have hi_le : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    omega
  apply le_antisymm (hle a f)
  have hback := hle (-a) (shiftX a f)
  rw [shiftX_comp, neg_add_cancel, shiftX_zero] at hback
  exact hback

lemma shiftX_leadingCoeff (a : ℚ) (f : Polynomial ℚ) :
    (shiftX a f).leadingCoeff = f.leadingCoeff := by
  by_cases hf : f = 0
  · subst hf; simp
  have hdeg : (shiftX a f).natDegree = f.natDegree := shiftX_natDegree a f
  unfold Polynomial.leadingCoeff
  rw [hdeg]
  have hmon : ∀ k : ℕ, ((Polynomial.X + Polynomial.C a : Polynomial ℚ) ^ k).coeff k = 1 := by
    intro k
    have hpow : ((Polynomial.X + Polynomial.C a : Polynomial ℚ) ^ k).Monic := (Polynomial.monic_X_add_C a).pow k
    have hd : ((Polynomial.X + Polynomial.C a : Polynomial ℚ) ^ k).natDegree = k := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    simpa [Polynomial.leadingCoeff, hd] using hpow.leadingCoeff
  have hlt : ∀ i k : ℕ, i < k → ((Polynomial.X + Polynomial.C a : Polynomial ℚ) ^ i).coeff k = 0 := by
    intro i k hik
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    exact hik
  rw [shiftX_apply, Polynomial.eval₂_eq_sum_range, Polynomial.finset_sum_coeff,
      Finset.sum_eq_single f.natDegree]
  · rw [Polynomial.coeff_C_mul, hmon, mul_one]
  · intro i hi hne
    rw [Polynomial.coeff_C_mul, hlt i f.natDegree (by have := Finset.mem_range.mp hi; omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

noncomputable def shiftPoly (a c : ℚ) : Polynomial (Polynomial ℚ) →+* Polynomial (Polynomial ℚ) :=
  Polynomial.eval₂RingHom (Polynomial.C.comp (shiftX a)) (Polynomial.C (Polynomial.C c) * Polynomial.X)

lemma shiftPoly_apply (a c : ℚ) (P : Polynomial (Polynomial ℚ)) :
    shiftPoly a c P = Polynomial.eval₂ (Polynomial.C.comp (shiftX a)) (Polynomial.C (Polynomial.C c) * Polynomial.X) P := rfl

lemma shiftPoly_coeff (a c : ℚ) (P : Polynomial (Polynomial ℚ)) (j : ℕ) :
    (shiftPoly a c P).coeff j = Polynomial.C (c ^ j) * shiftX a (P.coeff j) := by
  induction P using Polynomial.induction_on' with
  | add P1 P2 ih1 ih2 =>
    simp only [map_add, coeff_add, ih1, ih2, mul_add]
  | monomial n f =>
    rw [shiftPoly_apply, Polynomial.eval₂_monomial, RingHom.comp_apply, mul_pow,
        ← Polynomial.C_pow, ← map_pow, ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : n = j
    · subst h; simp [mul_comm]
    · simp [h, Ne.symm h]

lemma shiftPoly_eval (a c x y : ℚ) (P : Polynomial (Polynomial ℚ)) :
    (shiftPoly a c P).eval₂ (Polynomial.evalRingHom x) y = P.eval₂ (Polynomial.evalRingHom (x + a)) (c * y) := by
  induction P using Polynomial.induction_on' with
  | add P1 P2 ih1 ih2 =>
    simp only [map_add, Polynomial.eval₂_add, ih1, ih2]
  | monomial n f =>
    rw [shiftPoly_apply, Polynomial.eval₂_monomial, RingHom.comp_apply, mul_pow,
        ← Polynomial.C_pow, ← map_pow, ← mul_assoc, ← map_mul,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_monomial, Polynomial.coe_evalRingHom, Polynomial.coe_evalRingHom,
        Polynomial.eval_mul, shiftX_eval, Polynomial.eval_C, mul_pow]
    ring

lemma shiftPoly_comp (a1 c1 a2 c2 : ℚ) (P : Polynomial (Polynomial ℚ)) :
    shiftPoly a1 c1 (shiftPoly a2 c2 P) = shiftPoly (a1 + a2) (c1 * c2) P := by
  ext j
  rw [shiftPoly_coeff, shiftPoly_coeff, shiftPoly_coeff, map_mul]
  have hC : shiftX a1 (Polynomial.C (c2 ^ j)) = Polynomial.C (c2 ^ j) := by
    rw [shiftX_apply, Polynomial.eval₂_C]
  rw [hC, shiftX_comp, ← mul_assoc, ← Polynomial.C_mul, mul_pow]

lemma shiftPoly_id (P : Polynomial (Polynomial ℚ)) : shiftPoly 0 1 P = P := by
  ext j
  rw [shiftPoly_coeff, one_pow, map_one, one_mul, shiftX_zero]

noncomputable def shiftPolyEquiv (a c : ℚ) (hc : c ≠ 0) :
    Polynomial (Polynomial ℚ) ≃+* Polynomial (Polynomial ℚ) where
  toFun := shiftPoly a c
  invFun := shiftPoly (-a) c⁻¹
  left_inv P := by rw [shiftPoly_comp, neg_add_cancel, inv_mul_cancel₀ hc, shiftPoly_id]
  right_inv P := by rw [shiftPoly_comp, add_neg_cancel, mul_inv_cancel₀ hc, shiftPoly_id]
  map_mul' := (shiftPoly a c).map_mul
  map_add' := (shiftPoly a c).map_add

lemma shiftPoly_natDegree {a c : ℚ} (hc : c ≠ 0) (P : Polynomial (Polynomial ℚ)) :
    (shiftPoly a c P).natDegree = P.natDegree := by
  by_cases hP : P = 0
  · subst hP; simp
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [shiftPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero, mul_zero]
  · rw [shiftPoly_coeff]
    have hc0 : Polynomial.C (c ^ P.natDegree) ≠ (0 : Polynomial ℚ) := by
      rw [ne_eq, Polynomial.C_eq_zero]; exact pow_ne_zero _ hc
    have hf0 : shiftX a (P.coeff P.natDegree) ≠ 0 := by
      intro h0
      have hlc := shiftX_leadingCoeff a (P.coeff P.natDegree)
      rw [h0, Polynomial.leadingCoeff_zero] at hlc
      exact (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)) hlc.symm
    exact mul_ne_zero hc0 hf0

-- 4. Trivial stabilizer
lemma shiftPoly_associated_eq_one {a c : ℚ} (hc : 0 < c) {F : Polynomial (Polynomial ℚ)}
    (hdeg : 1 ≤ F.natDegree) (h0 : F.coeff 0 ≠ 0)
    (hass : Associated (shiftPoly a c F) F) : c = 1 := by
  obtain ⟨u, hu⟩ := hass
  have hu_eq : ∃ q : ℚ, q ≠ 0 ∧ (u : Polynomial (Polynomial ℚ)) = Polynomial.C (Polynomial.C q) := by
    have hmul : (u : Polynomial (Polynomial ℚ)) * ((u⁻¹ : Units (Polynomial (Polynomial ℚ))) : Polynomial (Polynomial ℚ)) = 1 :=
      u.mul_inv
    have hdeg_u : ((u : Polynomial (Polynomial ℚ))).natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hmul
      rw [Polynomial.natDegree_mul u.ne_zero u⁻¹.ne_zero, Polynomial.natDegree_one] at hd
      omega
    have hcu : (u : Polynomial (Polynomial ℚ)) = Polynomial.C ((u : Polynomial (Polynomial ℚ)).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg_u
    set f0 := (u : Polynomial (Polynomial ℚ)).coeff 0
    have hmul0 : f0 * ((u⁻¹ : Units (Polynomial (Polynomial ℚ))) : Polynomial (Polynomial ℚ)).coeff 0 = 1 := by
      have h1 := congrArg (fun P => P.coeff 0) hmul
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_one_zero] at h1
      exact h1
    have hf0_ne : f0 ≠ 0 := fun h => by simp [h] at hmul0
    have hf0_inv_ne : ((u⁻¹ : Units (Polynomial (Polynomial ℚ))) : Polynomial (Polynomial ℚ)).coeff 0 ≠ 0 :=
      fun h => by simp [h] at hmul0
    have hdeg_f0 : f0.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hmul0
      rw [Polynomial.natDegree_mul hf0_ne hf0_inv_ne, Polynomial.natDegree_one] at hd
      omega
    have hf0_eq : f0 = Polynomial.C (f0.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_f0
    refine ⟨f0.coeff 0, fun hq0 => hf0_ne (by rw [hf0_eq, hq0, map_zero]), ?_⟩
    rw [hcu]; exact congrArg Polynomial.C hf0_eq
  obtain ⟨q, hq0, hqu⟩ := hu_eq
  have hc0 := congrArg (fun P => P.coeff 0) hu
  rw [hqu, Polynomial.coeff_mul_C, shiftPoly_coeff, pow_zero, map_one, one_mul] at hc0
  have hlc0 := congrArg Polynomial.leadingCoeff hc0
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, shiftX_leadingCoeff] at hlc0
  have hq1 : q = 1 := by
    have hne : (F.coeff 0).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
    exact mul_left_cancel₀ hne (by linarith)
  subst hq1
  set d := F.natDegree with hd_def
  have hcd := congrArg (fun P => P.coeff d) hu
  rw [hqu, map_one, map_one, mul_one, shiftPoly_coeff] at hcd
  have hlcd := congrArg Polynomial.leadingCoeff hcd
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, shiftX_leadingCoeff] at hlcd
  have hFd_ne : (F.coeff d).leadingCoeff ≠ 0 := by
    apply Polynomial.leadingCoeff_ne_zero.mpr
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun hF0 => by rw [hF0, Polynomial.natDegree_zero] at hd_def; omega)
  have hcd1 : c ^ d = 1 := mul_right_cancel₀ hFd_ne (by linarith)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : c ^ d < 1 := pow_lt_one₀ (le_of_lt hc) hlt (by omega)
    linarith
  · have : 1 < c ^ d := one_lt_pow₀ hgt (by omega)
    linarith

-- 5. Sylvester matrix
def sylvMat {R : Type*} [CommRing R] (d : ℕ) (B1 B2 : Polynomial R) :
    Matrix (Fin (d + d)) (Fin (d + d)) R :=
  fun i j =>
    if _hi : i.1 < d then
      if i.1 ≤ j.1 then B1.coeff (j.1 - i.1) else 0
    else
      if i.1 - d ≤ j.1 then B2.coeff (j.1 - (i.1 - d)) else 0

lemma sylvMat_det_eval_eq_zero {d : ℕ} (hd : 1 ≤ d) {B1 B2 : Polynomial (Polynomial ℚ)}
    (hdeg1 : B1.natDegree ≤ d) (hdeg2 : B2.natDegree ≤ d)
    {x y : ℚ} (h1 : B1.eval₂ (Polynomial.evalRingHom x) y = 0) (h2 : B2.eval₂ (Polynomial.evalRingHom x) y = 0) :
    (sylvMat d B1 B2).det.eval x = 0 := by
  set M := (Polynomial.evalRingHom x).mapMatrix (sylvMat d B1 B2)
  have hdet : M.det = (sylvMat d B1 B2).det.eval x := by
    rw [← RingHom.map_det (Polynomial.evalRingHom x)]; rfl
  rw [← hdet]
  set v : Fin (d + d) → ℚ := fun j => y ^ j.1
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    simp [v] at this
  have hMv : M.mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, RingHom.mapMatrix_apply,
      Matrix.map_apply, Polynomial.coe_evalRingHom, sylvMat, v]
    have hrow_aux : ∀ (B : Polynomial (Polynomial ℚ)) (k0 : ℕ),
        B.natDegree ≤ d → k0 < d → B.eval₂ (Polynomial.evalRingHom x) y = 0 →
        ∑ j : Fin (d + d), (if k0 ≤ j.1 then B.coeff (j.1 - k0) else 0).eval x * y ^ j.1 = 0 := by
      intro B k0 hdeg hk0 hB0
      have hif : ∀ j : Fin (d + d), (if k0 ≤ j.1 then B.coeff (j.1 - k0) else 0).eval x * y ^ j.1 =
          if k0 ≤ j.1 then (B.coeff (j.1 - k0)).eval x * y ^ j.1 else 0 := by
        intro j; split_ifs <;> simp
      simp_rw [hif]
      rw [← Finset.sum_filter]
      have hstep : y ^ k0 * ∑ k ∈ Finset.range (d + 1), (B.coeff k).eval x * y ^ k =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (d + d) => k0 ≤ j.1), (B.coeff (j.1 - k0)).eval x * y ^ j.1 := by
        rw [Finset.mul_sum]
        trans ∑ j ∈ Finset.univ.filter (fun j : Fin (d + d) => k0 ≤ j.1 ∧ j.1 ≤ k0 + d),
            (B.coeff (j.1 - k0)).eval x * y ^ j.1
        · apply Finset.sum_nbij' (fun k => ⟨min (k0 + k) (d + d - 1), by omega⟩) (fun j => j.1 - k0)
          · intro k hk; rw [Finset.mem_range] at hk; simp; omega
          · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
          · intro k hk; rw [Finset.mem_range] at hk; dsimp; omega
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            apply Fin.ext; dsimp; omega
          · intro k hk; rw [Finset.mem_range] at hk
            have hmin : min (k0 + k) (d + d - 1) = k0 + k := by omega
            simp only [hmin, Nat.add_sub_cancel_left, pow_add]; ring
        · apply Finset.sum_subset
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
          · intro j hj hnj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hnj
            have hgt : B.natDegree < j.1 - k0 := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.eval_zero, zero_mul]
      rw [← hstep]
      have heval_eq : ∑ k ∈ Finset.range (d + 1), (B.coeff k).eval x * y ^ k =
          B.eval₂ (Polynomial.evalRingHom x) y := by
        rw [Polynomial.eval₂_eq_sum_range]
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro k hk hnk
        rw [Finset.mem_range] at hk hnk
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
      rw [heval_eq, hB0, mul_zero]
    by_cases hi : i.1 < d
    · simp only [dif_pos hi]; exact hrow_aux B1 i.1 hdeg1 hi h1
    · simp only [dif_neg hi]; exact hrow_aux B2 (i.1 - d) hdeg2 (by omega) h2
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hMv⟩

lemma sylvMat_det_natDegree_le {d K0 : ℕ} {B1 B2 : Polynomial (Polynomial ℚ)}
    (hK1 : ∀ j, (B1.coeff j).natDegree ≤ K0) (hK2 : ∀ j, (B2.coeff j).natDegree ≤ K0) :
    (sylvMat d B1 B2).det.natDegree ≤ (d + d) * K0 := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have h1 : (((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (d + d), sylvMat d B1 B2 (σ i) i)).natDegree ≤
      (∏ i : Fin (d + d), sylvMat d B1 B2 (σ i) i).natDegree := by
    rw [zsmul_eq_mul]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have : ((Equiv.Perm.sign σ : ℤ) : Polynomial ℚ).natDegree = 0 := Polynomial.natDegree_intCast _
    omega
  refine le_trans h1 (le_trans (Polynomial.natDegree_prod_le _ _) ?_)
  calc ∑ i : Fin (d + d), (sylvMat d B1 B2 (σ i) i).natDegree
      ≤ ∑ _i : Fin (d + d), K0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold sylvMat
        split_ifs
        · exact hK1 _
        · simp
        · exact hK2 _
        · simp
    _ = (d + d) * K0 := by simp

lemma sylvMat_det_ne_zero {d : ℕ} (hd : 1 ≤ d) {B1 B2 : Polynomial (Polynomial ℚ)}
    (hdeg1 : B1.natDegree = d) (hdeg2 : B2.natDegree = d)
    (hcop : IsCoprime (B1.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)))
                      (B2.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)))) :
    (sylvMat d B1 B2).det ≠ 0 := by
  set φ : Polynomial ℚ →+* RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have hφ_inj : Function.Injective φ := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
  intro hzero
  set M := φ.mapMatrix (sylvMat d B1 B2)
  have hMdet : M.det = 0 := by
    rw [← RingHom.map_det φ, hzero, map_zero]
  have hMT_det : (Matrix.transpose M).det = 0 := by rw [Matrix.det_transpose]; exact hMdet
  obtain ⟨w, hw_ne, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMT_det
  set U : Polynomial (RatFunc ℚ) := ∑ i : Fin d, Polynomial.monomial i.1 (w ⟨i.1, by omega⟩)
  set V : Polynomial (RatFunc ℚ) := ∑ i : Fin d, Polynomial.monomial i.1 (w ⟨d + i.1, by omega⟩)
  have hU_deg : U.natDegree < d := by
    have hle : U.natDegree ≤ d - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _; exact le_trans (Polynomial.natDegree_monomial_le _) (by omega)
    omega
  have hV_deg : V.natDegree < d := by
    have hle : V.natDegree ≤ d - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i _; exact le_trans (Polynomial.natDegree_monomial_le _) (by omega)
    omega
  have hUV_ne : U ≠ 0 ∨ V ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hw_ne
    ext k
    by_cases hk : k.1 < d
    · have hcoeff := congrArg (fun P => P.coeff k.1) hboth.1
      simp only [U, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single ⟨k.1, hk⟩] at hcoeff
      · simpa using hcoeff
      · intro i _ hne; rw [if_neg (by intro heq; exact hne (Fin.ext heq))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hcoeff := congrArg (fun P => P.coeff (k.1 - d)) hboth.2
      simp only [V, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hcoeff
      rw [Finset.sum_eq_single ⟨k.1 - d, by omega⟩] at hcoeff
      · have heq : d + (k.1 - d) = k.1 := by omega
        simpa [heq] using hcoeff
      · intro i _ hne; rw [if_neg (by intro heq; exact hne (Fin.ext heq))]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hB1_deg : (B1.map φ).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective hφ_inj, hdeg1]
  have hB2_deg : (B2.map φ).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective hφ_inj, hdeg2]
  have hcomb : U * B1.map φ + V * B2.map φ = 0 := by
    ext j
    rw [Polynomial.coeff_add, Polynomial.coeff_zero]
    by_cases hj : j < d + d
    · have hrow := congrFun hMw ⟨j, hj⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, RingHom.mapMatrix_apply,
        Matrix.map_apply, Pi.zero_apply, sylvMat] at hrow
      have hsplit : ∑ i : Fin (d + d), φ (if _hi : i.1 < d then (if i.1 ≤ j then B1.coeff (j - i.1) else 0)
            else if i.1 - d ≤ j then B2.coeff (j - (i.1 - d)) else 0) * w i =
          (∑ i : Fin d, w ⟨i.1, by omega⟩ * (if i.1 ≤ j then φ (B1.coeff (j - i.1)) else 0)) +
          (∑ i : Fin d, w ⟨d + i.1, by omega⟩ * (if i.1 ≤ j then φ (B2.coeff (j - i.1)) else 0)) := by
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hcast : Fin.castAdd d i = ⟨i.1, by omega⟩ := Fin.ext rfl
          simp only [Fin.val_castAdd, dif_pos i.2, hcast]; split_ifs <;> simp [mul_comm]
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hnat : Fin.natAdd d i = ⟨d + i.1, by omega⟩ := Fin.ext rfl
          simp only [Fin.val_natAdd, show ¬ (d + i.1 < d) by omega, dite_false, Nat.add_sub_cancel_left, hnat]
          split_ifs <;> simp [mul_comm]
      have hmul_aux : ∀ (B : Polynomial (Polynomial ℚ)) (W : Fin d → RatFunc ℚ),
          ((∑ i : Fin d, Polynomial.monomial i.1 (W i)) * B.map φ).coeff j =
          ∑ i : Fin d, W i * (if i.1 ≤ j then φ (B.coeff (j - i.1)) else 0) := by
        intro B W
        rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        split_ifs with h
        · rw [Polynomial.coeff_map]
        · ring
      rw [hmul_aux B1 (fun i => w ⟨i.1, by omega⟩), hmul_aux B2 (fun i => w ⟨d + i.1, by omega⟩),
          ← hsplit, hrow]
    · have h1 : (U * B1.map φ).coeff j = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
        rw [hB1_deg]; omega
      have h2 : (V * B2.map φ).coeff j = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
        rw [hB2_deg]; omega
      rw [h1, h2, add_zero]
  have hB1_dvd : B1.map φ ∣ V := hcop.dvd_of_dvd_mul_right ⟨-U, by linear_combination hcomb⟩
  have hB2_dvd : B2.map φ ∣ U := hcop.symm.dvd_of_dvd_mul_right ⟨-V, by linear_combination hcomb⟩
  rcases hUV_ne with hUne | hVne
  · have hle := Polynomial.natDegree_le_of_dvd hB2_dvd hUne; omega
  · have hle := Polynomial.natDegree_le_of_dvd hB1_dvd hVne; omega

-- 6. Bivariate Zero Estimate!
-- Factor out powers of Y: any P ≠ 0 writes P = X^e * P1 with P1.coeff 0 ≠ 0!
lemma factor_out_Y (P : Polynomial (Polynomial ℚ)) (hP : P ≠ 0) :
    ∃ (e : ℕ) (P1 : Polynomial (Polynomial ℚ)), P = Polynomial.X ^ e * P1 ∧ P1.coeff 0 ≠ 0 ∧
      P1.natDegree ≤ P.natDegree ∧ ∀ j, (P1.coeff j).natDegree ≤ (P.coeff (e + j)).natDegree := by
  induction hn : P.natDegree using Nat.strongRecOn generalizing P with
  | ind d ih =>
    by_cases h0 : P.coeff 0 = 0
    · obtain ⟨Q, hQ⟩ : Polynomial.X ∣ P := Polynomial.X_dvd_iff.mpr h0
      have hQ0 : Q ≠ 0 := fun h => hP (by rw [hQ, h, mul_zero])
      have hQdeg : Q.natDegree + 1 = P.natDegree := by
        rw [hQ, Polynomial.natDegree_X_mul hQ0]
      obtain ⟨e, P1, hP1, hP1_0, hP1_deg, hP1_c⟩ := ih Q.natDegree (by omega) Q hQ0 rfl
      refine ⟨e + 1, P1, ?_, hP1_0, by omega, ?_⟩
      · rw [hQ, hP1, pow_succ']; ring
      · intro j
        have h1 : P.coeff (e + 1 + j) = Q.coeff (e + j) := by
          rw [hQ, show e + 1 + j = (e + j) + 1 by omega, Polynomial.coeff_X_mul]
        rw [h1]; exact hP1_c j
    · exact ⟨0, P, by simp, h0, le_of_eq hn, fun j => by simp⟩

lemma irred_factor_deg_ge_one {B F : Polynomial (Polynomial ℚ)} (hprim : B.IsPrimitive)
    (hF_irred : Irreducible F) (hFB : F ∣ B) : 1 ≤ F.natDegree := by
  by_contra hlt
  have hdeg0 : F.natDegree = 0 := by omega
  have hFc : F = Polynomial.C (F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  obtain ⟨Q, hQ⟩ := hFB
  have hdiv_cont : F.coeff 0 ∣ B.content := Polynomial.dvd_content_iff_C_dvd.mpr (hFc ▸ ⟨Q, hQ⟩)
  rw [Polynomial.isPrimitive_iff_content_eq_one.mp hprim] at hdiv_cont
  have hu : IsUnit (F.coeff 0) := isUnit_of_dvd_one hdiv_cont
  exact hF_irred.not_isUnit (hFc ▸ hu.map Polynomial.C)

lemma exists_common_irred_of_not_coprime {B1 B2 : Polynomial (Polynomial ℚ)}
    (hprim1 : B1.IsPrimitive) (_hprim2 : B2.IsPrimitive)
    (hnot : ¬ IsCoprime (B1.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)))
                        (B2.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)))) :
    ∃ F : Polynomial (Polynomial ℚ), Irreducible F ∧ F ∣ B1 ∧ F ∣ B2 := by
  classical
  set φ : Polynomial ℚ →+* RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have hφ_inj : Function.Injective φ := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
  have hφ_ne : ∀ x : Polynomial ℚ, x ≠ 0 → φ x ≠ 0 := fun x hx h0 => hx (hφ_inj (by rw [h0, map_zero]))
  set g := EuclideanDomain.gcd (B1.map φ) (B2.map φ)
  have hg1 : g ∣ B1.map φ := EuclideanDomain.gcd_dvd_left _ _
  have hg2 : g ∣ B2.map φ := EuclideanDomain.gcd_dvd_right _ _
  have hg_nu : ¬ IsUnit g := by
    intro hu
    apply hnot
    have hbez : g = B1.map φ * EuclideanDomain.gcdA (B1.map φ) (B2.map φ) +
        B2.map φ * EuclideanDomain.gcdB (B1.map φ) (B2.map φ) :=
      EuclideanDomain.gcd_eq_gcd_ab (B1.map φ) (B2.map φ)
    obtain ⟨u, hu'⟩ := hu
    refine ⟨EuclideanDomain.gcdA (B1.map φ) (B2.map φ) * (u⁻¹ : Units _),
            EuclideanDomain.gcdB (B1.map φ) (B2.map φ) * (u⁻¹ : Units _), ?_⟩
    have h1 : (B1.map φ * EuclideanDomain.gcdA (B1.map φ) (B2.map φ) +
               B2.map φ * EuclideanDomain.gcdB (B1.map φ) (B2.map φ)) * (u⁻¹ : Units _) = 1 := by
      rw [← hbez, ← hu']; exact u.mul_inv
    linear_combination h1
  have hg0 : g ≠ 0 := by
    intro h0
    have hB10 : B1.map φ = 0 := zero_dvd_iff.mp (h0 ▸ hg1)
    have hB1 : B1 = 0 := Polynomial.map_injective φ hφ_inj (by simpa using hB10)
    exact hprim1.ne_zero hB1
  obtain ⟨d, hd0, g0, hg0_eq⟩ : ∃ (d : Polynomial ℚ), d ≠ 0 ∧ ∃ (g0 : Polynomial (Polynomial ℚ)),
      g0.map φ = Polynomial.C (φ d) * g := by
    have hcoeff : ∀ i ∈ Finset.range (g.natDegree + 1),
        ∃ (a b : Polynomial ℚ), b ≠ 0 ∧ g.coeff i = φ a / φ b := by
      intro i _
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℚ)) (g.coeff i)
      refine ⟨a, b.1, nonZeroDivisors.ne_zero b.2, ?_⟩
      rw [eq_div_iff (hφ_ne b.1 (nonZeroDivisors.ne_zero b.2))]
      simpa [φ] using hab
    choose a b hb_ne hab using hcoeff
    set D : Polynomial ℚ := ∏ i ∈ (Finset.range (g.natDegree + 1)).attach, b i.1 i.2
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb_ne i.1 i.2
    set g0 : Polynomial (Polynomial ℚ) :=
      ∑ i ∈ (Finset.range (g.natDegree + 1)).attach,
        Polynomial.monomial i.1 (a i.1 i.2 * ∏ j ∈ (Finset.range (g.natDegree + 1)).attach.erase i, b j.1 j.2)
    refine ⟨D, hD_ne, g0, ?_⟩
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hk : k < g.natDegree + 1
    · set ik : {x // x ∈ Finset.range (g.natDegree + 1)} := ⟨k, Finset.mem_range.mpr hk⟩
      simp only [g0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single ik]
      · rw [if_pos rfl, map_mul, map_prod, hab k (Finset.mem_range.mpr hk)]
        have hD_split : D = b k (Finset.mem_range.mpr hk) *
            ∏ j ∈ (Finset.range (g.natDegree + 1)).attach.erase ik, b j.1 j.2 :=
          (Finset.mul_prod_erase _ (fun j : {x // x ∈ Finset.range (g.natDegree + 1)} => b j.1 j.2)
            (Finset.mem_attach _ _)).symm
        rw [hD_split, map_mul, map_prod]
        have hbk_ne := hφ_ne _ (hb_ne k (Finset.mem_range.mpr hk))
        simp only [ik]
        field_simp
      · intro i _ hne
        rw [if_neg (by intro h; exact hne (Subtype.ext h))]
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · have hg_k : g.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hg_k, mul_zero]
      simp only [g0, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_zero, map_zero]
      intro i _; rw [if_neg (by have := Finset.mem_range.mp i.2; omega)]
  set h := g0.primPart
  have hg0_ne : g0 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hg0_eq
    have hd_ne : Polynomial.C (φ d) ≠ 0 := Polynomial.C_ne_zero.mpr (hφ_ne d hd0)
    exact mul_ne_zero hd_ne hg0 hg0_eq.symm
  have hh_prim : h.IsPrimitive := Polynomial.isPrimitive_primPart g0
  have hh_deg : 1 ≤ h.natDegree := by
    have hg_deg : 1 ≤ g.natDegree := by
      by_contra hlt
      have h0 : g.natDegree = 0 := by omega
      have hgc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : g.coeff 0 ≠ 0 := fun hc => hg0 (by rw [hgc, hc, map_zero])
      exact hg_nu (hgc ▸ (IsUnit.mk0 _ hc0).map Polynomial.C)
    have hdeg_g0 : g0.natDegree = g.natDegree := by
      have h1 : (g0.map φ).natDegree = g0.natDegree := Polynomial.natDegree_map_eq_of_injective hφ_inj g0
      rw [← h1, hg0_eq, Polynomial.natDegree_C_mul (hφ_ne d hd0)]
    have hdeg_h : h.natDegree = g0.natDegree := Polynomial.natDegree_primPart g0
    omega
  have hh_map : Polynomial.C (φ g0.content) * h.map φ = Polynomial.C (φ d) * g := by
    rw [← hg0_eq, ← Polynomial.map_C, ← Polynomial.map_mul, ← Polynomial.eq_C_content_mul_primPart g0]
  have h_dvd_g : h.map φ ∣ g := by
    have hd_ne := hφ_ne d hd0
    refine ⟨Polynomial.C ((φ d)⁻¹ * φ g0.content), ?_⟩
    have h1 : Polynomial.C (φ d) * g = Polynomial.C (φ d) * (h.map φ * Polynomial.C ((φ d)⁻¹ * φ g0.content)) := by
      rw [← hh_map]
      calc Polynomial.C (φ g0.content) * h.map φ
          = Polynomial.C (φ d * ((φ d)⁻¹ * φ g0.content)) * h.map φ := by
            rw [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
        _ = Polynomial.C (φ d) * Polynomial.C ((φ d)⁻¹ * φ g0.content) * h.map φ := by rw [Polynomial.C_mul]
        _ = Polynomial.C (φ d) * (h.map φ * Polynomial.C ((φ d)⁻¹ * φ g0.content)) := by ring
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hd_ne) h1
  have hh_dvd1 : h ∣ B1 :=
    (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (RatFunc ℚ) hh_prim).mpr (dvd_trans h_dvd_g hg1)
  have hh_dvd2 : h ∣ B2 :=
    (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (RatFunc ℚ) hh_prim).mpr (dvd_trans h_dvd_g hg2)
  have hh_nu : ¬ IsUnit h := fun hu => by
    obtain ⟨u, hu'⟩ := hu
    have hmul : (u : Polynomial (Polynomial ℚ)) * ((u⁻¹ : Units _) : Polynomial (Polynomial ℚ)) = 1 := u.mul_inv
    have hd := congrArg Polynomial.natDegree hmul
    rw [Polynomial.natDegree_mul u.ne_zero u⁻¹.ne_zero, Polynomial.natDegree_one, hu'] at hd
    omega
  obtain ⟨F, hF_irred, hFh⟩ := WfDvdMonoid.exists_irreducible_factor hh_nu hh_prim.ne_zero
  exact ⟨F, hF_irred, dvd_trans hFh hh_dvd1, dvd_trans hFh hh_dvd2⟩

-- 6. THE BIVARIATE ZERO ESTIMATE!
theorem bivariate_zero_estimate {p q b1 b2 K M Rh Sh R1 S1 R2 S2 : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop : Nat.Coprime b1 b2)
    (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hRS : 2 * Rh + 1 ≤ b1 ∨ 2 * Sh + 1 ≤ b2)
    (hR12 : R1 + R2 ≤ 2 * Rh + 2) (hS12 : S1 + S2 ≤ 2 * Sh + 2)
    (hRS1 : (M - 1) ^ 2 < R1 * S1)
    (hRS2 : 2 * (K - 1) * M < R2 * S2)
    (P : Polynomial (Polynomial ℚ)) (hP0 : P ≠ 0)
    (hPdegY : P.natDegree < M)
    (hPdegX : ∀ j, (P.coeff j).natDegree < K)
    (hzero : ∀ r s : ℤ, |r| ≤ Rh → |s| ≤ Sh →
      P.eval₂ (Polynomial.evalRingHom ((b2 : ℚ) * r + (b1 : ℚ) * s)) ((p : ℚ) ^ r * (q : ℚ) ^ s) = 0) :
    False := by
  classical
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
  obtain ⟨e, P1, hP1_eq, hP1_0, hP1_deg, hP1_cdeg⟩ := factor_out_Y P hP0
  have hP1_ne : P1 ≠ 0 := fun h => hP0 (by rw [hP1_eq, h, mul_zero])
  have hP1_zero : ∀ r s : ℤ, |r| ≤ Rh → |s| ≤ Sh →
      P1.eval₂ (Polynomial.evalRingHom ((b2 : ℚ) * r + (b1 : ℚ) * s)) ((p : ℚ) ^ r * (q : ℚ) ^ s) = 0 := by
    intro r s hr hs
    have hz := hzero r s hr hs
    rw [hP1_eq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hz
    have hy_ne : ((p : ℚ) ^ r * (q : ℚ) ^ s) ^ e ≠ 0 :=
      pow_ne_zero e (mul_ne_zero (zpow_ne_zero r (ne_of_gt hp_pos)) (zpow_ne_zero s (ne_of_gt hq_pos)))
    exact (mul_eq_zero.mp hz).resolve_left hy_ne
  set A : Polynomial ℚ := P1.content
  set B : Polynomial (Polynomial ℚ) := P1.primPart
  have hAB : P1 = Polynomial.C A * B := Polynomial.eq_C_content_mul_primPart P1
  have hA_ne : A ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hP1_ne
  have hB_prim : B.IsPrimitive := Polynomial.isPrimitive_primPart P1
  have hB_ne : B ≠ 0 := hB_prim.ne_zero
  have hB_deg : B.natDegree = P1.natDegree := Polynomial.natDegree_primPart P1
  have hB_0 : B.coeff 0 ≠ 0 := fun h0 => hP1_0 (by rw [hAB, Polynomial.coeff_C_mul, h0, mul_zero])
  have hA_deg : A.natDegree ≤ K - 1 := by
    have hdvd : A ∣ P1.coeff 0 := P1.content_dvd_coeff 0
    have hle := Polynomial.natDegree_le_of_dvd hdvd hP1_0
    have hlt := lt_of_le_of_lt (hP1_cdeg 0) (hPdegX (e + 0))
    omega
  have hB_cdeg : ∀ j, (B.coeff j).natDegree ≤ K - 1 := by
    intro j
    by_cases hj : B.coeff j = 0
    · rw [hj, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have heq : P1.coeff j = A * B.coeff j := by rw [hAB, Polynomial.coeff_C_mul]
      have hdeg_mul : (P1.coeff j).natDegree = A.natDegree + (B.coeff j).natDegree := by
        rw [heq, Polynomial.natDegree_mul hA_ne hj]
      have hlt := lt_of_le_of_lt (hP1_cdeg j) (hPdegX (e + j))
      omega
  have hAB_zero : ∀ r s : ℤ, |r| ≤ Rh → |s| ≤ Sh →
      A.eval ((b2 : ℚ) * r + (b1 : ℚ) * s) = 0 ∨
      B.eval₂ (Polynomial.evalRingHom ((b2 : ℚ) * r + (b1 : ℚ) * s)) ((p : ℚ) ^ r * (q : ℚ) ^ s) = 0 := by
    intro r s hr hs
    have hz := hP1_zero r s hr hs
    rw [hAB, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.coe_evalRingHom] at hz
    exact mul_eq_zero.mp hz
  set G2 : Finset (ℤ × ℤ) :=
    (Finset.Ico (-(Rh : ℤ)) (-(Rh : ℤ) + R2)) ×ˢ (Finset.Ico (-(Sh : ℤ)) (-(Sh : ℤ) + S2))
  have hG2_card : G2.card = R2 * S2 := by
    simp only [G2, Finset.card_product, Int.card_Ico]
    have h1 : -(Rh : ℤ) + (R2 : ℤ) - -(Rh : ℤ) = (R2 : ℤ) := by ring
    have h2 : -(Sh : ℤ) + (S2 : ℤ) - -(Sh : ℤ) = (S2 : ℤ) := by ring
    rw [h1, h2]
    simp
  have hR1_pos : 1 ≤ R1 := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hRS1; omega)
  have hS1_pos : 1 ≤ S1 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hRS1; omega)
  have hG2_in : ∀ x ∈ G2, |x.1| ≤ Rh ∧ |x.2| ≤ Sh := by
    rintro ⟨r, s⟩ h
    simp only [G2, Finset.mem_product, Finset.mem_Ico] at h
    exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  have hcard_roots : ∀ (f : Polynomial ℚ) (r0 s0 : ℤ), f ≠ 0 →
      (G2.filter (fun x => f.eval ((b2 : ℚ) * (x.1 + r0) + (b1 : ℚ) * (x.2 + s0)) = 0)).card ≤ f.natDegree := by
    intro f r0 s0 hf0
    set F := G2.filter (fun x => f.eval ((b2 : ℚ) * (x.1 + r0) + (b1 : ℚ) * (x.2 + s0)) = 0)
    have hinj : Set.InjOn (fun x : ℤ × ℤ => (b2 : ℚ) * (x.1 + r0) + (b1 : ℚ) * (x.2 + s0)) F := by
      rintro ⟨r1, s1⟩ h1 ⟨r2, s2⟩ h2 heq
      dsimp at heq
      have h1in := hG2_in (r1, s1) (Finset.mem_filter.mp h1).1
      have h2in := hG2_in (r2, s2) (Finset.mem_filter.mp h2).1
      have heq_q : (b2 : ℚ) * r1 + (b1 : ℚ) * s1 = (b2 : ℚ) * r2 + (b1 : ℚ) * s2 := by linarith
      have heq_z : (b2 : ℤ) * r1 + (b1 : ℤ) * s1 = (b2 : ℤ) * r2 + (b1 : ℤ) * s2 := by exact_mod_cast heq_q
      obtain ⟨hr, hs⟩ := linear_comb_inj hcop hRS h1in.1 h2in.1 h1in.2 h2in.2 heq_z
      exact Prod.ext hr hs
    have hsub : F.image (fun x : ℤ × ℤ => (b2 : ℚ) * (x.1 + r0) + (b1 : ℚ) * (x.2 + s0)) ⊆ f.roots.toFinset := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
      exact (Finset.mem_filter.mp hx).2
    calc F.card = (F.image (fun x : ℤ × ℤ => (b2 : ℚ) * (x.1 + r0) + (b1 : ℚ) * (x.2 + s0))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
  by_cases hBdeg0 : B.natDegree = 0
  · have hBc : B = Polynomial.C (B.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hBdeg0
    have hB_u : IsUnit (B.coeff 0) := by
      have hc : B.content = 1 := Polynomial.isPrimitive_iff_content_eq_one.mp hB_prim
      have h1 : B.content = normalize (B.coeff 0) := by
        conv_lhs => rw [hBc]
        exact Polynomial.content_C
      rw [h1] at hc
      exact associated_one_iff_isUnit.mp (hc ▸ Associated.symm (normalize_associated _))
    have hB_eval_ne : ∀ x y : ℚ, B.eval₂ (Polynomial.evalRingHom x) y ≠ 0 := by
      intro x y
      rw [hBc, Polynomial.eval₂_C, Polynomial.coe_evalRingHom]
      exact (hB_u.map (Polynomial.evalRingHom x)).ne_zero
    have hG2_sub : G2 ⊆ G2.filter (fun x => A.eval ((b2 : ℚ) * (x.1 + 0) + (b1 : ℚ) * (x.2 + 0)) = 0) := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨hx, ?_⟩
      have hin := hG2_in x hx
      rcases hAB_zero x.1 x.2 hin.1 hin.2 with hA0 | hB0
      · simpa using hA0
      · exact absurd hB0 (hB_eval_ne _ _)
    have hle := le_trans (Finset.card_le_card hG2_sub) (hcard_roots A 0 0 hA_ne)
    rw [hG2_card] at hle
    have : 2 * (K - 1) * M ≥ K - 1 := by nlinarith
    omega
  have hBdeg1 : 1 ≤ B.natDegree := by omega
  set d := B.natDegree
  have hd_le : d ≤ M - 1 := by omega
  set facs := UniqueFactorizationMonoid.normalizedFactors B
  have hfacs_card : facs.card ≤ d := by
    have hprod_ass : Associated facs.prod B := UniqueFactorizationMonoid.prod_normalizedFactors hB_ne
    have hprod_deg : facs.prod.natDegree = d := by
      obtain ⟨u, hu⟩ := hprod_ass
      have hmul : (u : Polynomial (Polynomial ℚ)) * ((u⁻¹ : Units _) : Polynomial (Polynomial ℚ)) = 1 := u.mul_inv
      have hdu : (u : Polynomial (Polynomial ℚ)).natDegree = 0 := by
        have hd' := congrArg Polynomial.natDegree hmul
        rw [Polynomial.natDegree_mul u.ne_zero u⁻¹.ne_zero, Polynomial.natDegree_one] at hd'
        omega
      dsimp only [d]
      rw [← hu, Polynomial.natDegree_mul (fun h0 => hB_ne (by rw [← hu, h0, zero_mul])) u.ne_zero, hdu, add_zero]
    have hsum_deg : ∀ s : Multiset (Polynomial (Polynomial ℚ)),
        (∀ f ∈ s, f ≠ 0) → s.prod.natDegree = (s.map Polynomial.natDegree).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hne
        have ha : a ≠ 0 := hne a (Multiset.mem_cons_self _ _)
        have hs : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => hne 0 (Multiset.mem_cons_of_mem h0) rfl)
        rw [Multiset.prod_cons, Polynomial.natDegree_mul ha hs, Multiset.map_cons, Multiset.sum_cons,
            ih (fun f hf => hne f (Multiset.mem_cons_of_mem hf))]
    have hne : ∀ f ∈ facs, f ≠ 0 := fun f hf =>
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf).ne_zero
    have hge1 : ∀ f ∈ facs, 1 ≤ f.natDegree := fun f hf =>
      irred_factor_deg_ge_one hB_prim (UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf)
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hf)
    have hle_sum : facs.card ≤ (facs.map Polynomial.natDegree).sum := by
      suffices ∀ s : Multiset (Polynomial (Polynomial ℚ)),
          (∀ f ∈ s, 1 ≤ f.natDegree) → s.card ≤ (s.map Polynomial.natDegree).sum from this facs hge1
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        have ha1 := hs a (Multiset.mem_cons_self _ _)
        have ih' := ih (fun f hf => hs f (Multiset.mem_cons_of_mem hf))
        omega
    rw [← hprod_deg, hsum_deg facs hne]
    exact hle_sum
  set G1 : Finset (ℕ × ℕ) := (Finset.range R1) ×ˢ (Finset.range S1)
  have hG1_card : G1.card = R1 * S1 := by simp [G1]
  have hex_shift : ∃ x ∈ G1,
      IsCoprime (B.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)))
                ((shiftPoly ((b2 : ℚ) * x.1 + (b1 : ℚ) * x.2) ((p : ℚ) ^ x.1 * (q : ℚ) ^ x.2) B).map
                  (algebraMap (Polynomial ℚ) (RatFunc ℚ))) := by
    by_contra hall
    push Not at hall
    have hpair : ∀ x ∈ G1, ∃ f1 ∈ facs.toFinset, ∃ f2 ∈ facs.toFinset,
        Associated (shiftPoly ((b2 : ℚ) * x.1 + (b1 : ℚ) * x.2) ((p : ℚ) ^ x.1 * (q : ℚ) ^ x.2) f2) f1 := by
      intro x hx
      set a := (b2 : ℚ) * x.1 + (b1 : ℚ) * x.2
      set c := (p : ℚ) ^ x.1 * (q : ℚ) ^ x.2
      have hc_pos : 0 < c := mul_pos (pow_pos hp_pos _) (pow_pos hq_pos _)
      set B' := shiftPoly a c B
      have hB'_prim : B'.IsPrimitive := by
        rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
        intro g hg
        obtain ⟨Q, hQ⟩ := hg
        have hback : B = Polynomial.C (shiftX (-a) g) * shiftPoly (-a) c⁻¹ Q := by
          have h1 := congrArg (shiftPoly (-a) c⁻¹) hQ
          rw [shiftPoly_comp, neg_add_cancel, inv_mul_cancel₀ (ne_of_gt hc_pos), shiftPoly_id,
              map_mul] at h1
          have hC : shiftPoly (-a) c⁻¹ (Polynomial.C g) = Polynomial.C (shiftX (-a) g) := by
            rw [shiftPoly_apply, Polynomial.eval₂_C]; rfl
          rwa [hC] at h1
        have hu := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hB_prim (shiftX (-a) g) ⟨_, hback⟩
        have hmap := hu.map (shiftX a)
        rwa [shiftX_comp, add_neg_cancel, shiftX_zero] at hmap
      obtain ⟨F, hF_irred, hFB, hFB'⟩ := exists_common_irred_of_not_coprime hB_prim hB'_prim (hall x hx)
      obtain ⟨f1, hf1, hFf1⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hB_ne hF_irred hFB
      have hFback_dvd : shiftPoly (-a) c⁻¹ F ∣ B := by
        obtain ⟨Q, hQ⟩ := hFB'
        refine ⟨shiftPoly (-a) c⁻¹ Q, ?_⟩
        have h1 := congrArg (shiftPoly (-a) c⁻¹) hQ
        rw [shiftPoly_comp, neg_add_cancel, inv_mul_cancel₀ (ne_of_gt hc_pos), shiftPoly_id, map_mul] at h1
        exact h1
      have hFback_irred : Irreducible (shiftPoly (-a) c⁻¹ F) :=
        (MulEquiv.irreducible_iff (shiftPolyEquiv (-a) c⁻¹ (inv_ne_zero (ne_of_gt hc_pos))).toMulEquiv).mpr hF_irred
      obtain ⟨f2, hf2, hF2⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hB_ne hFback_irred hFback_dvd
      refine ⟨f1, Multiset.mem_toFinset.mpr hf1, f2, Multiset.mem_toFinset.mpr hf2, ?_⟩
      have hass1 : Associated F (shiftPoly a c f2) := by
        have h1 := hF2.map (shiftPoly a c)
        rwa [shiftPoly_comp, add_neg_cancel, mul_inv_cancel₀ (ne_of_gt hc_pos), shiftPoly_id] at h1
      exact hass1.symm.trans hFf1
    choose f1 hf1 f2 hf2 hass using hpair
    have hinj : ∀ x1 (hx1 : x1 ∈ G1) x2 (hx2 : x2 ∈ G1),
        (f1 x1 hx1, f2 x1 hx1) = (f1 x2 hx2, f2 x2 hx2) → x1 = x2 := by
      intro x1 hx1 x2 hx2 heq
      have h1 : f1 x1 hx1 = f1 x2 hx2 := congrArg Prod.fst heq
      have h2 : f2 x1 hx1 = f2 x2 hx2 := congrArg Prod.snd heq
      set F := f2 x1 hx1
      have hF_mem : F ∈ facs := Multiset.mem_toFinset.mp (hf2 x1 hx1)
      have hF_irred := UniqueFactorizationMonoid.irreducible_of_normalized_factor F hF_mem
      have hFB : F ∣ B := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hF_mem
      have hF_deg : 1 ≤ F.natDegree := irred_factor_deg_ge_one hB_prim hF_irred hFB
      have hF_0 : F.coeff 0 ≠ 0 := fun h0 => by
        obtain ⟨Q, hQ⟩ := hFB
        exact hB_0 (by rw [hQ, Polynomial.mul_coeff_zero, h0, zero_mul])
      set a1 := (b2 : ℚ) * x1.1 + (b1 : ℚ) * x1.2
      set c1 := (p : ℚ) ^ x1.1 * (q : ℚ) ^ x1.2
      set a2 := (b2 : ℚ) * x2.1 + (b1 : ℚ) * x2.2
      set c2 := (p : ℚ) ^ x2.1 * (q : ℚ) ^ x2.2
      have hc1_pos : 0 < c1 := mul_pos (pow_pos hp_pos _) (pow_pos hq_pos _)
      have hc2_pos : 0 < c2 := mul_pos (pow_pos hp_pos _) (pow_pos hq_pos _)
      have ha12 : Associated (shiftPoly a1 c1 F) (shiftPoly a2 c2 F) := by
        have hA1 := hass x1 hx1
        have hA2 := hass x2 hx2
        rw [← h1, ← h2] at hA2
        exact hA1.trans hA2.symm
      have ha_diff : Associated (shiftPoly (a1 - a2) (c1 * c2⁻¹) F) F := by
        have hmap := ha12.map (shiftPoly (-a2) c2⁻¹)
        rw [shiftPoly_comp, shiftPoly_comp, neg_add_cancel, inv_mul_cancel₀ (ne_of_gt hc2_pos),
            shiftPoly_id] at hmap
        simpa [sub_eq_add_neg, add_comm, mul_comm] using hmap
      have hc_eq1 : c1 * c2⁻¹ = 1 :=
        shiftPoly_associated_eq_one (mul_pos hc1_pos (inv_pos.mpr hc2_pos)) hF_deg hF_0 ha_diff
      have hzpow : (p : ℚ) ^ ((x1.1 : ℤ) - (x2.1 : ℤ)) * (q : ℚ) ^ ((x1.2 : ℤ) - (x2.2 : ℤ)) = 1 := by
        rw [zpow_sub₀ (ne_of_gt hp_pos), zpow_sub₀ (ne_of_gt hq_pos),
            zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
        have : (p : ℚ) ^ x1.1 / (p : ℚ) ^ x2.1 * ((q : ℚ) ^ x1.2 / (q : ℚ) ^ x2.2) = c1 * c2⁻¹ := by
          simp only [c1, c2]; field_simp
        rw [this, hc_eq1]
      obtain ⟨hr0, hs0⟩ := prime_zpow_eq_one_iff hp hq hpq hzpow
      exact Prod.ext (by omega) (by omega)
    have hcard_le : G1.card ≤ (facs.toFinset ×ˢ facs.toFinset).card := by
      calc G1.card = G1.attach.card := (Finset.card_attach).symm
        _ = (G1.attach.image (fun x => (f1 x.1 x.2, f2 x.1 x.2))).card := by
            rw [Finset.card_image_of_injective]
            intro x y hxy; exact Subtype.ext (hinj x.1 x.2 y.1 y.2 hxy)
        _ ≤ (facs.toFinset ×ˢ facs.toFinset).card := by
            apply Finset.card_le_card
            intro z hz
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_product.mpr ⟨hf1 x.1 x.2, hf2 x.1 x.2⟩
    have hfac_sq : (facs.toFinset ×ˢ facs.toFinset).card ≤ (M - 1) ^ 2 := by
      rw [Finset.card_product, ← sq]
      have h1 : facs.toFinset.card ≤ M - 1 := le_trans (Multiset.toFinset_card_le _) (le_trans hfacs_card hd_le)
      exact Nat.pow_le_pow_left h1 2
    rw [hG1_card] at hcard_le
    omega
  obtain ⟨⟨r0, s0⟩, hxG1, hcop_BB'⟩ := hex_shift
  have hr0_lt : r0 < R1 := Finset.mem_range.mp (Finset.mem_product.mp hxG1).1
  have hs0_lt : s0 < S1 := Finset.mem_range.mp (Finset.mem_product.mp hxG1).2
  set a0 := (b2 : ℚ) * r0 + (b1 : ℚ) * s0
  set c0 := (p : ℚ) ^ r0 * (q : ℚ) ^ s0
  have hc0_pos : 0 < c0 := mul_pos (pow_pos hp_pos _) (pow_pos hq_pos _)
  set B' := shiftPoly a0 c0 B
  have hB'_deg : B'.natDegree = d := shiftPoly_natDegree (ne_of_gt hc0_pos) B
  have hB'_cdeg : ∀ j, (B'.coeff j).natDegree ≤ K - 1 := by
    intro j
    rw [shiftPoly_coeff]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add, shiftX_natDegree]
    exact hB_cdeg j
  set D := (sylvMat d B B').det
  have hD_ne : D ≠ 0 := sylvMat_det_ne_zero hBdeg1 rfl hB'_deg hcop_BB'
  have hD_deg : D.natDegree ≤ (d + d) * (K - 1) := sylvMat_det_natDegree_le hB_cdeg hB'_cdeg
  have hG2_cover : G2 ⊆
      G2.filter (fun x => A.eval ((b2 : ℚ) * (x.1 + 0) + (b1 : ℚ) * (x.2 + 0)) = 0) ∪
      G2.filter (fun x => A.eval ((b2 : ℚ) * (x.1 + (r0 : ℤ)) + (b1 : ℚ) * (x.2 + (s0 : ℤ))) = 0) ∪
      G2.filter (fun x => D.eval ((b2 : ℚ) * (x.1 + 0) + (b1 : ℚ) * (x.2 + 0)) = 0) := by
    rintro ⟨r2, s2⟩ h2
    simp only [Finset.mem_union, Finset.mem_filter]
    have h2in := hG2_in (r2, s2) h2
    have h2_ico := Finset.mem_product.mp h2
    have hr2_ico := Finset.mem_Ico.mp h2_ico.1
    have hs2_ico := Finset.mem_Ico.mp h2_ico.2
    have hshift_in : |r2 + (r0 : ℤ)| ≤ Rh ∧ |s2 + (s0 : ℤ)| ≤ Sh :=
      ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
    rcases hAB_zero r2 s2 h2in.1 h2in.2 with hA1 | hB1
    · left; left; exact ⟨h2, by simpa using hA1⟩
    · rcases hAB_zero (r2 + r0) (s2 + s0) hshift_in.1 hshift_in.2 with hA2 | hB2
      · left; right; exact ⟨h2, by push_cast at hA2 ⊢; exact hA2⟩
      · right
        refine ⟨h2, ?_⟩
        have hB'0 : B'.eval₂ (Polynomial.evalRingHom ((b2 : ℚ) * r2 + (b1 : ℚ) * s2)) ((p : ℚ) ^ r2 * (q : ℚ) ^ s2) = 0 := by
          rw [shiftPoly_eval]
          have hx_eq : ((b2 : ℚ) * r2 + (b1 : ℚ) * s2) + a0 = (b2 : ℚ) * (r2 + (r0 : ℤ) : ℤ) + (b1 : ℚ) * (s2 + (s0 : ℤ) : ℤ) := by
            simp only [a0]; push_cast; ring
          have hy_eq : c0 * ((p : ℚ) ^ r2 * (q : ℚ) ^ s2) = (p : ℚ) ^ (r2 + (r0 : ℤ)) * (q : ℚ) ^ (s2 + (s0 : ℤ)) := by
            simp only [c0, zpow_add₀ (ne_of_gt hp_pos), zpow_add₀ (ne_of_gt hq_pos), zpow_natCast]
            ring
          rw [hx_eq, hy_eq]
          exact hB2
        have hD0 := sylvMat_det_eval_eq_zero hBdeg1 (le_refl d) (le_of_eq hB'_deg) hB1 hB'0
        simpa using hD0
  have hcard_total : G2.card ≤ A.natDegree + A.natDegree + D.natDegree := by
    have h1 := Finset.card_le_card hG2_cover
    have h2 := Finset.card_union_le
      (G2.filter (fun x => A.eval ((b2 : ℚ) * (x.1 + 0) + (b1 : ℚ) * (x.2 + 0)) = 0) ∪
       G2.filter (fun x => A.eval ((b2 : ℚ) * (x.1 + (r0 : ℤ)) + (b1 : ℚ) * (x.2 + (s0 : ℤ))) = 0))
      (G2.filter (fun x => D.eval ((b2 : ℚ) * (x.1 + 0) + (b1 : ℚ) * (x.2 + 0)) = 0))
    have h3 := Finset.card_union_le
      (G2.filter (fun x => A.eval ((b2 : ℚ) * (x.1 + 0) + (b1 : ℚ) * (x.2 + 0)) = 0))
      (G2.filter (fun x => A.eval ((b2 : ℚ) * (x.1 + (r0 : ℤ)) + (b1 : ℚ) * (x.2 + (s0 : ℤ))) = 0))
    have hr1 := hcard_roots A 0 0 hA_ne
    have hr2 := hcard_roots A r0 s0 hA_ne
    have hr3 := hcard_roots D 0 0 hD_ne
    simp only [Int.cast_zero] at hr1 hr3
    omega
  rw [hG2_card] at hcard_total
  have hbound : A.natDegree + A.natDegree + D.natDegree ≤ 2 * (K - 1) * M := by
    have h1 : (d + d) * (K - 1) ≤ 2 * (M - 1) * (K - 1) := by nlinarith
    have h2 : 2 * (K - 1) + 2 * (M - 1) * (K - 1) = 2 * (K - 1) * M := by
      have : M = 1 + (M - 1) := by omega
      conv_rhs => rw [this]
      ring
    omega
  omega

end OMA.A265402.Step4

-- ==================== Step4b_Minor.lean ====================

namespace OMA.A265402.Step4b

-- Part 7: Full row rank (trivial left kernel) of an L x C matrix over ℚ implies an L x L nonzero minor!
lemma exists_nonzero_minor_of_left_kernel_trivial {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (M : Matrix α β ℚ) (hker : ∀ v : α → ℚ, M.vecMul v = 0 → v = 0) :
    ∃ f : α → β, (Matrix.of (fun i j => M i (f j))).det ≠ 0 := by
  classical
  -- The rows of M are linearly independent over ℚ, so span of columns = (α → ℚ),
  -- wait: easier! The linear map M.mulVecLin : (β → ℚ) →ₗ[ℚ] (α → ℚ) is SURJECTIVE!
  -- Because its dual (or transpose) Mᵀ.mulVecLin = M.vecMul is INJECTIVE!
  -- Wait: in finite dimensions over ℚ, if rows M i are linearly independent in (β → ℚ),
  -- then dim(range M.mulVecLin) = Fintype.card α, so columns span (α → ℚ),
  -- so there exists a basis of (α → ℚ) chosen from the columns {M.col j : j ∈ β}!
  have hli_rows : LinearIndependent ℚ (fun i : α => fun j : β => M i j) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hvm : M.vecMul v = 0 := by
      ext j
      have := congrFun hv j
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    exact fun i => congrFun (hker v hvm) i
  -- Therefore the transpose Mᵀ has trivial kernel, so M.mulVecLin is surjective (rank = card α)!
  have hrank : Module.finrank ℚ (LinearMap.range M.mulVecLin) = Fintype.card α := by
    -- range (M.mulVecLin) = span of columns, and rank(M) = rank(Mᵀ) = card α!
    have h1 : M.rank = M.transpose.rank := (Matrix.rank_transpose M).symm
    have h2 : M.transpose.rank = Fintype.card α := by
      unfold Matrix.rank
      have hinj : Function.Injective M.transpose.mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        rw [LinearMap.mem_ker] at hv
        apply hker v
        ext j
        have := congrFun hv j
        simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using this
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
    change M.rank = Fintype.card α
    rw [h1, h2]
  have hsurj : LinearMap.range M.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_pi])
  have hspan : Submodule.span ℚ (Set.range (fun j : β => fun i : α => M i j)) = ⊤ := by
    rw [← hsurj]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · rintro _ ⟨w, rfl⟩
      have hdecomp : M.mulVecLin w = ∑ j : β, w j • (fun i : α => M i j) := by
        ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- Pick a subset s ⊆ Set.range (col) forming a basis of (α → ℚ)!
  obtain ⟨I, hI_sub, hI_basis⟩ := exists_linearIndependent ℚ (Set.range (fun j : β => fun i : α => M i j))
  have hI_span : Submodule.span ℚ I = ⊤ := by rw [hI_basis.1, hspan]
  let b : Module.Basis I ℚ (α → ℚ) :=
    Module.Basis.mk hI_basis.2 (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hI_span])
  have hI_fin : Finite I := Module.Finite.finite_basis b
  haveI : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = Fintype.card α := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_pi]
  obtain ⟨e⟩ : Nonempty (α ≃ I) := Fintype.card_eq.mp hcard.symm
  have hpick : ∀ i : α, ∃ j : β, (fun r : α => M r j) = (e i : α → ℚ) := fun i => hI_sub (e i).2
  choose f hf using hpick
  refine ⟨f, ?_⟩
  set N : Matrix α α ℚ := Matrix.of (fun i j => M i (f j))
  -- Columns of N are (e j).1, which form a basis (hence linearly independent), so N.det ≠ 0!
  have hli_cols : LinearIndependent ℚ (fun j : α => fun i : α => N i j) := by
    have hfun : (fun j : α => fun i : α => N i j) = (fun x : I => (x : α → ℚ)) ∘ e := by
      ext j i; exact congrFun (hf j) i
    rw [hfun]
    exact hI_basis.2.comp e e.injective
  intro hdet0
  obtain ⟨w, hw_ne, hNw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hlin : ∑ j : α, w j • (fun i : α => N i j) = 0 := by
    ext i
    have := congrFun hNw i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  have hw0 := Fintype.linearIndependent_iff.mp hli_cols w hlin
  exact hw_ne (funext hw0)

-- Part 8: Falling factorial divisibility and binomial-coefficient determinant lower bound!
def fallingFact (y : ℤ) (k : ℕ) : ℤ :=
  ∏ i ∈ Finset.range k, (y - (i : ℤ))

lemma factorial_dvd_fallingFact (y : ℤ) (k : ℕ) : (k.factorial : ℤ) ∣ fallingFact y k := by
  unfold fallingFact
  rcases le_or_gt 0 y with hy | hy
  · lift y to ℕ using hy
    by_cases hky : k ≤ y
    · have hprod : ∏ i ∈ Finset.range k, ((y : ℤ) - (i : ℤ)) = ((y.descFactorial k : ℕ) : ℤ) := by
        clear hky
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
          by_cases hle : k ≤ y
          · push_cast [Nat.cast_sub hle]; ring
          · have h0 : y.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            simp [h0]
      rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; exact dvd_mul_right _ _
    · have h0 : ∏ i ∈ Finset.range k, ((y : ℤ) - (i : ℤ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : y < k)) (by ring)
      rw [h0]; exact dvd_zero _
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, y = -(n : ℤ) ∧ 1 ≤ n := ⟨(-y).toNat, by omega, by omega⟩
    rw [hn.1]
    have hprod : ∏ i ∈ Finset.range k, (-(n : ℤ) - (i : ℤ)) =
        (-1 : ℤ) ^ k * (((n + k - 1).descFactorial k : ℕ) : ℤ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ih, pow_succ]
        have h1 : n + (k + 1) - 1 = (n + k - 1) + 1 := by omega
        have h2 : n + k - 1 + 1 = n + k := by omega
        rw [h1, Nat.succ_descFactorial_succ, h2]
        push_cast; ring
    rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    exact ⟨(-1 : ℤ) ^ k * ((n + k - 1).choose k : ℤ), by ring⟩

-- Main divisibility lemma:
-- Given K, m (M = 2*m + 1), pts : Fin (K * M) → ℤ × ℤ,
-- let N be the (Fin K × Fin M) × (Fin K × Fin M) matrix over ℚ:
--   N (k, l0) j = (b2 * r_j + b1 * s_j)^k * (p^r_j * q^s_j)^(l0 - m).
-- If N.det ≠ 0, then in ℝ:
--   1 ≤ (∏ j, p^(m * |r_j|) * q^(m * |s_j|)) / (∏ k : Fin K, k!)^M * |N_ℝ.det|!
theorem det_lower_bound_of_ne_zero {p q b1 b2 K m : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (pts : Fin K × Fin (2 * m + 1) → ℤ × ℤ)
    (N : Matrix (Fin K × Fin (2 * m + 1)) (Fin K × Fin (2 * m + 1)) ℚ)
    (hN : ∀ (k : Fin K) (l0 : Fin (2 * m + 1)) (j : Fin K × Fin (2 * m + 1)),
      N (k, l0) j = ((b2 : ℚ) * (pts j).1 + (b1 : ℚ) * (pts j).2) ^ k.1 *
        ((p : ℚ) ^ (pts j).1 * (q : ℚ) ^ (pts j).2) ^ ((l0.1 : ℤ) - (m : ℤ)))
    (hdet : N.det ≠ 0) :
    (1 : ℝ) ≤
      (∏ j : Fin K × Fin (2 * m + 1),
        (p : ℝ) ^ (m * (pts j).1.natAbs) * (q : ℝ) ^ (m * (pts j).2.natAbs)) /
      ((∏ k : Fin K, (k.1.factorial : ℝ)) ^ (2 * m + 1)) *
      |(N.map (algebraMap ℚ ℝ)).det| := by
  -- Build lower-triangular matrix T : Matrix (Fin K) (Fin K) ℚ converting y^j to fallingFact(y, k) / k!!
  let P : ℕ → Polynomial ℚ := fun k => (descPochhammer ℚ k) * Polynomial.C ((k.factorial : ℚ)⁻¹)
  have hP_eval : ∀ (y : ℤ) (k : ℕ), (P k).eval (y : ℚ) = ((fallingFact y k : ℚ) / (k.factorial : ℚ)) := by
    intro y k
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]
    congr 1
    unfold fallingFact
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_natCast, Finset.prod_range_succ, ih]
      push_cast; ring
  have hdp_monic : ∀ k : ℕ, (descPochhammer ℚ k).Monic := by
    intro k
    induction k with
    | zero => simpa using Polynomial.monic_one
    | succ k ih =>
      rw [descPochhammer_succ_right]
      exact ih.mul (Polynomial.monic_X_sub_C _)
  have hdp_deg : ∀ k : ℕ, (descPochhammer ℚ k).natDegree = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, show (k : Polynomial ℚ) = Polynomial.C (k : ℚ) by simp,
          Polynomial.natDegree_mul (hdp_monic k).ne_zero (Polynomial.monic_X_sub_C _).ne_zero,
          ih, Polynomial.natDegree_X_sub_C]
  have hP_deg : ∀ k : ℕ, (P k).natDegree = k := by
    intro k
    have hd : (descPochhammer ℚ k).natDegree = k := hdp_deg k
    have hf : ((k.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    rw [show P k = Polynomial.C ((k.factorial : ℚ)⁻¹) * descPochhammer ℚ k by simp [P, mul_comm],
        Polynomial.natDegree_C_mul hf, hd]
  have hP_diag : ∀ k : ℕ, (P k).coeff k = (k.factorial : ℚ)⁻¹ := by
    intro k
    have hmon : (descPochhammer ℚ k).Monic := hdp_monic k
    have hd : (descPochhammer ℚ k).natDegree = k := hdp_deg k
    rw [show P k = Polynomial.C ((k.factorial : ℚ)⁻¹) * descPochhammer ℚ k by simp [P, mul_comm],
        Polynomial.coeff_C_mul]
    have hc : (descPochhammer ℚ k).coeff k = 1 := by simpa [Polynomial.leadingCoeff, hd] using hmon.leadingCoeff
    rw [hc, mul_one]
  -- Block-triangular matrix Lmat on Fin K × Fin (2 * m + 1):
  let Lmat : Matrix (Fin K × Fin (2 * m + 1)) (Fin K × Fin (2 * m + 1)) ℚ :=
    fun ⟨k1, l1⟩ ⟨k2, l2⟩ => if l1 = l2 then (P k1.1).coeff k2.1 else 0
  -- Diagonal denominator-clearing matrix Dmat:
  let Dval : Fin K × Fin (2 * m + 1) → ℕ := fun j => p ^ (m * (pts j).1.natAbs) * q ^ (m * (pts j).2.natAbs)
  let Dmat : Matrix (Fin K × Fin (2 * m + 1)) (Fin K × Fin (2 * m + 1)) ℚ := Matrix.diagonal (fun j => (Dval j : ℚ))
  -- Product matrix B = Lmat * N * Dmat has all INTEGER entries!
  have hB_int : ∀ (i j : Fin K × Fin (2 * m + 1)), ∃ z : ℤ, (Lmat * N * Dmat) i j = (z : ℚ) := by
    rintro ⟨k1, l1⟩ j
    have hmul : (Lmat * N * Dmat) (k1, l1) j =
        (∑ k2 : Fin K, (P k1.1).coeff k2.1 * N (k2, l1) j) * (Dval j : ℚ) := by
      simp only [Matrix.mul_apply, Dmat, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [Lmat, ite_mul, zero_mul]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [Finset.sum_eq_single l1]
      · simp
      · intro l2 _ hl; rw [if_neg (Ne.symm hl)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmul]
    set y : ℤ := (b2 : ℤ) * (pts j).1 + (b1 : ℤ) * (pts j).2
    have hsum_eval : ∑ k2 : Fin K, (P k1.1).coeff k2.1 * ((y : ℚ) ^ k2.1) = (P k1.1).eval (y : ℚ) := by
      rw [Polynomial.eval_eq_sum_range]
      symm
      calc ∑ i ∈ Finset.range ((P k1.1).natDegree + 1), (P k1.1).coeff i * (y : ℚ) ^ i
          = ∑ i ∈ Finset.range K, (P k1.1).coeff i * (y : ℚ) ^ i := by
            apply Finset.sum_subset (Finset.range_mono (by rw [hP_deg]; have := k1.2; omega))
            intro i hi hni
            rw [Finset.mem_range] at hi hni
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        _ = ∑ k2 : Fin K, (P k1.1).coeff k2.1 * (y : ℚ) ^ k2.1 := (Fin.sum_univ_eq_sum_range _ K).symm
    have hfact_sum : ∑ k2 : Fin K, (P k1.1).coeff k2.1 * N (k2, l1) j =
        (P k1.1).eval (y : ℚ) * ((p : ℚ) ^ (pts j).1 * (q : ℚ) ^ (pts j).2) ^ ((l1.1 : ℤ) - (m : ℤ)) := by
      rw [← hsum_eval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [hN k2 l1 j]
      have hy_q : (y : ℚ) = (b2 : ℚ) * (pts j).1 + (b1 : ℚ) * (pts j).2 := by simp [y]
      rw [hy_q]; ring
    rw [hfact_sum, hP_eval y k1.1]
    obtain ⟨c, hc⟩ := factorial_dvd_fallingFact y k1.1
    have hdiv_int : (fallingFact y k1.1 : ℚ) / (k1.1.factorial : ℚ) = (c : ℚ) := by
      have hf_ne : (k1.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hc]; push_cast; field_simp
    -- Also ((p^r * q^s)^(l1 - m)) * Dval j is an integer!
    have hexp_p : 0 ≤ (m : ℤ) * ((pts j).1.natAbs : ℤ) + ((l1.1 : ℤ) - (m : ℤ)) * (pts j).1 := by
      have hl_abs : |(l1.1 : ℤ) - (m : ℤ)| ≤ (m : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have h1 : -((m : ℤ) * |(pts j).1|) ≤ ((l1.1 : ℤ) - (m : ℤ)) * (pts j).1 := by
        have := neg_abs_le (((l1.1 : ℤ) - (m : ℤ)) * (pts j).1)
        rw [abs_mul] at this
        nlinarith [abs_nonneg (pts j).1]
      have habs_eq : |(pts j).1| = ((pts j).1.natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [habs_eq] at h1
      linarith
    have hexp_q : 0 ≤ (m : ℤ) * ((pts j).2.natAbs : ℤ) + ((l1.1 : ℤ) - (m : ℤ)) * (pts j).2 := by
      have hl_abs : |(l1.1 : ℤ) - (m : ℤ)| ≤ (m : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have h1 : -((m : ℤ) * |(pts j).2|) ≤ ((l1.1 : ℤ) - (m : ℤ)) * (pts j).2 := by
        have := neg_abs_le (((l1.1 : ℤ) - (m : ℤ)) * (pts j).2)
        rw [abs_mul] at this
        nlinarith [abs_nonneg (pts j).2]
      have habs_eq : |(pts j).2| = ((pts j).2.natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [habs_eq] at h1
      linarith
    set ep : ℕ := ((m : ℤ) * ((pts j).1.natAbs : ℤ) + ((l1.1 : ℤ) - (m : ℤ)) * (pts j).1).toNat
    set eq_ : ℕ := ((m : ℤ) * ((pts j).2.natAbs : ℤ) + ((l1.1 : ℤ) - (m : ℤ)) * (pts j).2).toNat
    refine ⟨c * ((p ^ ep * q ^ eq_ : ℕ) : ℤ), ?_⟩
    rw [hdiv_int]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hep : (ep : ℤ) = (m : ℤ) * ((pts j).1.natAbs : ℤ) + ((l1.1 : ℤ) - (m : ℤ)) * (pts j).1 :=
      Int.toNat_of_nonneg hexp_p
    have heq_ : (eq_ : ℤ) = (m : ℤ) * ((pts j).2.natAbs : ℤ) + ((l1.1 : ℤ) - (m : ℤ)) * (pts j).2 :=
      Int.toNat_of_nonneg hexp_q
    have hp_pow : ((p : ℚ) ^ (pts j).1) ^ ((l1.1 : ℤ) - (m : ℤ)) * (p : ℚ) ^ (m * (pts j).1.natAbs) = (p : ℚ) ^ ep := by
      rw [← zpow_mul, ← zpow_natCast (p : ℚ) (m * (pts j).1.natAbs), ← zpow_add₀ hp0, ← zpow_natCast]
      congr 1; rw [hep, Nat.cast_mul]; ring
    have hq_pow : ((q : ℚ) ^ (pts j).2) ^ ((l1.1 : ℤ) - (m : ℤ)) * (q : ℚ) ^ (m * (pts j).2.natAbs) = (q : ℚ) ^ eq_ := by
      rw [← zpow_mul, ← zpow_natCast (q : ℚ) (m * (pts j).2.natAbs), ← zpow_add₀ hq0, ← zpow_natCast]
      congr 1; rw [heq_, Nat.cast_mul]; ring
    simp only [Dval, Nat.cast_mul, Nat.cast_pow, Int.cast_mul, Int.cast_natCast, mul_zpow]
    calc (c : ℚ) * (((p : ℚ) ^ (pts j).1) ^ ((l1.1 : ℤ) - (m : ℤ)) * ((q : ℚ) ^ (pts j).2) ^ ((l1.1 : ℤ) - (m : ℤ))) *
          ((p : ℚ) ^ (m * (pts j).1.natAbs) * (q : ℚ) ^ (m * (pts j).2.natAbs))
        = (c : ℚ) * ((((p : ℚ) ^ (pts j).1) ^ ((l1.1 : ℤ) - (m : ℤ)) * (p : ℚ) ^ (m * (pts j).1.natAbs)) *
            (((q : ℚ) ^ (pts j).2) ^ ((l1.1 : ℤ) - (m : ℤ)) * (q : ℚ) ^ (m * (pts j).2.natAbs))) := by ring
      _ = (c : ℚ) * ((p : ℚ) ^ ep * (q : ℚ) ^ eq_) := by rw [hp_pow, hq_pow]
      _ = (c : ℚ) * ((((p ^ ep : ℕ) : ℤ) : ℚ) * (((q ^ eq_ : ℕ) : ℤ) : ℚ)) := by push_cast; rfl
  -- Compute Lmat.det = (∏ k : Fin K, (k! : ℚ)⁻¹)^(2 * m + 1)!
  have hL_det : Lmat.det = (∏ k : Fin K, ((k.1.factorial : ℚ)⁻¹)) ^ (2 * m + 1) := by
    let e : Fin K × Fin (2 * m + 1) ≃ Lex (Fin K × Fin (2 * m + 1)) := toLex
    have hdet_e : Lmat.det = (Matrix.reindex e e Lmat.transpose).det := by
      rw [Matrix.det_reindex_self, Matrix.det_transpose]
    rw [hdet_e]
    have hut : Matrix.BlockTriangular (Matrix.reindex e e Lmat.transpose) id := by
      intro x y hxy
      change Lmat (ofLex y) (ofLex x) = 0
      dsimp only [Lmat]
      split_ifs with hl
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [hP_deg]
        rcases Prod.lex_def.mp hxy with h1 | ⟨_, h2⟩
        · exact h1
        · exact absurd hl (ne_of_lt h2)
      · rfl
    rw [Matrix.det_of_isUpperTriangular hut]
    calc ∏ x : Lex (Fin K × Fin (2 * m + 1)), (Matrix.reindex e e Lmat.transpose) x x
        = ∏ x : Fin K × Fin (2 * m + 1), Lmat x x := by
          exact Fintype.prod_equiv e.symm _ _ (fun x => rfl)
      _ = ∏ k : Fin K, ∏ l : Fin (2 * m + 1), (P k.1).coeff k.1 := by
          rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun l _ => ?_
          simp [Lmat]
      _ = (∏ k : Fin K, ((k.1.factorial : ℚ)⁻¹)) ^ (2 * m + 1) := by
          simp only [hP_diag, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
  -- Compute Dmat.det = ∏ j, Dval j
  have hD_det : Dmat.det = ∏ j : Fin K × Fin (2 * m + 1), (Dval j : ℚ) := Matrix.det_diagonal
  -- Since B = Lmat * N * Dmat has all integer entries, B.det = (Z : ℚ) for some Z : ℤ!
  choose Bz hBz using hB_int
  have hB_eq : Lmat * N * Dmat = (Matrix.of Bz).map (Int.castRingHom ℚ) := by
    ext i j; exact hBz i j
  set Z : ℤ := (Matrix.of Bz).det
  have hZ_eq : (Z : ℚ) = Lmat.det * N.det * Dmat.det := by
    rw [← Matrix.det_mul, ← Matrix.det_mul, hB_eq]
    have := RingHom.map_det (Int.castRingHom ℚ) (Matrix.of Bz)
    simpa [Z] using this
  have hZ_ne : Z ≠ 0 := by
    intro h0
    have hq0 : (Z : ℚ) = 0 := by simp [h0]
    rw [hZ_eq, hL_det, hD_det] at hq0
    have hL_ne : (∏ k : Fin K, ((k.1.factorial : ℚ)⁻¹)) ^ (2 * m + 1) ≠ 0 :=
      pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k _ => inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    have hD_ne : ∏ j : Fin K × Fin (2 * m + 1), (Dval j : ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.mul_pos (pow_pos hp _) (pow_pos hq _)).ne'
    exact mul_ne_zero (mul_ne_zero hL_ne hdet) hD_ne hq0
  have hZ_ge1 : (1 : ℝ) ≤ |(Z : ℝ)| := by
    have : (1 : ℤ) ≤ |Z| := Int.one_le_abs hZ_ne
    exact_mod_cast this
  -- Cast hZ_eq to ℝ and take abs!
  have hZ_real : (Z : ℝ) =
      ((∏ j : Fin K × Fin (2 * m + 1), (p : ℝ) ^ (m * (pts j).1.natAbs) * (q : ℝ) ^ (m * (pts j).2.natAbs)) /
       ((∏ k : Fin K, (k.1.factorial : ℝ)) ^ (2 * m + 1))) * (N.map (algebraMap ℚ ℝ)).det := by
    have hcast := congrArg (algebraMap ℚ ℝ) hZ_eq
    rw [hL_det, hD_det] at hcast
    have hdet_map : (algebraMap ℚ ℝ) N.det = (N.map (algebraMap ℚ ℝ)).det := by
      have := RingHom.map_det (algebraMap ℚ ℝ) N; simpa using this
    simp only [map_intCast, map_mul, map_pow, map_prod, map_inv₀, map_natCast, hdet_map, Dval,
      Nat.cast_mul, Nat.cast_pow, Finset.prod_inv_distrib] at hcast
    rw [hcast, inv_pow]
    ring
  rw [hZ_real, abs_mul, abs_of_nonneg (by positivity)] at hZ_ge1
  exact hZ_ge1

end OMA.A265402.Step4b

-- ==================== Step5_TwoLogs.lean ====================

namespace OMA.A265402.Step5

-- 1. Basic iteratedDeriv helpers on ℝ
lemma contDiff_top_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ n, ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n f) := by
  intro n
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ, contDiff_infty]
    intro m
    have hle : ((m : ℕ) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞) := by
      have : ((m : ℕ) : WithTop ℕ∞) + 1 = (((m + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by norm_cast
      rw [this]; exact WithTop.coe_le_coe.mpr le_top
    exact (contDiff_succ_iff_deriv.mp (ih.of_le hle)).2.2

lemma contDiff_finset_prod_fun {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (F i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u => ∏ i ∈ s, F i u) := by
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have h1 : (fun u => ∏ i ∈ insert a s, F i u) = fun u => F a u * ∏ i ∈ s, F i u := by
      ext u; exact Finset.prod_insert ha
    rw [h1]
    exact (hF a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma iteratedDeriv_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → ℝ → ℝ)
    (d : ℕ) (t : ℝ) (hF : ∀ a ∈ s, ContDiff ℝ (⊤ : ℕ∞) (F a)) :
    iteratedDeriv d (fun u => ∑ a ∈ s, F a u) t = ∑ a ∈ s, iteratedDeriv d (F a) t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun u => ∑ b ∈ insert a s, F b u) = fun u => F a u + ∑ b ∈ s, F b u := by
      ext u; exact Finset.sum_insert ha
    rw [h1, Finset.sum_insert ha]
    have hFa : ContDiff ℝ (⊤ : ℕ∞) (F a) := hF a (Finset.mem_insert_self _ _)
    have hFs : ContDiff ℝ (⊤ : ℕ∞) (fun u => ∑ b ∈ s, F b u) :=
      ContDiff.sum fun b hb => hF b (Finset.mem_insert_of_mem hb)
    rw [iteratedDeriv_fun_add
          (hFa.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
          (hFs.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
        ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))]

lemma hasDerivAt_finset_prod_fun {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → ℝ → ℝ) (F' : ι → ℝ) (t : ℝ)
    (hF : ∀ i ∈ s, HasDerivAt (F i) (F' i) t) :
    HasDerivAt (fun u => ∏ i ∈ s, F i u)
      (∑ i ∈ s, F' i * ∏ j ∈ s.erase i, F j t) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    have h1 : (fun u => ∏ i ∈ insert a s, F i u) = fun u => F a u * ∏ i ∈ s, F i u := by
      ext u; exact Finset.prod_insert ha
    rw [h1]
    have hFa := hF a (Finset.mem_insert_self _ _)
    have hFs := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hmul : HasDerivAt (fun u => F a u * ∏ i ∈ s, F i u)
        (F' a * (∏ i ∈ s, F i t) + F a t * ∑ i ∈ s, F' i * ∏ j ∈ s.erase i, F j t) t :=
      hFa.fun_mul hFs
    have hsum_eq : ∑ i ∈ insert a s, F' i * ∏ j ∈ (insert a s).erase i, F j t =
        F' a * (∏ i ∈ s, F i t) + F a t * ∑ i ∈ s, F' i * ∏ j ∈ s.erase i, F j t := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
      ring
    rwa [hsum_eq]

lemma iteratedDeriv_comp_mul (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) :
    ∀ n t, iteratedDeriv n (fun u => f (c * u)) t = c ^ n * iteratedDeriv n f (c * t) := by
  intro n
  induction n with
  | zero => intro t; simp
  | succ n ih =>
    intro t
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun u => f (c * u)) = fun u => c ^ n * iteratedDeriv n f (c * u) from funext ih]
    have hd : DifferentiableAt ℝ (iteratedDeriv n f) (c * t) :=
      ((contDiff_top_iteratedDeriv hf n).differentiable (by simp)) (c * t)
    have hcomp : HasDerivAt (fun u => iteratedDeriv n f (c * u)) (deriv (iteratedDeriv n f) (c * t) * c) t := by
      have h1 := hd.hasDerivAt
      have h2 : HasDerivAt (fun u => c * u) c t := by simpa using (hasDerivAt_id t).const_mul c
      exact h1.comp t h2
    have hmul := hcomp.const_mul (c ^ n)
    rw [hmul.deriv, ← iteratedDeriv_succ, pow_succ]
    ring

lemma iteratedDeriv_exp_eq : ∀ n, iteratedDeriv n Real.exp = Real.exp := by
  intro n
  induction n with
  | zero => ext t; simp
  | succ n ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]

lemma iteratedDeriv_exp_mul (c : ℝ) :
    ∀ n t, iteratedDeriv n (fun u => Real.exp (c * u)) t = c ^ n * Real.exp (c * t) := by
  intro n t
  rw [iteratedDeriv_comp_mul Real.exp Real.contDiff_exp c n t, iteratedDeriv_exp_eq]

-- 2. Iterated derivative of a finite product indexed by Fin r:
--    iteratedDeriv d (∏ j, g j) t = ∑ w : Fin d → Fin r, ∏ j, iteratedDeriv (#{a : w a = j}) (g j) t!
lemma iteratedDeriv_finset_prod_univ {r : ℕ} (g : Fin r → ℝ → ℝ) (hg : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (g j)) :
    ∀ (d : ℕ) (t : ℝ),
      iteratedDeriv d (fun u => ∏ j : Fin r, g j u) t =
        ∑ w : Fin d → Fin r,
          ∏ j : Fin r, iteratedDeriv ((Finset.univ.filter (fun a : Fin d => w a = j)).card) (g j) t := by
  intro d
  induction d with
  | zero =>
    intro t
    simp only [iteratedDeriv_zero]
    rw [Finset.sum_eq_single (Fin.elim0)]
    · simp
    · intro w _ hw; exfalso; exact hw (funext fun a => Fin.elim0 a)
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ d ih =>
    intro t
    rw [iteratedDeriv_succ, show iteratedDeriv d (fun u => ∏ j : Fin r, g j u) =
        fun u => ∑ w : Fin d → Fin r, ∏ j : Fin r,
          iteratedDeriv ((Finset.univ.filter (fun a : Fin d => w a = j)).card) (g j) u from funext ih]
    have hprod_hd : ∀ w : Fin d → Fin r,
        HasDerivAt (fun u => ∏ j : Fin r,
          iteratedDeriv ((Finset.univ.filter (fun a : Fin d => w a = j)).card) (g j) u)
        (∑ j0 : Fin r, ∏ j : Fin r,
          iteratedDeriv ((Finset.univ.filter (fun a : Fin d => w a = j)).card + if j = j0 then 1 else 0) (g j) t) t := by
      intro w
      have hd := hasDerivAt_finset_prod_fun Finset.univ
        (fun j u => iteratedDeriv ((Finset.univ.filter (fun a : Fin d => w a = j)).card) (g j) u)
        (fun j => deriv (iteratedDeriv ((Finset.univ.filter (fun a : Fin d => w a = j)).card) (g j)) t) t
        (fun j _ => ((contDiff_top_iteratedDeriv (hg j) _).differentiable (by simp) t).hasDerivAt)
      convert hd using 1
      refine Finset.sum_congr rfl fun j0 _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
          if_pos rfl, iteratedDeriv_succ]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [if_neg (Finset.mem_erase.mp hj).1, add_zero]
    have hsum_hd := HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => hprod_hd w)
    rw [hsum_hd.deriv]
    -- Reindex (w, j0) ∈ (Fin d → Fin r) × Fin r ↔ w' ∈ (Fin (d + 1) → Fin r) via Fin.snoc!
    rw [← Finset.sum_product']
    symm
    apply Finset.sum_nbij (fun w' : Fin (d + 1) → Fin r => (Fin.init w', w' (Fin.last d)))
    · intro _ _; exact Finset.mem_univ _
    · intro w1 _ w2 _ h
      have h1 : Fin.init w1 = Fin.init w2 := congrArg Prod.fst h
      have h2 : w1 (Fin.last d) = w2 (Fin.last d) := congrArg Prod.snd h
      funext a
      exact Fin.lastCases (motive := fun a => w1 a = w2 a) h2 (fun i => congrFun h1 i) a
    · intro ⟨w, j0⟩ _
      refine ⟨Fin.snoc w j0, Finset.mem_univ _, ?_⟩
      ext <;> simp [Fin.init_snoc, Fin.snoc_last]
    · intro w' _
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      -- #{a : Fin (d+1) | w' a = j} = #{a : Fin d | Fin.init w' a = j} + (if j = w' (last d) then 1 else 0)!
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      dsimp only [Fin.init]
      by_cases hj : j = w' (Fin.last d)
      · rw [if_pos hj, if_pos hj.symm]
        rfl
      · rw [if_neg hj, if_neg (Ne.symm hj), add_zero, add_zero]
        rfl

-- 3. Pigeonhole: if ∑ j : Fin r, m j < r * (r - 1) / 2, then ∃ j1 ≠ j2, m j1 = m j2!
lemma exists_eq_of_sum_lt_choose_two {r : ℕ} (m : Fin r → ℕ)
    (hlt : ∑ j : Fin r, m j < r * (r - 1) / 2) :
    ∃ j1 j2 : Fin r, j1 ≠ j2 ∧ m j1 = m j2 := by
  by_contra hinj
  push Not at hinj
  have h_inj : Function.Injective m := fun a b hab => by
    by_contra hne; exact hinj a b hne hab
  -- For any finite set S ⊆ ℕ of size r, ∑ x ∈ S, x ≥ r * (r - 1) / 2!
  have hsum_ge : ∀ (S : Finset ℕ), S.card * (S.card - 1) / 2 ≤ ∑ x ∈ S, x := by
    intro S
    induction hcard : S.card using Nat.strongRecOn generalizing S with
    | ind n ih =>
      rcases n with _ | n
      · simp
      · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        set mx := S.max' hSne
        have hmx : mx ∈ S := Finset.max'_mem S hSne
        have hmx_ge : n ≤ mx := by
          have hsub : S ⊆ Finset.range (mx + 1) := fun x hx =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S x hx))
          have := Finset.card_le_card hsub
          rw [Finset.card_range, hcard] at this
          omega
        set S' := S.erase mx
        have hS'_card : S'.card = n := by rw [Finset.card_erase_of_mem hmx, hcard]; omega
        have hih := ih n (Nat.lt_succ_self n) S' hS'_card
        have hsplit : ∑ x ∈ S, x = mx + ∑ x ∈ S', x := (Finset.add_sum_erase S id hmx).symm
        rw [hsplit]
        have htri : (n + 1) * n / 2 = n + n * (n - 1) / 2 := by
          rcases n with _ | k
          · simp
          · have h1 : (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k := by ring
            rw [h1, Nat.mul_add_div (by norm_num : 0 < 2), Nat.add_sub_cancel]
        have : n + 1 - 1 = n := by omega
        rw [this, htri]
        omega
  have himg := hsum_ge (Finset.univ.image m)
  rw [Finset.card_image_of_injective _ h_inj, Finset.card_fin,
      Finset.sum_image (fun a _ b _ h => h_inj h)] at himg
  omega

-- 4. Vanishing of det(f_i(x_j * t)) at t = 0 up to order r*(r-1)/2!
lemma iteratedDeriv_det_eq_zero {r : ℕ} (f : Fin r → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (x : Fin r → ℝ) {d : ℕ} (hd : d < r * (r - 1) / 2) :
    iteratedDeriv d (fun t => Matrix.det (Matrix.of fun i j : Fin r => f i (x j * t))) 0 = 0 := by
  have hdet_eq : (fun t => Matrix.det (Matrix.of fun i j : Fin r => f i (x j * t))) =
      fun t => ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin r, f (σ j) (x j * t) := by
    ext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  -- Move iteratedDeriv inside finite sum and scalar multiplication!
  have hsmul_deriv : ∀ (c : ℝ) (F : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) F →
      iteratedDeriv d (fun t => c * F t) 0 = c * iteratedDeriv d F 0 := by
    intro c F hF
    exact iteratedDeriv_const_mul (n := d) (x := (0 : ℝ)) c (hF.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  rw [iteratedDeriv_finset_sum Finset.univ (fun (σ : Equiv.Perm (Fin r)) (t : ℝ) =>
        (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin r, f (σ j) (x j * t)) d 0]
  · have hstep1 : ∀ σ : Equiv.Perm (Fin r),
        iteratedDeriv d (fun t => (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin r, f (σ j) (x j * t)) 0 =
        (Equiv.Perm.sign σ : ℝ) * iteratedDeriv d (fun t => ∏ j : Fin r, f (σ j) (x j * t)) 0 :=
      fun σ => hsmul_deriv _ _ (contDiff_finset_prod_fun Finset.univ _ fun j _ => (hf (σ j)).comp (contDiff_const.mul contDiff_id))
    simp_rw [hstep1]
    have hprod_step : ∀ σ : Equiv.Perm (Fin r),
        iteratedDeriv d (fun t => ∏ j : Fin r, f (σ j) (x j * t)) 0 =
        ∑ w : Fin d → Fin r,
          (∏ j : Fin r, (x j) ^ ((Finset.univ.filter (fun a : Fin d => w a = j)).card)) *
          (∏ j : Fin r, iteratedDeriv ((Finset.univ.filter (fun a : Fin d => w a = j)).card) (f (σ j)) 0) := by
      intro σ
      rw [iteratedDeriv_finset_prod_univ (fun j t => f (σ j) (x j * t))
            (fun j => (hf (σ j)).comp (contDiff_const.mul contDiff_id))]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [iteratedDeriv_comp_mul (f (σ j)) (hf (σ j)) (x j), mul_zero]
    simp_rw [hprod_step, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro w _
    set m : Fin r → ℕ := fun j => (Finset.univ.filter (fun a : Fin d => w a = j)).card
    have hsum_m : ∑ j : Fin r, m j = d := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa [m] using h1.symm
    obtain ⟨j1, j2, hj12, hm12⟩ := exists_eq_of_sum_lt_choose_two m (by omega)
    have hfact : ∑ σ : Equiv.Perm (Fin r),
        (Equiv.Perm.sign σ : ℝ) * ((∏ j : Fin r, (x j) ^ m j) * ∏ j : Fin r, iteratedDeriv (m j) (f (σ j)) 0) =
        (∏ j : Fin r, (x j) ^ m j) *
          Matrix.det (Matrix.of fun i j : Fin r => iteratedDeriv (m j) (f i) 0) := by
      rw [Matrix.det_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]; ring
    rw [hfact]
    have hdet0 : Matrix.det (Matrix.of fun i j : Fin r => iteratedDeriv (m j) (f i) 0) = 0 := by
      apply Matrix.det_zero_of_column_eq hj12
      intro i; simp [hm12]
    rw [hdet0, mul_zero]
  · intro σ _
    exact contDiff_const.mul (contDiff_finset_prod_fun Finset.univ _ fun j _ => (hf (σ j)).comp (contDiff_const.mul contDiff_id))

-- 5. Dividing out t^S: if t^S * Ψ(t) vanishes to order Θ at 0, then Ψ vanishes to order Θ - S at 0!
lemma iteratedDeriv_pow_zero (S j : ℕ) :
    iteratedDeriv j (fun t : ℝ => t ^ S) 0 = if j = S then (S.factorial : ℝ) else 0 := by
  have hgen : ∀ k t, iteratedDeriv k (fun u : ℝ => u ^ S) t = (S.descFactorial k : ℝ) * t ^ (S - k) := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [iteratedDeriv_succ, show iteratedDeriv k (fun u : ℝ => u ^ S) = fun u => (S.descFactorial k : ℝ) * u ^ (S - k) from funext ih]
      have hd : HasDerivAt (fun u : ℝ => (S.descFactorial k : ℝ) * u ^ (S - k))
          ((S.descFactorial k : ℝ) * ((S - k : ℕ) * t ^ (S - k - 1))) t :=
        (hasDerivAt_pow (S - k) t).const_mul _
      rw [hd.deriv, Nat.descFactorial_succ]
      push_cast
      have : S - (k + 1) = S - k - 1 := by omega
      rw [this]; ring
  rw [hgen j 0]
  by_cases hjS : j = S
  · subst hjS; simp [Nat.descFactorial_self]
  · rw [if_neg hjS]
    rcases lt_or_gt_of_ne hjS with hlt | hgt
    · rw [zero_pow (by omega), mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp

lemma iteratedDeriv_vanish_of_mul_pow {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) {S Θ : ℕ}
    (hvan : ∀ d < Θ, iteratedDeriv d (fun t => t ^ S * Ψ t) 0 = 0) :
    ∀ d < Θ - S, iteratedDeriv d Ψ 0 = 0 := by
  intro d hd
  have h0 := hvan (S + d) (by omega)
  have hleib := iteratedDeriv_fun_mul (n := S + d) (x := (0 : ℝ))
    ((contDiff_id.pow S).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (hΨ.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  change iteratedDeriv (S + d) (fun i => id i ^ S * Ψ i) 0 = 0 at h0
  rw [hleib] at h0
  have hid_eq : (fun x : ℝ => id x ^ S) = fun t : ℝ => t ^ S := rfl
  simp only [hid_eq] at h0
  rw [Finset.sum_eq_single S] at h0
  · rw [iteratedDeriv_pow_zero, if_pos rfl, Nat.add_sub_cancel_left] at h0
    have hch : ((S + d).choose S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hfac : (S.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero S)
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hch hfac)
  · intro i hi hiS
    rw [iteratedDeriv_pow_zero, if_neg hiS]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

-- 6. Real Taylor bound on |det(x_j^(k_i) * exp(l_i * x_j))|!
lemma abs_det_exp_le {r : ℕ} (k : Fin r → ℕ) (l x : Fin r → ℝ) {X_tilde C_max : ℝ}
    (hX : 0 ≤ X_tilde) (hx : ∀ j, |x j| ≤ X_tilde)
    (hC : (∑ i : Fin r, |l i|) * X_tilde ≤ C_max) :
    |Matrix.det (Matrix.of fun i j : Fin r => (x j) ^ (k i) * Real.exp (l i * x j))| ≤
      (r.factorial : ℝ) * X_tilde ^ (∑ i : Fin r, k i) *
        (C_max ^ (r * (r - 1) / 2 - ∑ i : Fin r, k i) /
          ((r * (r - 1) / 2 - ∑ i : Fin r, k i).factorial : ℝ)) *
        Real.exp C_max := by
  set S_K := ∑ i : Fin r, k i
  set N := r * (r - 1) / 2 - S_K
  have hC_nn : 0 ≤ C_max := le_trans (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hX) hC
  let Ψ : ℝ → ℝ := fun t =>
    Matrix.det (Matrix.of fun i j : Fin r => (x j) ^ (k i) * Real.exp (l i * x j * t))
  have hΨ_expand : ∀ t, Ψ t = ∑ σ : Equiv.Perm (Fin r),
      ((Equiv.Perm.sign σ : ℝ) * (∏ j : Fin r, (x j) ^ (k (σ j)))) *
      Real.exp ((∑ j : Fin r, l (σ j) * x j) * t) := by
    intro t
    simp only [Ψ, Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_mul, mul_assoc]
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ := by
    rw [show Ψ = fun t => ∑ σ : Equiv.Perm (Fin r),
      ((Equiv.Perm.sign σ : ℝ) * (∏ j : Fin r, (x j) ^ (k (σ j)))) *
      Real.exp ((∑ j : Fin r, l (σ j) * x j) * t) from funext hΨ_expand]
    exact ContDiff.sum fun σ _ => contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  -- Derivative of Ψ at any ξ ∈ [0, 1]!
  have hΨ_deriv_bound : ∀ (n : ℕ) (ξ : ℝ), 0 ≤ ξ → ξ ≤ 1 →
      |iteratedDeriv n Ψ ξ| ≤ (r.factorial : ℝ) * X_tilde ^ S_K * C_max ^ n * Real.exp C_max := by
    intro n ξ hξ0 hξ1
    have hder : iteratedDeriv n Ψ ξ = ∑ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℝ) * (∏ j : Fin r, (x j) ^ (k (σ j)))) *
        ((∑ j : Fin r, l (σ j) * x j) ^ n * Real.exp ((∑ j : Fin r, l (σ j) * x j) * ξ)) := by
      rw [show Ψ = fun t => ∑ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℝ) * (∏ j : Fin r, (x j) ^ (k (σ j)))) *
        Real.exp ((∑ j : Fin r, l (σ j) * x j) * t) from funext hΨ_expand]
      rw [iteratedDeriv_finset_sum Finset.univ (fun (σ : Equiv.Perm (Fin r)) (t : ℝ) =>
        ((Equiv.Perm.sign σ : ℝ) * (∏ j : Fin r, (x j) ^ (k (σ j)))) *
        Real.exp ((∑ j : Fin r, l (σ j) * x j) * t)) n ξ]
      · refine Finset.sum_congr rfl fun σ _ => ?_
        have hce : ContDiff ℝ (⊤ : ℕ∞) (fun t => Real.exp ((∑ j : Fin r, l (σ j) * x j) * t)) :=
          Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
        rw [iteratedDeriv_const_mul _ (hce.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), iteratedDeriv_exp_mul]
      · intro σ _; exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    rw [hder]
    have hterm_le : ∀ σ : Equiv.Perm (Fin r),
        |((Equiv.Perm.sign σ : ℝ) * (∏ j : Fin r, (x j) ^ (k (σ j)))) *
          ((∑ j : Fin r, l (σ j) * x j) ^ n * Real.exp ((∑ j : Fin r, l (σ j) * x j) * ξ))| ≤
        X_tilde ^ S_K * C_max ^ n * Real.exp C_max := by
      intro σ
      have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hprod_x : |∏ j : Fin r, (x j) ^ (k (σ j))| ≤ X_tilde ^ S_K := by
        rw [Finset.abs_prod]
        have hsum_k : ∑ j : Fin r, k (σ j) = S_K := Equiv.sum_comp σ k
        rw [← hsum_k, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod (fun j _ => abs_nonneg _) fun j _ => ?_
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx j) _
      have hCσ : |∑ j : Fin r, l (σ j) * x j| ≤ C_max := by
        calc |∑ j : Fin r, l (σ j) * x j|
            ≤ ∑ j : Fin r, |l (σ j) * x j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin r, |l (σ j)| * X_tilde := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
          _ = (∑ j : Fin r, |l (σ j)|) * X_tilde := (Finset.sum_mul _ _ _).symm
          _ = (∑ i : Fin r, |l i|) * X_tilde := by rw [Equiv.sum_comp σ (fun i => |l i|)]
          _ ≤ C_max := hC
      have hpow_C : |(∑ j : Fin r, l (σ j) * x j) ^ n| ≤ C_max ^ n := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hCσ n
      have hexp_C : |Real.exp ((∑ j : Fin r, l (σ j) * x j) * ξ)| ≤ Real.exp C_max := by
        rw [abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have h1 : (∑ j : Fin r, l (σ j) * x j) * ξ ≤ |(∑ j : Fin r, l (σ j) * x j) * ξ| := le_abs_self _
        rw [abs_mul, abs_of_nonneg hξ0] at h1
        nlinarith [abs_nonneg (∑ j : Fin r, l (σ j) * x j)]
      rw [abs_mul, abs_mul, abs_mul, hsign, one_mul]
      have h1 : |∏ j : Fin r, (x j) ^ k (σ j)| *
          (|(∑ j : Fin r, l (σ j) * x j) ^ n| * |Real.exp ((∑ j : Fin r, l (σ j) * x j) * ξ)|) ≤
          X_tilde ^ S_K * (C_max ^ n * Real.exp C_max) := by
        apply mul_le_mul hprod_x (mul_le_mul hpow_C hexp_C (abs_nonneg _) (pow_nonneg hC_nn n))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_nonneg hX S_K)
      linarith
    calc |∑ σ : Equiv.Perm (Fin r),
            ((Equiv.Perm.sign σ : ℝ) * (∏ j : Fin r, (x j) ^ (k (σ j)))) *
            ((∑ j : Fin r, l (σ j) * x j) ^ n * Real.exp ((∑ j : Fin r, l (σ j) * x j) * ξ))|
        ≤ ∑ σ : Equiv.Perm (Fin r),
            |((Equiv.Perm.sign σ : ℝ) * (∏ j : Fin r, (x j) ^ (k (σ j)))) *
            ((∑ j : Fin r, l (σ j) * x j) ^ n * Real.exp ((∑ j : Fin r, l (σ j) * x j) * ξ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), (X_tilde ^ S_K * C_max ^ n * Real.exp C_max) :=
          Finset.sum_le_sum fun σ _ => hterm_le σ
      _ = (r.factorial : ℝ) * X_tilde ^ S_K * C_max ^ n * Real.exp C_max := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]; ring
  -- Note Ψ 1 = det(x_j^(k_i) * exp(l_i * x_j))!
  have hΨ1 : Ψ 1 = Matrix.det (Matrix.of fun i j : Fin r => (x j) ^ (k i) * Real.exp (l i * x j)) := by
    simp [Ψ]
  rw [← hΨ1]
  -- Case N = 0 vs N >= 1!
  by_cases hN0 : N = 0
  · rw [hN0, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    have := hΨ_deriv_bound 0 1 (by norm_num) (le_refl 1)
    simpa using this
  · have hN1 : 1 ≤ N := by omega
    -- Show iteratedDeriv d Ψ 0 = 0 for all d < N!
    have hΦ_eq : (fun t => t ^ S_K * Ψ t) =
        fun t => Matrix.det (Matrix.of fun i j : Fin r => (x j * t) ^ (k i) * Real.exp (l i * (x j * t))) := by
      ext t
      rw [hΨ_expand t, Matrix.det_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib,
        mul_pow, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum, Equiv.sum_comp σ k]
      have hmul_sum : (∑ j : Fin r, l (σ j) * x j) * t = ∑ j : Fin r, l (σ j) * (x j * t) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul_sum]; ring
    have hΨ_van : ∀ d < N, iteratedDeriv d Ψ 0 = 0 := by
      apply iteratedDeriv_vanish_of_mul_pow hΨ_smooth (Θ := r * (r - 1) / 2)
      intro d hd
      rw [hΦ_eq]
      exact iteratedDeriv_det_eq_zero (fun i u => u ^ (k i) * Real.exp (l i * u))
        (fun i => (contDiff_id.pow (k i)).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
        x hd
    -- Apply Lagrange form of Taylor's theorem on [0, 1] at order N - 1!
    have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le (by norm_num)
    have huIoo : Set.uIoo (0 : ℝ) 1 = Set.Ioo 0 1 := Set.uIoo_of_le (by norm_num)
    have hiter_eq : ∀ (m : ℕ) (y : ℝ), y ∈ Set.Icc (0 : ℝ) 1 →
        iteratedDerivWithin m Ψ (Set.Icc 0 1) y = iteratedDeriv m Ψ y := fun m y hy =>
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
        (hΨ_smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hy
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange (f := Ψ) (x₀ := (0 : ℝ)) (x := (1 : ℝ))
      (n := N - 1) (by norm_num : (0 : ℝ) ≠ 1)
      ((hΨ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn)
      (by
        intro y hy
        rw [huIoo] at hy
        rw [huIcc]
        have hd_y : DifferentiableWithinAt ℝ (iteratedDeriv (N - 1) Ψ) (Set.Ioo 0 1) y :=
          ((contDiff_top_iteratedDeriv hΨ_smooth (N - 1)).differentiable (by simp) y).differentiableWithinAt
        rw [huIoo]
        exact hd_y.congr (fun z hz => hiter_eq (N - 1) z (Set.Ioo_subset_Icc_self hz))
          (hiter_eq (N - 1) y (Set.Ioo_subset_Icc_self hy)))
    rw [huIoo] at hξ_mem
    rw [huIcc] at hξ_eq
    have hpoly0 : taylorWithinEval Ψ (N - 1) (Set.Icc 0 1) 0 1 = 0 := by
      rw [taylor_within_apply]
      apply Finset.sum_eq_zero
      intro d hd
      have hdN : d < N := by rw [Finset.mem_range] at hd; omega
      rw [hiter_eq d 0 (by simp), hΨ_van d hdN]
      simp
    rw [hpoly0, sub_zero, sub_zero, one_pow, mul_one, Nat.sub_add_cancel hN1,
        hiter_eq N ξ (Set.Ioo_subset_Icc_self hξ_mem)] at hξ_eq
    rw [hξ_eq, abs_div, abs_of_pos (a := (N.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos N))]
    have hbound := hΨ_deriv_bound N ξ (le_of_lt hξ_mem.1) (le_of_lt hξ_mem.2)
    have hdiv := div_le_div_of_nonneg_right hbound (Nat.cast_nonneg N.factorial)
    linarith [show ((r.factorial : ℝ) * X_tilde ^ S_K * C_max ^ N * Real.exp C_max) / (N.factorial : ℝ) =
        (r.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N / (N.factorial : ℝ)) * Real.exp C_max by ring]

-- 7. Perturbation bound on |det(A + E)|!
lemma descFactorial_mul_sub_factorial {L q : ℕ} (hq : q ≤ L) :
    L.descFactorial q * (L - q).factorial = L.factorial := by
  induction q generalizing L with
  | zero => simp
  | succ q ih =>
    cases L with
    | zero => omega
    | succ L =>
      rw [Nat.succ_descFactorial_succ, Nat.succ_sub_succ, mul_assoc, ih (by omega), Nat.factorial_succ]

lemma sum_pow_card_univ {L : ℕ} (u : ℝ) :
    ∑ J : Finset (Fin L), u ^ J.card = (1 + u) ^ L := by
  have h1 : (1 + u) ^ L = ∏ _j : Fin L, (u + 1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_comm]
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp

lemma factorial_le_mul_pow_sub {a b : ℕ} (hab : a ≤ b) :
    (b.factorial : ℝ) ≤ (a.factorial : ℝ) * (b : ℝ) ^ (b - a) := by
  have hnat : b.factorial ≤ a.factorial * b ^ (b - a) := by
    suffices ∀ d, (a + d).factorial ≤ a.factorial * (a + d) ^ d by
      have h := this (b - a)
      rwa [Nat.add_sub_of_le hab] at h
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
      have h1 : (a + d) ^ d ≤ (a + d + 1) ^ d := Nat.pow_le_pow_left (by omega) d
      calc (a + d + 1) * (a + d).factorial
          ≤ (a + d + 1) * (a.factorial * (a + d) ^ d) := Nat.mul_le_mul_left _ ih
        _ ≤ (a + d + 1) * (a.factorial * (a + d + 1) ^ d) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
        _ = a.factorial * ((a + d + 1) ^ d * (a + d + 1)) := by ring
  exact_mod_cast hnat

lemma det_add_fiber_sum {L : ℕ} (A E : Matrix (Fin L) (Fin L) ℝ)
    (J : Finset (Fin L)) (ι : {j : Fin L // j ∈ J} ↪ Fin L)
    (eJ : Fin (L - J.card) ≃ {j : Fin L // j ∈ Jᶜ})
    (eI : Fin (L - J.card) ≃ {i : Fin L // i ∈ (Finset.univ.image ι)ᶜ}) :
    ∃ σ0 : Equiv.Perm (Fin L),
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin L) =>
            (⟨fun j : {j : Fin L // j ∈ J} => σ j.1, fun _ _ h => Subtype.ext (σ.injective h)⟩ :
              {j : Fin L // j ∈ J} ↪ Fin L) = ι),
          (Equiv.Perm.sign σ : ℝ) * ((∏ j ∈ J, E (σ j) j) * (∏ j ∈ Jᶜ, A (σ j) j)) =
        (Equiv.Perm.sign σ0 : ℝ) * (∏ j : {j : Fin L // j ∈ J}, E (ι j) j.1) *
          Matrix.det (Matrix.of fun a b : Fin (L - J.card) => A (eI a).1 (eJ b).1) := by
  classical
  let I : Finset (Fin L) := Finset.univ.image ι
  let r := L - J.card
  let restrict : Equiv.Perm (Fin L) → ({j : Fin L // j ∈ J} ↪ Fin L) :=
    fun σ => ⟨fun j => σ j.1, fun _ _ h => Subtype.ext (σ.injective h)⟩
  let σ0_fun : Fin L → Fin L := fun j =>
    if hj : j ∈ J then ι ⟨j, hj⟩ else (eI (eJ.symm ⟨j, Finset.mem_compl.mpr hj⟩)).1
  have hσ0_inj : Function.Injective σ0_fun := by
    intro j1 j2 heq
    dsimp only [σ0_fun] at heq
    split_ifs at heq with h1 h2 h2
    · exact congrArg Subtype.val (ι.injective heq)
    · exfalso
      have hmem : ι ⟨j1, h1⟩ ∈ I := Finset.mem_image.mpr ⟨⟨j1, h1⟩, Finset.mem_univ _, rfl⟩
      rw [heq] at hmem
      exact Finset.mem_compl.mp (eI (eJ.symm ⟨j2, Finset.mem_compl.mpr h2⟩)).2 hmem
    · exfalso
      have hmem : ι ⟨j2, h2⟩ ∈ I := Finset.mem_image.mpr ⟨⟨j2, h2⟩, Finset.mem_univ _, rfl⟩
      rw [← heq] at hmem
      exact Finset.mem_compl.mp (eI (eJ.symm ⟨j1, Finset.mem_compl.mpr h1⟩)).2 hmem
    · exact congrArg Subtype.val (eJ.symm.injective (eI.injective (Subtype.ext heq)))
  let σ0 : Equiv.Perm (Fin L) := Equiv.ofBijective σ0_fun (Finite.injective_iff_bijective.mp hσ0_inj)
  have hσ0_J : ∀ j (hj : j ∈ J), σ0 j = ι ⟨j, hj⟩ := fun j hj => by simp [σ0, σ0_fun, hj]
  have hσ0_Jc : ∀ a : Fin r, σ0 (eJ a).1 = (eI a).1 := fun a => by
    have hna : (eJ a).1 ∉ J := Finset.mem_compl.mp (eJ a).2
    simp [σ0, σ0_fun, hna]
  refine ⟨σ0, ?_⟩
  let liftTau : Equiv.Perm (Fin r) → Equiv.Perm (Fin L) :=
    fun τ => σ0 * Equiv.Perm.ofSubtype (eJ.permCongr τ)
  have hlift_J : ∀ (τ : Equiv.Perm (Fin r)) (j : Fin L) (hj : j ∈ J), liftTau τ j = ι ⟨j, hj⟩ := by
    intro τ j hj
    have hnot : j ∉ Jᶜ := fun hc => Finset.mem_compl.mp hc hj
    simp only [liftTau, Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem _ hnot, hσ0_J j hj]
  have hlift_in : ∀ τ : Equiv.Perm (Fin r), restrict (liftTau τ) = ι :=
    fun τ => Function.Embedding.ext fun ⟨j, hj⟩ => hlift_J τ j hj
  have hlift_Jc : ∀ (τ : Equiv.Perm (Fin r)) (a : Fin r), liftTau τ (eJ a).1 = (eI (τ a)).1 := by
    intro τ a
    simp only [liftTau, Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_coe,
      Equiv.permCongr_apply, Equiv.symm_apply_apply, hσ0_Jc]
  have hlift_sign : ∀ τ : Equiv.Perm (Fin r),
      Equiv.Perm.sign (liftTau τ) = Equiv.Perm.sign σ0 * Equiv.Perm.sign τ := by
    intro τ
    simp only [liftTau, map_mul, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]
  rw [Matrix.det_apply, Finset.mul_sum]
  symm
  apply Finset.sum_nbij liftTau
  · intro τ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_in τ⟩
  · intro τ1 _ τ2 _ h
    exact eJ.permCongr.injective (Equiv.Perm.ofSubtype_injective (mul_left_cancel h))
  · intro σ hσ
    have hσ_eq : restrict σ = ι := (Finset.mem_filter.mp hσ).2
    have hσ_J : ∀ j (hj : j ∈ J), σ j = ι ⟨j, hj⟩ := fun j hj => by
      have h := DFunLike.congr_fun hσ_eq ⟨j, hj⟩
      exact h
    have hfix : ∀ j ∈ J, (σ0⁻¹ * σ) j = j := fun j hj => by
      rw [Equiv.Perm.mul_apply, hσ_J j hj, ← hσ0_J j hj, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    have hmaps : ∀ j : {j : Fin L // j ∈ Jᶜ}, (σ0⁻¹ * σ) j.1 ∈ Jᶜ := by
      intro j
      rw [Finset.mem_compl]
      intro hmem
      have h1 := hfix ((σ0⁻¹ * σ) j.1) hmem
      exact Finset.mem_compl.mp j.2 ((σ0⁻¹ * σ).injective h1 ▸ hmem)
    let τc : Equiv.Perm {j : Fin L // j ∈ Jᶜ} :=
      Equiv.ofBijective (fun j => ⟨(σ0⁻¹ * σ) j.1, hmaps j⟩)
        (Finite.injective_iff_bijective.mp fun a b hab =>
          Subtype.ext ((σ0⁻¹ * σ).injective (congrArg Subtype.val hab)))
    have hτc_apply : ∀ j : {j : Fin L // j ∈ Jᶜ}, (τc j).1 = (σ0⁻¹ * σ) j.1 := fun _ => rfl
    refine ⟨eJ.symm.permCongr τc, Finset.mem_univ _, Equiv.ext fun j => ?_⟩
    by_cases hj : j ∈ J
    · rw [hlift_J _ j hj, hσ_J j hj]
    · have hjc : j ∈ Jᶜ := Finset.mem_compl.mpr hj
      have hpc : eJ.permCongr (eJ.symm.permCongr τc) = τc := by
        ext x; simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply, Equiv.symm_symm]
      change (σ0 * Equiv.Perm.ofSubtype (eJ.permCongr (eJ.symm.permCongr τc))) j = σ j
      rw [hpc, Equiv.Perm.mul_apply]
      have hsub : Equiv.Perm.ofSubtype τc j = (τc ⟨j, hjc⟩).1 :=
        Equiv.Perm.ofSubtype_apply_coe τc ⟨j, hjc⟩
      rw [hsub, hτc_apply, ← Equiv.Perm.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul]
  · intro τ _
    rw [hlift_sign τ]
    have hE_prod : ∏ j ∈ J, E (liftTau τ j) j = ∏ j : {j : Fin L // j ∈ J}, E (ι j) j.1 := by
      rw [← Finset.prod_coe_sort J (fun j => E (liftTau τ j) j)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hlift_J τ j.1 j.2]
    have hA_prod : ∏ j ∈ Jᶜ, A (liftTau τ j) j = ∏ b : Fin r, A (eI (τ b)).1 (eJ b).1 := by
      rw [← Finset.prod_coe_sort Jᶜ (fun j => A (liftTau τ j) j)]
      symm
      exact Fintype.prod_equiv eJ _ _ (fun b => by rw [hlift_Jc τ b])
    rw [hE_prod, hA_prod]
    simp only [Units.val_mul, Int.cast_mul, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
    ring

theorem abs_det_add_le {L : ℕ} (k : Fin L → ℕ) (l x : Fin L → ℝ)
    (E : Matrix (Fin L) (Fin L) ℝ) {X_tilde C_max δ : ℝ}
    (hX : 0 ≤ X_tilde) (hx : ∀ j, |x j| ≤ X_tilde)
    (hC_pos : 0 < C_max) (hC : (∑ i : Fin L, |l i|) * X_tilde ≤ C_max)
    (hδ : 0 ≤ δ)
    (hE : ∀ i j, |E i j| ≤ δ * X_tilde ^ (k i) * Real.exp (|l i| * X_tilde))
    (hk_half : ∀ i, 2 * k i + 1 ≤ L)
    (hCN : C_max ≤ ((L * (L - 1) / 2 - ∑ i : Fin L, k i : ℕ) : ℝ)) :
    |Matrix.det (Matrix.of fun i j : Fin L =>
        (x j) ^ (k i) * Real.exp (l i * x j) + E i j)| ≤
      (L.factorial : ℝ) * X_tilde ^ (∑ i : Fin L, k i) *
        (C_max ^ (L * (L - 1) / 2 - ∑ i : Fin L, k i) /
          ((L * (L - 1) / 2 - ∑ i : Fin L, k i).factorial : ℝ)) *
        Real.exp C_max *
        (1 + δ * (((L * (L - 1) / 2 - ∑ i : Fin L, k i : ℕ) : ℝ) / C_max) ^ L) ^ L := by
  classical
  set S_K := ∑ i : Fin L, k i
  set N0 := L * (L - 1) / 2 - S_K
  let A : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun i j => (x j) ^ (k i) * Real.exp (l i * x j)
  -- Expand det (A + E) = ∑ J : Finset (Fin L), ∑ σ : Perm (Fin L), sign σ * (∏ j ∈ J, E (σ j) j) * (∏ j ∉ J, A (σ j) j)
  have hdet_expand : Matrix.det (Matrix.of fun i j : Fin L => A i j + E i j) =
      ∑ J : Finset (Fin L), ∑ σ : Equiv.Perm (Fin L),
        (Equiv.Perm.sign σ : ℝ) * ((∏ j ∈ J, E (σ j) j) * (∏ j ∈ Jᶜ, A (σ j) j)) := by
    rw [Matrix.det_apply]
    simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
    have hprod_split : ∀ σ : Equiv.Perm (Fin L),
        (∏ j : Fin L, (A (σ j) j + E (σ j) j)) =
        ∑ J : Finset (Fin L), (∏ j ∈ J, E (σ j) j) * (∏ j ∈ Jᶜ, A (σ j) j) := by
      intro σ
      have h := Finset.prod_add (fun j : Fin L => E (σ j) j) (fun j : Fin L => A (σ j) j) Finset.univ
      rw [show (∏ j : Fin L, (A (σ j) j + E (σ j) j)) = ∏ j : Fin L, (E (σ j) j + A (σ j) j) by
            refine Finset.prod_congr rfl fun j _ => add_comm _ _, h]
      refine Finset.sum_congr rfl fun J _ => ?_
      congr 1
    calc ∑ σ : Equiv.Perm (Fin L), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin L, (A (σ j) j + E (σ j) j)
        = ∑ σ : Equiv.Perm (Fin L), ∑ J : Finset (Fin L),
            (Equiv.Perm.sign σ : ℝ) * ((∏ j ∈ J, E (σ j) j) * (∏ j ∈ Jᶜ, A (σ j) j)) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [hprod_split σ, Finset.mul_sum]
      _ = ∑ J : Finset (Fin L), ∑ σ : Equiv.Perm (Fin L),
            (Equiv.Perm.sign σ : ℝ) * ((∏ j ∈ J, E (σ j) j) * (∏ j ∈ Jᶜ, A (σ j) j)) := Finset.sum_comm
  -- For each J : Finset (Fin L), bound the inner sum over σ by grouping by ι : {j // j ∈ J} ↪ Fin L!
  have hJ_bound : ∀ J : Finset (Fin L),
      |∑ σ : Equiv.Perm (Fin L),
        (Equiv.Perm.sign σ : ℝ) * ((∏ j ∈ J, E (σ j) j) * (∏ j ∈ Jᶜ, A (σ j) j))| ≤
      (L.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) * Real.exp C_max *
        (δ * ((N0 : ℝ) / C_max) ^ L) ^ J.card := by
    intro J
    set q := J.card
    have hqL : q ≤ L := by simpa [q] using Finset.card_le_univ J
    set r := L - q
    let restrict : Equiv.Perm (Fin L) → ({j : Fin L // j ∈ J} ↪ Fin L) :=
      fun σ => ⟨fun j => σ j.1, fun a b h => Subtype.ext (σ.injective h)⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := restrict) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfiber_bound : ∀ ι : {j : Fin L // j ∈ J} ↪ Fin L,
        |∑ σ ∈ Finset.univ.filter (fun σ => restrict σ = ι),
          (Equiv.Perm.sign σ : ℝ) * ((∏ j ∈ J, E (σ j) j) * (∏ j ∈ Jᶜ, A (σ j) j))| ≤
        (r.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) * Real.exp C_max *
          (δ * ((N0 : ℝ) / C_max) ^ L) ^ q := by
      intro ι
      set I : Finset (Fin L) := Finset.univ.image ι
      have hI_card : I.card = q := by
        rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_coe]
      have hJc_card : Fintype.card {j : Fin L // j ∈ Jᶜ} = r := by
        rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
      have hIc_card : Fintype.card {i : Fin L // i ∈ Iᶜ} = r := by
        rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hI_card]
      obtain ⟨eJ⟩ : Nonempty (Fin r ≃ {j : Fin L // j ∈ Jᶜ}) := Fintype.card_eq.mp (by rw [Fintype.card_fin, hJc_card])
      obtain ⟨eI⟩ : Nonempty (Fin r ≃ {i : Fin L // i ∈ Iᶜ}) := Fintype.card_eq.mp (by rw [Fintype.card_fin, hIc_card])
      obtain ⟨σ0, hfiber_sum⟩ := det_add_fiber_sum A E J ι eJ eI
      rw [hfiber_sum, abs_mul, abs_mul]
      have hsign0 : |(Equiv.Perm.sign σ0 : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ0) with h | h <;> simp [h]
      rw [hsign0, one_mul]
      -- Bound |∏ j : J, E (ι j) j|!
      have hE_bound : |∏ j : {j : Fin L // j ∈ J}, E (ι j) j.1| ≤
          δ ^ q * X_tilde ^ (∑ i ∈ I, k i) * Real.exp ((∑ i ∈ I, |l i|) * X_tilde) := by
        rw [Finset.abs_prod]
        calc ∏ j : {j : Fin L // j ∈ J}, |E (ι j) j.1|
            ≤ ∏ j : {j : Fin L // j ∈ J}, (δ * X_tilde ^ (k (ι j)) * Real.exp (|l (ι j)| * X_tilde)) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hE (ι j) j.1)
          _ = (∏ _j : {j : Fin L // j ∈ J}, δ) * (∏ j : {j : Fin L // j ∈ J}, X_tilde ^ (k (ι j))) *
                (∏ j : {j : Fin L // j ∈ J}, Real.exp (|l (ι j)| * X_tilde)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          _ = δ ^ q * X_tilde ^ (∑ i ∈ I, k i) * Real.exp ((∑ i ∈ I, |l i|) * X_tilde) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
                  Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, ← Finset.sum_mul]
              have hsum_kI : ∑ j : {j : Fin L // j ∈ J}, k (ι j) = ∑ i ∈ I, k i :=
                (Finset.sum_image (f := k) (fun a _ b _ h => ι.injective h)).symm
              have hsum_lI : ∑ j : {j : Fin L // j ∈ J}, |l (ι j)| = ∑ i ∈ I, |l i| :=
                (Finset.sum_image (f := fun i => |l i|) (fun a _ b _ h => ι.injective h)).symm
              rw [hsum_kI, hsum_lI]
      -- Bound |det (A_{Iᶜ, Jᶜ})| via abs_det_exp_le!
      set C_I := (∑ i ∈ Iᶜ, |l i|) * X_tilde
      have hCI_eq : (∑ a : Fin r, |l (eI a).1|) * X_tilde = C_I := by
        congr 1
        rw [Fintype.sum_equiv eI _ (fun i : {i : Fin L // i ∈ Iᶜ} => |l i.1|) (fun _ => rfl),
            Finset.sum_coe_sort Iᶜ (fun i => |l i|)]
      have hSk_Ic : ∑ a : Fin r, k (eI a).1 = ∑ i ∈ Iᶜ, k i := by
        rw [Fintype.sum_equiv eI _ (fun i : {i : Fin L // i ∈ Iᶜ} => k i.1) (fun _ => rfl),
            Finset.sum_coe_sort Iᶜ k]
      have hdet_A := abs_det_exp_le (fun a => k (eI a).1) (fun a => l (eI a).1) (fun b => x (eJ b).1)
        hX (fun b => hx (eJ b).1) (le_of_eq hCI_eq)
      rw [hSk_Ic] at hdet_A
      set N_I := r * (r - 1) / 2 - ∑ i ∈ Iᶜ, k i
      -- Compare N_I and N0: N_I ≤ N0 and N0 - N_I ≤ q * L!
      have hsum_k_split : ∑ i ∈ I, k i + ∑ i ∈ Iᶜ, k i = S_K := Finset.sum_add_sum_compl I k
      have hsum_l_split : ∑ i ∈ I, |l i| + ∑ i ∈ Iᶜ, |l i| = ∑ i : Fin L, |l i| :=
        Finset.sum_add_sum_compl I (fun i => |l i|)
      have h2diff : L * (L - 1) = r * (r - 1) + q * (2 * L - q - 1) := by
        rcases eq_or_ne L 0 with rfl | hL0
        · have hq0 : q = 0 := by omega
          simp [hq0, r]
        · rcases eq_or_ne r 0 with hr0 | hr0
          · have hqeq : q = L := by omega
            rw [hr0, hqeq]
            have : 2 * L - L - 1 = L - 1 := by omega
            rw [this]; ring
          · zify [show 1 ≤ L by omega, show 1 ≤ r by omega,
                  show q ≤ 2 * L by omega, show 1 ≤ 2 * L - q by omega]
            have : (L : ℤ) = (r : ℤ) + (q : ℤ) := by omega
            rw [this]; ring
      have heven1 : 2 ∣ L * (L - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self L)
      have heven2 : 2 ∣ r * (r - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self r)
      have hhalf : L * (L - 1) / 2 - r * (r - 1) / 2 = q * (2 * L - q - 1) / 2 := by
        have hdiv : L * (L - 1) / 2 = r * (r - 1) / 2 + q * (2 * L - q - 1) / 2 := by omega
        omega
      have hNI_le_N0 : N_I ≤ N0 := by
        have hI_sum_le : 2 * ∑ i ∈ I, k i ≤ q * (L - 1) := by
          calc 2 * ∑ i ∈ I, k i = ∑ i ∈ I, (2 * k i) := Finset.mul_sum _ _ _
            _ ≤ ∑ _i ∈ I, (L - 1) := Finset.sum_le_sum fun i _ => by have := hk_half i; omega
            _ = q * (L - 1) := by rw [Finset.sum_const, hI_card, smul_eq_mul]
        have hq_ineq : q * (L - 1) ≤ q * (2 * L - q - 1) := Nat.mul_le_mul_left q (by omega)
        have hsum_le_diff : ∑ i ∈ I, k i ≤ L * (L - 1) / 2 - r * (r - 1) / 2 := by omega
        omega
      have hN0_sub_NI : N0 - N_I ≤ q * L := by
        have hq_le : q * (2 * L - q - 1) ≤ 2 * (q * L) := by
          have : 2 * L - q - 1 ≤ 2 * L := by omega
          calc q * (2 * L - q - 1) ≤ q * (2 * L) := Nat.mul_le_mul_left q this
            _ = 2 * (q * L) := by ring
        have hdiv_le : q * (2 * L - q - 1) / 2 ≤ q * L := by omega
        omega
      have hCI_le : C_I ≤ C_max := by
        calc C_I = (∑ i ∈ Iᶜ, |l i|) * X_tilde := rfl
          _ ≤ (∑ i : Fin L, |l i|) * X_tilde := by
              apply mul_le_mul_of_nonneg_right _ hX
              have : 0 ≤ ∑ i ∈ I, |l i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
              linarith
          _ ≤ C_max := hC
      have hCI_nn : 0 ≤ C_I := mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hX
      have hfrac_bound : C_I ^ N_I / (N_I.factorial : ℝ) ≤
          (C_max ^ N0 / (N0.factorial : ℝ)) * ((N0 : ℝ) / C_max) ^ (q * L) := by
        have hpow_le : C_I ^ N_I ≤ C_max ^ N_I := pow_le_pow_left₀ hCI_nn hCI_le N_I
        have hN0_fac_pos : (0 : ℝ) < (N0.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hNI_fac_pos : (0 : ℝ) < (N_I.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hfac_ratio : (N0.factorial : ℝ) ≤ (N_I.factorial : ℝ) * (N0 : ℝ) ^ (N0 - N_I) :=
          factorial_le_mul_pow_sub hNI_le_N0
        have h1le : (1 : ℝ) ≤ (N0 : ℝ) / C_max := (one_le_div hC_pos).mpr hCN
        have hpow_mono : ((N0 : ℝ) / C_max) ^ (N0 - N_I) ≤ ((N0 : ℝ) / C_max) ^ (q * L) :=
          pow_le_pow_right₀ h1le hN0_sub_NI
        have hC_split : C_max ^ N0 = C_max ^ N_I * C_max ^ (N0 - N_I) := by
          rw [← pow_add, Nat.add_sub_of_le hNI_le_N0]
        calc C_I ^ N_I / (N_I.factorial : ℝ)
            ≤ C_max ^ N_I / (N_I.factorial : ℝ) := div_le_div_of_nonneg_right hpow_le (le_of_lt hNI_fac_pos)
          _ = (C_max ^ N_I * (N0.factorial : ℝ)) / ((N_I.factorial : ℝ) * (N0.factorial : ℝ)) := by
              field_simp
          _ ≤ (C_max ^ N_I * ((N_I.factorial : ℝ) * (N0 : ℝ) ^ (N0 - N_I))) /
                ((N_I.factorial : ℝ) * (N0.factorial : ℝ)) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos hNI_fac_pos hN0_fac_pos))
              exact mul_le_mul_of_nonneg_left hfac_ratio (pow_nonneg (le_of_lt hC_pos) _)
          _ = (C_max ^ N0 / (N0.factorial : ℝ)) * ((N0 : ℝ) / C_max) ^ (N0 - N_I) := by
              rw [hC_split, div_pow]; field_simp
          _ ≤ (C_max ^ N0 / (N0.factorial : ℝ)) * ((N0 : ℝ) / C_max) ^ (q * L) := by
              apply mul_le_mul_of_nonneg_left hpow_mono
              exact div_nonneg (pow_nonneg (le_of_lt hC_pos) _) (le_of_lt hN0_fac_pos)
      -- Combine hE_bound, hdet_A, and hfrac_bound!
      have hprod_le := mul_le_mul hE_bound hdet_A (abs_nonneg _) (by positivity)
      calc |∏ j : {j : Fin L // j ∈ J}, E (ι j) j.1| *
              |Matrix.det (Matrix.of fun a b : Fin r => A (eI a).1 (eJ b).1)|
          ≤ (δ ^ q * X_tilde ^ (∑ i ∈ I, k i) * Real.exp ((∑ i ∈ I, |l i|) * X_tilde)) *
              ((r.factorial : ℝ) * X_tilde ^ (∑ i ∈ Iᶜ, k i) *
                (C_I ^ N_I / (N_I.factorial : ℝ)) * Real.exp C_I) := hprod_le
        _ = (r.factorial : ℝ) * (X_tilde ^ (∑ i ∈ I, k i) * X_tilde ^ (∑ i ∈ Iᶜ, k i)) *
              (C_I ^ N_I / (N_I.factorial : ℝ)) *
              (Real.exp ((∑ i ∈ I, |l i|) * X_tilde) * Real.exp C_I) * δ ^ q := by ring
        _ ≤ (r.factorial : ℝ) * X_tilde ^ S_K *
              ((C_max ^ N0 / (N0.factorial : ℝ)) * ((N0 : ℝ) / C_max) ^ (q * L)) *
              Real.exp C_max * δ ^ q := by
              rw [← pow_add, hsum_k_split, ← Real.exp_add, ← add_mul, hsum_l_split]
              have hexp_le : Real.exp ((∑ i : Fin L, |l i|) * X_tilde) ≤ Real.exp C_max :=
                Real.exp_le_exp.mpr hC
              have h1 : (r.factorial : ℝ) * X_tilde ^ S_K * (C_I ^ N_I / (N_I.factorial : ℝ)) ≤
                  (r.factorial : ℝ) * X_tilde ^ S_K *
                    ((C_max ^ N0 / (N0.factorial : ℝ)) * ((N0 : ℝ) / C_max) ^ (q * L)) :=
                mul_le_mul_of_nonneg_left hfrac_bound (by positivity)
              have h2 := mul_le_mul h1 hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
              exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hδ q)
        _ = (r.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) * Real.exp C_max *
              (δ * ((N0 : ℝ) / C_max) ^ L) ^ q := by
              rw [mul_pow, ← pow_mul, mul_comm L q]; ring
    -- Sum hfiber_bound over all ι : {j // j ∈ J} ↪ Fin L!
    calc |∑ ι : {j : Fin L // j ∈ J} ↪ Fin L,
            ∑ σ ∈ Finset.univ.filter (fun σ => restrict σ = ι),
              (Equiv.Perm.sign σ : ℝ) * ((∏ j ∈ J, E (σ j) j) * (∏ j ∈ Jᶜ, A (σ j) j))|
        ≤ ∑ ι : {j : Fin L // j ∈ J} ↪ Fin L,
            |∑ σ ∈ Finset.univ.filter (fun σ => restrict σ = ι),
              (Equiv.Perm.sign σ : ℝ) * ((∏ j ∈ J, E (σ j) j) * (∏ j ∈ Jᶜ, A (σ j) j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ι : {j : Fin L // j ∈ J} ↪ Fin L,
            ((r.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) * Real.exp C_max *
              (δ * ((N0 : ℝ) / C_max) ^ L) ^ q) :=
          Finset.sum_le_sum fun ι _ => hfiber_bound ι
      _ = ((L.descFactorial q * r.factorial : ℕ) : ℝ) * X_tilde ^ S_K *
            (C_max ^ N0 / (N0.factorial : ℝ)) * Real.exp C_max *
            (δ * ((N0 : ℝ) / C_max) ^ L) ^ q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring
      _ = (L.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) * Real.exp C_max *
            (δ * ((N0 : ℝ) / C_max) ^ L) ^ q := by
          rw [descFactorial_mul_sub_factorial hqL]
  -- Finally sum hJ_bound over all J : Finset (Fin L)!
  rw [show Matrix.of (fun i j : Fin L => (x j) ^ (k i) * Real.exp (l i * x j) + E i j) =
        Matrix.of (fun i j : Fin L => A i j + E i j) from rfl, hdet_expand]
  calc |∑ J : Finset (Fin L), ∑ σ : Equiv.Perm (Fin L),
          (Equiv.Perm.sign σ : ℝ) * ((∏ j ∈ J, E (σ j) j) * (∏ j ∈ Jᶜ, A (σ j) j))|
      ≤ ∑ J : Finset (Fin L), |∑ σ : Equiv.Perm (Fin L),
          (Equiv.Perm.sign σ : ℝ) * ((∏ j ∈ J, E (σ j) j) * (∏ j ∈ Jᶜ, A (σ j) j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ J : Finset (Fin L),
          ((L.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) * Real.exp C_max *
            (δ * ((N0 : ℝ) / C_max) ^ L) ^ J.card) :=
        Finset.sum_le_sum fun J _ => hJ_bound J
    _ = (L.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) * Real.exp C_max *
          ∑ J : Finset (Fin L), (δ * ((N0 : ℝ) / C_max) ^ L) ^ J.card := (Finset.mul_sum _ _ _).symm
    _ = (L.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) * Real.exp C_max *
          (1 + δ * ((N0 : ℝ) / C_max) ^ L) ^ L := by rw [sum_pow_card_univ]

end OMA.A265402.Step5

-- ==================== Step5b_Contra.lean ====================

namespace OMA.A265402.Step5b

-- Helper exponential and factorial inequalities on ℝ!
lemma exp_one_bounds : (2718 / 1000 : ℝ) < Real.exp 1 ∧ Real.exp 1 < (27183 / 10000 : ℝ) := by
  constructor
  · linarith [Real.exp_one_gt_d9]
  · linarith [Real.exp_one_lt_d9]

lemma log_thirteen_gt : (5 / 2 : ℝ) < Real.log (13 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp (5 / 2 : ℝ) ^ 2 = (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : (Real.exp 1) ^ 5 < (13 : ℝ) ^ 2 := by
    have he := exp_one_bounds.2
    calc (Real.exp 1) ^ 5 < (27183 / 10000 : ℝ) ^ 5 :=
          pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
      _ < (13 : ℝ) ^ 2 := by norm_num
  nlinarith [Real.exp_pos (5 / 2 : ℝ)]

lemma log_30M_gt_17 : (17 : ℝ) < Real.log (30000000 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 17 = (Real.exp 1) ^ 17 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  calc (Real.exp 1) ^ 17 < (27183 / 10000 : ℝ) ^ 17 :=
        pow_lt_pow_left₀ exp_one_bounds.2 (le_of_lt (Real.exp_pos 1)) (by norm_num)
    _ < (30000000 : ℝ) := by norm_num

lemma log_eleven_lt : Real.log (11 : ℝ) < (12 / 5 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 : Real.exp (12 / 5 : ℝ) ^ 5 = (Real.exp 1) ^ 12 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : (11 : ℝ) ^ 5 < (Real.exp 1) ^ 12 := by
    calc (11 : ℝ) ^ 5 < (2718 / 1000 : ℝ) ^ 12 := by norm_num
      _ < (Real.exp 1) ^ 12 := pow_lt_pow_left₀ exp_one_bounds.1 (by norm_num) (by norm_num)
  by_contra hle
  push Not at hle
  have hpow : Real.exp (12 / 5 : ℝ) ^ 5 ≤ (11 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 5
  linarith

lemma log_two_div_seven_lt : Real.log (2 / 7 : ℝ) < -(5 / 4 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hinv : Real.exp (5 / 4 : ℝ) < 7 / 2 := by
    have h1 : Real.exp (5 / 4 : ℝ) ^ 4 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h2 : (Real.exp 1) ^ 5 < (7 / 2 : ℝ) ^ 4 := by
      calc (Real.exp 1) ^ 5 < (27183 / 10000 : ℝ) ^ 5 :=
            pow_lt_pow_left₀ exp_one_bounds.2 (le_of_lt (Real.exp_pos 1)) (by norm_num)
        _ < (7 / 2 : ℝ) ^ 4 := by norm_num
    by_contra hle
    push Not at hle
    have hpow : (7 / 2 : ℝ) ^ 4 ≤ Real.exp (5 / 4 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hle 4
    linarith
  rw [Real.exp_neg]
  rw [show (2 / 7 : ℝ) = (7 / 2 : ℝ)⁻¹ by norm_num]
  exact inv_strictAnti₀ (Real.exp_pos _) hinv

lemma exp_ge_288_mul_pow_four {t : ℝ} (ht : 17 ≤ t) :
    (288 : ℝ) * t ^ 4 ≤ Real.exp t := by
  set u := t - 17
  have hu : 0 ≤ u := by linarith
  have hsum : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  have hpoly : (t / 17) ^ 4 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by
    have ht_eq : t = 17 + u := by simp [u]
    rw [ht_eq]
    have h1 : ((17 + u) / 17) ^ 4 =
        1 + 4 / 17 * u + 6 / 289 * u ^ 2 + 4 / 4913 * u ^ 3 + 1 / 83521 * u ^ 4 := by ring
    rw [h1]
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu 3
    have hu4 : 0 ≤ u ^ 4 := pow_nonneg hu 4
    linarith
  have hexp17 : (288 : ℝ) * 17 ^ 4 ≤ Real.exp 17 := by
    have h1 : Real.exp 17 = (Real.exp 1) ^ 17 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc (288 : ℝ) * 17 ^ 4 ≤ (2718 / 1000 : ℝ) ^ 17 := by norm_num
      _ ≤ (Real.exp 1) ^ 17 := pow_le_pow_left₀ (by norm_num) (le_of_lt exp_one_bounds.1) 17
  have hsplit : Real.exp t = Real.exp 17 * Real.exp u := by
    rw [← Real.exp_add]; congr 1; simp [u]
  rw [hsplit]
  calc (288 : ℝ) * t ^ 4 = ((288 : ℝ) * 17 ^ 4) * (t / 17) ^ 4 := by ring
    _ ≤ Real.exp 17 * Real.exp u :=
        mul_le_mul hexp17 (le_trans hpoly hsum) (by positivity) (le_of_lt (Real.exp_pos 17))

lemma factorial_ge_pow_div_exp (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
  have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
    calc (n : ℝ) ^ n / (n.factorial : ℝ)
        ≤ ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i => (n : ℝ) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
      _ ≤ Real.exp (n : ℝ) := hsum
  have hexp_pow : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul]; simp
  rw [hexp_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at hterm
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) n)]
  linarith

lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  have h1 := factorial_ge_pow_div_exp n
  have hpos : 0 < ((n : ℝ) / Real.exp 1) ^ n := pow_pos (div_pos (by exact_mod_cast hn) (Real.exp_pos 1)) n
  have hlog := Real.log_le_log hpos h1
  rw [Real.log_pow, Real.log_div (by positivity) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at hlog
  linarith

lemma sum_log_factorial_ge (K : ℕ) (hK : 1 ≤ K) :
    ((K * (K - 1) : ℕ) : ℝ) / 2 * Real.log (K : ℝ) - ((K * (K - 1) : ℕ) : ℝ) ≤
      ∑ k : Fin K, Real.log (k.1.factorial : ℝ) := by
  -- Use k * log(K) - k * log(k) = k * log(K/k) ≤ k * (K/k - 1) = K - k for 1 ≤ k < K!
  have hterm : ∀ k : Fin K,
      (k.1 : ℝ) * Real.log (K : ℝ) - (K : ℝ) ≤ Real.log (k.1.factorial : ℝ) := by
    intro k
    rcases eq_or_ne k.1 0 with hk0 | hk0
    · simp [hk0]
    · have hk1 : 1 ≤ k.1 := by omega
      have hfk := log_factorial_ge k.1 hk1
      have hlog_le : Real.log ((K : ℝ) / (k.1 : ℝ)) ≤ (K : ℝ) / (k.1 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by exact_mod_cast hK) (by exact_mod_cast hk1))
      have hk_pos : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast hk1
      have hmul : (k.1 : ℝ) * Real.log ((K : ℝ) / (k.1 : ℝ)) ≤ (K : ℝ) - (k.1 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hk_pos)
        have hEq : (k.1 : ℝ) * ((K : ℝ) / (k.1 : ℝ) - 1) = (K : ℝ) - (k.1 : ℝ) := by field_simp
        linarith
      rw [Real.log_div (by positivity) (ne_of_gt hk_pos)] at hmul
      linarith
  have hsum_k : ∑ k : Fin K, (k.1 : ℝ) = ((K * (K - 1) : ℕ) : ℝ) / 2 := by
    have hnat : 2 * ∑ k ∈ Finset.range K, k = K * (K - 1) := by
      have := Finset.sum_range_id_mul_two K
      linarith
    have hfin : ∑ k : Fin K, (k.1 : ℝ) = ∑ k ∈ Finset.range K, (k : ℝ) := Fin.sum_univ_eq_sum_range _ K
    rw [hfin]
    have hcast : (2 : ℝ) * ∑ k ∈ Finset.range K, (k : ℝ) = ((K * (K - 1) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul]
      exact_mod_cast hnat
    linarith
  have hterm' : ∀ k : Fin K,
      (k.1 : ℝ) * Real.log (K : ℝ) - (if k.1 = 0 then 0 else (K : ℝ)) ≤ Real.log (k.1.factorial : ℝ) := by
    intro k
    by_cases hk0 : k.1 = 0
    · simp [hk0]
    · rw [if_neg hk0]; exact hterm k
  have hsum_if : ∑ k : Fin K, (if k.1 = 0 then (0 : ℝ) else (K : ℝ)) = ((K * (K - 1) : ℕ) : ℝ) := by
    have hfin : ∑ k : Fin K, (if k.1 = 0 then (0 : ℝ) else (K : ℝ)) =
        ∑ k ∈ Finset.range K, (if k = 0 then (0 : ℝ) else (K : ℝ)) :=
      Fin.sum_univ_eq_sum_range (fun k => if k = 0 then (0 : ℝ) else (K : ℝ)) K
    rw [hfin]
    cases K with
    | zero => omega
    | succ K' =>
      rw [Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Nat.add_sub_cancel]
      push_cast; ring
  calc ((K * (K - 1) : ℕ) : ℝ) / 2 * Real.log (K : ℝ) - ((K * (K - 1) : ℕ) : ℝ)
      = (∑ k : Fin K, (k.1 : ℝ)) * Real.log (K : ℝ) -
          ∑ k : Fin K, (if k.1 = 0 then (0 : ℝ) else (K : ℝ)) := by rw [hsum_k, hsum_if]
    _ = ∑ k : Fin K, ((k.1 : ℝ) * Real.log (K : ℝ) - (if k.1 = 0 then (0 : ℝ) else (K : ℝ))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_mul]
    _ ≤ ∑ k : Fin K, Real.log (k.1.factorial : ℝ) := Finset.sum_le_sum fun k _ => hterm' k

lemma factorial_le_pow (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  have hnat : n.factorial ≤ n ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left _ (le_trans ih (Nat.pow_le_pow_left (Nat.le_succ n) n))
  exact_mod_cast hnat

lemma one_add_inv_pow_le_exp {L : ℕ} (hL : 1 ≤ L) :
    (1 + (L : ℝ)⁻¹) ^ L ≤ Real.exp 1 := by
  have h1 : 1 + (L : ℝ)⁻¹ ≤ Real.exp ((L : ℝ)⁻¹) := by
    linarith [Real.add_one_le_exp ((L : ℝ)⁻¹)]
  calc (1 + (L : ℝ)⁻¹) ^ L ≤ (Real.exp ((L : ℝ)⁻¹)) ^ L :=
        pow_le_pow_left₀ (by positivity) h1 L
    _ = Real.exp ((L : ℝ) * (L : ℝ)⁻¹) := by rw [← Real.exp_nat_mul]
    _ = Real.exp 1 := by rw [mul_inv_cancel₀ (by positivity)]

lemma abs_exp_sub_one_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.exp u - 1| ≤ 2 * |u| := by
  rw [abs_le] at hu ⊢
  constructor
  · have h1 := Real.add_one_le_exp u
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0]; linarith
    · rw [abs_of_neg h0]; linarith
  · have h1 := Real.add_one_le_exp (-u)
    have hpos : 0 < 1 - u := by linarith
    have hexp_le : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos u) hpos, ← Real.exp_neg]
      linarith
    rcases le_or_gt 0 u with h0 | h0
    · rw [abs_of_nonneg h0]
      have h2 : (1 - u)⁻¹ - 1 ≤ 2 * u := by
        rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' hpos]
        have : (1 - u) * (2 * u + 1) = 1 + u * (1 - 2 * u) := by ring
        nlinarith [mul_nonneg h0 (show 0 ≤ 1 - 2 * u by linarith)]
      linarith
    · rw [abs_of_neg h0]
      have hexp_le1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr (le_of_lt h0)
      linarith

-- Main parameter + contradiction theorems!
lemma two_log_basic_bounds {p q s1 s2 : ℕ}
    (hp : 13 ≤ p) (hpq : p < q) (heq : p + p ^ s1 = q + q ^ s2)
    (hL : (30000000 : ℝ) ≤ Real.log ((p + p ^ s1 : ℕ) : ℝ))
    (hqL : (q : ℝ) < Real.log ((p + p ^ s1 : ℕ) : ℝ)) :
    (5 / 2 : ℝ) < Real.log (p : ℝ) ∧
    Real.log (p : ℝ) < Real.log (q : ℝ) ∧
    Real.log (q : ℝ) < Real.log (Real.log ((p + p ^ s1 : ℕ) : ℝ)) ∧
    (17 : ℝ) < Real.log (Real.log ((p + p ^ s1 : ℕ) : ℝ)) ∧
    (Real.log ((p + p ^ s1 : ℕ) : ℝ) - 1) / Real.log (p : ℝ) < (s1 : ℝ) ∧
    (s1 : ℝ) < Real.log ((p + p ^ s1 : ℕ) : ℝ) / Real.log (p : ℝ) ∧
    (Real.log ((p + p ^ s1 : ℕ) : ℝ) - 1) / Real.log (q : ℝ) < (s2 : ℝ) ∧
    (s2 : ℝ) < Real.log ((p + p ^ s1 : ℕ) : ℝ) / Real.log (q : ℝ) ∧
    0 < (s1 : ℝ) * Real.log (p : ℝ) - (s2 : ℝ) * Real.log (q : ℝ) ∧
    (s1 : ℝ) * Real.log (p : ℝ) - (s2 : ℝ) * Real.log (q : ℝ) ≤
      2 * Real.log ((p + p ^ s1 : ℕ) : ℝ) * Real.exp (-Real.log ((p + p ^ s1 : ℕ) : ℝ)) := by
  set W : ℝ := ((p + p ^ s1 : ℕ) : ℝ)
  set L_prob : ℝ := Real.log W
  set lp : ℝ := Real.log (p : ℝ)
  set lq : ℝ := Real.log (q : ℝ)
  set lL : ℝ := Real.log L_prob
  set Λ : ℝ := (s1 : ℝ) * lp - (s2 : ℝ) * lq
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hL_pos : 0 < L_prob := by linarith
  have hW_pos : 0 < W := by
    change (0 : ℝ) < ((p + p ^ s1 : ℕ) : ℝ)
    exact_mod_cast (by omega : 0 < p + p ^ s1)
  have hlp : (5 / 2 : ℝ) < lp := lt_of_lt_of_le log_thirteen_gt
    (Real.log_le_log (by norm_num) (by exact_mod_cast hp))
  have hlp_lq : lp < lq := Real.log_lt_log hp_pos (by exact_mod_cast hpq)
  have hlq_lL : lq < lL := Real.log_lt_log hq_pos hqL
  have hlL : (17 : ℝ) < lL := lt_of_lt_of_le log_30M_gt_17 (Real.log_le_log (by norm_num) hL)
  have hW_eq_q : W = (q : ℝ) + (q : ℝ) ^ s2 := by
    have : ((p + p ^ s1 : ℕ) : ℝ) = ((q + q ^ s2 : ℕ) : ℝ) := by exact_mod_cast heq
    simpa [W] using this
  have hW_eq_p : W = (p : ℝ) + (p : ℝ) ^ s1 := by simp [W]
  have hW_exp : W = Real.exp L_prob := (Real.exp_log hW_pos).symm
  have hL_lt_W4 : L_prob < W / 4 := by
    rw [hW_exp]
    have h1 := Real.sum_le_exp_of_nonneg (le_of_lt hL_pos) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
    norm_num at h1
    nlinarith
  have hps1_gt : W / 2 < (p : ℝ) ^ s1 := by
    have hp_lt : (p : ℝ) < L_prob := lt_trans (by exact_mod_cast hpq) hqL
    linarith
  have hqs2_gt : W / 2 < (q : ℝ) ^ s2 := by linarith
  have hps1_lt : (p : ℝ) ^ s1 < W := by linarith
  have hqs2_lt : (q : ℝ) ^ s2 < W := by linarith
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [exp_one_bounds.1]
  have hs1_lo : (L_prob - 1) / lp < (s1 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]
    have hlog := Real.log_lt_log (by linarith) hps1_gt
    rw [Real.log_div (ne_of_gt hW_pos) (by norm_num), Real.log_pow] at hlog
    linarith
  have hs1_hi : (s1 : ℝ) < L_prob / lp := by
    rw [lt_div_iff₀ (by linarith)]
    have hlog := Real.log_lt_log (by positivity) hps1_lt
    rw [Real.log_pow] at hlog
    exact hlog
  have hs2_lo : (L_prob - 1) / lq < (s2 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]
    have hlog := Real.log_lt_log (by linarith) hqs2_gt
    rw [Real.log_div (ne_of_gt hW_pos) (by norm_num), Real.log_pow] at hlog
    linarith
  have hs2_hi : (s2 : ℝ) < L_prob / lq := by
    rw [lt_div_iff₀ (by linarith)]
    have hlog := Real.log_lt_log (by positivity) hqs2_lt
    rw [Real.log_pow] at hlog
    exact hlog
  have hps1_gt_qs2 : (q : ℝ) ^ s2 < (p : ℝ) ^ s1 := by
    have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
    linarith
  have hΛ_pos : 0 < Λ := by
    have hlog := Real.log_lt_log (by positivity) hps1_gt_qs2
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hΛ_le : Λ ≤ 2 * L_prob * Real.exp (-L_prob) := by
    have hΛ_eq : Λ = Real.log ((p : ℝ) ^ s1 / (q : ℝ) ^ s2) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [hΛ_eq]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (p : ℝ) ^ s1) (by positivity : (0 : ℝ) < (q : ℝ) ^ s2))
    have hdiff : (p : ℝ) ^ s1 / (q : ℝ) ^ s2 - 1 = ((q : ℝ) - (p : ℝ)) / (q : ℝ) ^ s2 := by
      have : (p : ℝ) ^ s1 - (q : ℝ) ^ s2 = (q : ℝ) - (p : ℝ) := by linarith
      field_simp; linarith
    rw [hdiff] at h1
    have h2 : ((q : ℝ) - (p : ℝ)) / (q : ℝ) ^ s2 ≤ L_prob / (W / 2) := by
      apply div_le_div₀ (le_of_lt hL_pos) (by linarith) (by positivity) (le_of_lt hqs2_gt)
    have h3 : L_prob / (W / 2) = 2 * L_prob * Real.exp (-L_prob) := by
      rw [hW_exp, Real.exp_neg]; field_simp
    linarith
  exact ⟨hlp, hlp_lq, hlq_lL, hlL, hs1_lo, hs1_hi, hs2_lo, hs2_hi, hΛ_pos, hΛ_le⟩

theorem two_log_side_bounds {p q s1 s2 m M K Rh Sh L N0 : ℕ}
    {L_prob lp lq lL X_max X_tilde C_max Λ δ : ℝ}
    (hp : 13 ≤ p) (hpq : p < q) (heq : p + p ^ s1 = q + q ^ s2)
    (hL_eq : L_prob = Real.log ((p + p ^ s1 : ℕ) : ℝ))
    (hL : (30000000 : ℝ) ≤ L_prob) (hqL : (q : ℝ) < L_prob)
    (hlp_eq : lp = Real.log (p : ℝ)) (hlq_eq : lq = Real.log (q : ℝ)) (hlL_eq : lL = Real.log L_prob)
    (hm_eq : m = Nat.ceil ((56 / 100 : ℝ) * lL))
    (hM_eq : M = 2 * m + 1)
    (hK_eq : K = Nat.ceil (61 * (M : ℝ) * lp * lq) + 5 * M * Nat.ceil lq)
    (hRh_eq : Rh = Nat.ceil ((K : ℝ) / (11 * lp)) + M)
    (hSh_eq : Sh = Nat.ceil ((K : ℝ) / (11 * lq)) + M)
    (hL_prod : L = K * M) (hN0_eq : N0 = K * K * M * m)
    (hXmax_eq : X_max = (Rh : ℝ) * lp + (Sh : ℝ) * lq)
    (hXtilde_eq : X_tilde = X_max + 1)
    (hCmax_eq : C_max = (K : ℝ) * (m : ℝ) * ((m + 1 : ℕ) : ℝ) * X_tilde)
    (hΛ_eq : Λ = (s1 : ℝ) * lp - (s2 : ℝ) * lq)
    (hδ_eq : δ = 2 * (m : ℝ) * ((Sh : ℝ) / (s2 : ℝ)) * Λ) :
    (1 ≤ K ∧ 10 ≤ m ∧ 2 * Rh + 1 ≤ s1 ∧
      (M - 1) ^ 2 < M * M ∧ 2 * (K - 1) * M < (2 * Rh + 2 - M) * (2 * Sh + 2 - M) ∧
      M + (2 * Rh + 2 - M) ≤ 2 * Rh + 2 ∧ M + (2 * Sh + 2 - M) ≤ 2 * Sh + 2 ∧
      0 < Λ ∧ (Sh : ℝ) / (s2 : ℝ) * Λ ≤ 1 ∧ (m : ℝ) * ((Sh : ℝ) / (s2 : ℝ)) * Λ ≤ 1 / 2 ∧
      0 < C_max ∧ C_max ≤ (N0 : ℝ)) ∧
    ((5 / 2 : ℝ) < lp ∧ lp < lq ∧ lq < lL ∧ (17 : ℝ) < lL ∧
      (56 / 100 : ℝ) * lL ≤ (m : ℝ) ∧ (s2 : ℝ) < L_prob / lq ∧ 0 < (s2 : ℝ) ∧
      (L : ℝ) ≤ L_prob ∧ 300 * lL ≤ (K : ℝ) ∧
      0 < X_tilde ∧ X_tilde ≤ (1 / 5 : ℝ) * (K : ℝ) ∧
      C_max / (N0 : ℝ) ≤ (11 / 105 : ℝ) ∧ δ * ((N0 : ℝ) / C_max) ^ L ≤ ((L : ℝ))⁻¹) := by
  obtain ⟨hlp, hlp_lq, hlq_lL, hlL, hs1_lo, hs1_hi, hs2_lo, hs2_hi, hΛ_pos, hΛ_le⟩ :=
    two_log_basic_bounds hp hpq heq (hL_eq ▸ hL) (hL_eq ▸ hqL)
  simp only [← hL_eq, ← hlp_eq, ← hlq_eq, ← hlL_eq] at hlp hlp_lq hlq_lL hlL hs1_lo hs1_hi hs2_lo hs2_hi hΛ_pos hΛ_le
  rw [← hΛ_eq] at hΛ_pos hΛ_le
  have hL_pos : 0 < L_prob := by linarith
  have hlp_pos : 0 < lp := by linarith
  have hlq_pos : 0 < lq := by linarith
  have hlL_pos : 0 < lL := by linarith
  have hm_ge_real : (56 / 100 : ℝ) * lL ≤ (m : ℝ) := by rw [hm_eq]; exact Nat.le_ceil _
  have hm_lt_real : (m : ℝ) < (56 / 100 : ℝ) * lL + 1 := by rw [hm_eq]; exact Nat.ceil_lt_add_one (by positivity)
  have hm_ge10 : 10 ≤ m := by
    have : (9 : ℝ) < (m : ℝ) := by linarith
    have : 9 < m := by exact_mod_cast this
    omega
  have hM_ge21 : 21 ≤ M := by omega
  have hM21 : (21 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge21
  have hM_real : (M : ℝ) = 2 * (m : ℝ) + 1 := by rw [hM_eq]; push_cast; ring
  have hM_ge_lL : (112 / 100 : ℝ) * lL + 1 ≤ (M : ℝ) := by linarith
  have hM_le_lL : (M : ℝ) ≤ (130 / 100 : ℝ) * lL := by linarith
  have hK_cast : (K : ℝ) = ((Nat.ceil (61 * (M : ℝ) * lp * lq) : ℕ) : ℝ) + 5 * (M : ℝ) * ((Nat.ceil lq : ℕ) : ℝ) := by
    rw [hK_eq]; push_cast; ring
  have hK_ge_real : 61 * (M : ℝ) * lp * lq + 5 * (M : ℝ) * lq ≤ (K : ℝ) := by
    have h1 : 61 * (M : ℝ) * lp * lq ≤ ((Nat.ceil (61 * (M : ℝ) * lp * lq) : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : lq ≤ ((Nat.ceil lq : ℕ) : ℝ) := Nat.le_ceil _
    nlinarith only [hK_cast, h1, h2, hM21]
  have hK_ge_6000 : (6000 : ℝ) ≤ (K : ℝ) := by
    have h1 : (25 / 4 : ℝ) ≤ lp * lq := by nlinarith only [hlp, hlp_lq]
    have h2 : (21 : ℝ) * (25 / 4 : ℝ) ≤ (M : ℝ) * (lp * lq) := by nlinarith only [hM21, h1]
    nlinarith only [hK_ge_real, h2, hM21, hlq_pos]
  have hK_ge_300lL : 300 * lL ≤ (K : ℝ) := by
    have h1 : (25 / 4 : ℝ) ≤ lp * lq := by nlinarith only [hlp, hlp_lq]
    have h2 : (112 / 100 : ℝ) * lL * (25 / 4 : ℝ) ≤ (M : ℝ) * (lp * lq) := by
      nlinarith only [hM_ge_lL, h1, hlL_pos]
    nlinarith only [hK_ge_real, h2, hM21, hlq_pos]
  have hK_ge1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := by linarith only [hK_ge_6000]
    exact_mod_cast this
  have hK_le_real : (K : ℝ) ≤ 64 * (M : ℝ) * lp * lq := by
    have h1 : ((Nat.ceil (61 * (M : ℝ) * lp * lq) : ℕ) : ℝ) < 61 * (M : ℝ) * lp * lq + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : ((Nat.ceil lq : ℕ) : ℝ) < lq + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : 5 * (M : ℝ) * (lq + 1) + 1 ≤ 3 * (M : ℝ) * lp * lq := by
      have ha : (5 / 2 : ℝ) * lq < lp * lq := by nlinarith only [hlp, hlq_pos]
      have hb : (15 / 2 : ℝ) * (M : ℝ) * lq ≤ 3 * (M : ℝ) * (lp * lq) := by nlinarith only [ha, hM21]
      nlinarith only [hb, hM21, hlp, hlp_lq]
    nlinarith only [hK_cast, h1, h2, h3, hM21]
  have hK_le_lL2 : (K : ℝ) ≤ 64 * (M : ℝ) * lL ^ 2 := by
    have h1 : lp * lq ≤ lL ^ 2 := by nlinarith only [hlp_pos, hlq_pos, hlp_lq, hlq_lL]
    nlinarith only [hK_le_real, h1, hM21]
  have hL_cast : (L : ℝ) = (K : ℝ) * (M : ℝ) := by rw [hL_prod]; push_cast; ring
  have hL_le_lL4 : (L : ℝ) ≤ 109 * lL ^ 4 := by
    rw [hL_cast]
    have hM2 : (M : ℝ) ^ 2 ≤ (169 / 100 : ℝ) * lL ^ 2 := by nlinarith only [hM_le_lL, hM21, hlL_pos]
    have h1 : (K : ℝ) * (M : ℝ) ≤ 64 * (M : ℝ) ^ 2 * lL ^ 2 := by nlinarith only [hK_le_lL2, hM21]
    nlinarith only [h1, hM2, sq_nonneg lL]
  have hexp_lL : (288 : ℝ) * lL ^ 4 ≤ L_prob := by
    have h := exp_ge_288_mul_pow_four (le_of_lt hlL)
    rw [hlL_eq, Real.exp_log hL_pos] at h
    rwa [← hlL_eq] at h
  have hL_le_Lprob : (L : ℝ) ≤ L_prob := by
    linarith only [hL_le_lL4, hexp_lL, pow_nonneg (le_of_lt hlL_pos) 4]
  have hRh_cast : (Rh : ℝ) = ((Nat.ceil ((K : ℝ) / (11 * lp)) : ℕ) : ℝ) + (M : ℝ) := by rw [hRh_eq]; push_cast; ring
  have hSh_cast : (Sh : ℝ) = ((Nat.ceil ((K : ℝ) / (11 * lq)) : ℕ) : ℝ) + (M : ℝ) := by rw [hSh_eq]; push_cast; ring
  have hRh_ge : (K : ℝ) / (11 * lp) + (M : ℝ) ≤ (Rh : ℝ) := by
    rw [hRh_cast]; linarith only [Nat.le_ceil ((K : ℝ) / (11 * lp))]
  have hRh_lt : (Rh : ℝ) < (K : ℝ) / (11 * lp) + (M : ℝ) + 1 := by
    rw [hRh_cast]; linarith only [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (K : ℝ) / (11 * lp) by positivity)]
  have hSh_ge : (K : ℝ) / (11 * lq) + (M : ℝ) ≤ (Sh : ℝ) := by
    rw [hSh_cast]; linarith only [Nat.le_ceil ((K : ℝ) / (11 * lq))]
  have hSh_lt : (Sh : ℝ) < (K : ℝ) / (11 * lq) + (M : ℝ) + 1 := by
    rw [hSh_cast]; linarith only [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (K : ℝ) / (11 * lq) by positivity)]
  have hXmax_ge : (2 / 11 : ℝ) * (K : ℝ) ≤ X_max := by
    have h1 : (K : ℝ) / 11 ≤ (Rh : ℝ) * lp := by
      have hm := mul_le_mul_of_nonneg_right hRh_ge (le_of_lt hlp_pos)
      have hdiv : (K : ℝ) / (11 * lp) * lp = (K : ℝ) / 11 := by field_simp
      nlinarith only [hm, hdiv, hM21, hlp_pos]
    have h2 : (K : ℝ) / 11 ≤ (Sh : ℝ) * lq := by
      have hm := mul_le_mul_of_nonneg_right hSh_ge (le_of_lt hlq_pos)
      have hdiv : (K : ℝ) / (11 * lq) * lq = (K : ℝ) / 11 := by field_simp
      nlinarith only [hm, hdiv, hM21, hlq_pos]
    linarith only [hXmax_eq, h1, h2]
  have hXtilde_pos : 0 < X_tilde := by linarith only [hXtilde_eq, hXmax_ge, hK_ge_6000]
  have hXtilde_le : X_tilde ≤ (1 / 5 : ℝ) * (K : ℝ) := by
    have h1 : (Rh : ℝ) * lp < (K : ℝ) / 11 + ((M : ℝ) + 1) * lp := by
      have hm := mul_lt_mul_of_pos_right hRh_lt hlp_pos
      have hdiv : (K : ℝ) / (11 * lp) * lp = (K : ℝ) / 11 := by field_simp
      nlinarith only [hm, hdiv]
    have h2 : (Sh : ℝ) * lq < (K : ℝ) / 11 + ((M : ℝ) + 1) * lq := by
      have hm := mul_lt_mul_of_pos_right hSh_lt hlq_pos
      have hdiv : (K : ℝ) / (11 * lq) * lq = (K : ℝ) / 11 := by field_simp
      nlinarith only [hm, hdiv]
    have hK_ge_Mlq : (152 : ℝ) * (M : ℝ) * lq ≤ (K : ℝ) := by
      have ha : (5 / 2 : ℝ) * lq < lp * lq := by nlinarith only [hlp, hlq_pos]
      nlinarith only [hK_ge_real, ha, hM21, hlq_pos]
    have hrem : ((M : ℝ) + 1) * (lp + lq) + 1 ≤ (11 / 5 : ℝ) * (M : ℝ) * lq := by
      nlinarith only [hM21, hlp, hlp_lq]
    linarith only [hXtilde_eq, hXmax_eq, h1, h2, hK_ge_Mlq, hrem]
  have h2Rh_le_s1 : 2 * Rh + 1 ≤ s1 := by
    have hRh_le : (Rh : ℝ) ≤ 7 * (M : ℝ) * lq := by
      have h1 : (K : ℝ) / (11 * lp) ≤ (64 / 11 : ℝ) * (M : ℝ) * lq := by
        rw [div_le_iff₀ (by positivity)]
        have : (64 / 11 : ℝ) * (M : ℝ) * lq * (11 * lp) = 64 * (M : ℝ) * lp * lq := by ring
        linarith only [hK_le_real, this]
      nlinarith only [hRh_lt, h1, hM21, hlp, hlp_lq]
    have h2Rh_real : ((2 * Rh + 1 : ℕ) : ℝ) < (s1 : ℝ) := by
      have h1 : ((2 * Rh + 1 : ℕ) : ℝ) = 2 * (Rh : ℝ) + 1 := by push_cast; ring
      rw [h1]
      have h2 : (2 * (Rh : ℝ) + 1) * lp ≤ 15 * (M : ℝ) * lL ^ 2 := by
        have ha : lp * lq ≤ lL ^ 2 := by nlinarith only [hlp_pos, hlq_pos, hlp_lq, hlq_lL]
        have hb : (2 * (Rh : ℝ) + 1) * lp ≤ (14 * (M : ℝ) * lq + 1) * lp := by nlinarith only [hRh_le, hlp_pos]
        have hc : lp ≤ (M : ℝ) * lL ^ 2 := by nlinarith only [hM21, hlp_lq, hlq_lL, hlL]
        nlinarith only [ha, hb, hc, hM21]
      have h3 : 15 * (M : ℝ) * lL ^ 2 ≤ 20 * lL ^ 3 := by
        have ha : (M : ℝ) * lL ^ 2 ≤ (130 / 100 : ℝ) * lL ^ 3 := by nlinarith only [hM_le_lL, sq_nonneg lL]
        linarith only [ha, pow_nonneg (le_of_lt hlL_pos) 3]
      have h4 : 20 * lL ^ 3 < L_prob - 1 := by
        have ha : lL ^ 3 * 17 ≤ lL ^ 4 := by nlinarith only [hlL, pow_nonneg (le_of_lt hlL_pos) 3]
        have hlL3 : (1 : ℝ) ≤ lL ^ 3 := one_le_pow₀ (by linarith only [hlL])
        linarith only [hexp_lL, ha, hlL3]
      have h5 : 2 * (Rh : ℝ) + 1 < (L_prob - 1) / lp := by
        rw [lt_div_iff₀ hlp_pos]; linarith only [h2, h3, h4]
      linarith only [h5, hs1_lo]
    have : 2 * Rh + 1 < s1 := by exact_mod_cast h2Rh_real
    omega
  have hRS1 : (M - 1) ^ 2 < M * M := by rw [sq]; exact Nat.mul_lt_mul'' (by omega) (by omega)
  have hRS2 : 2 * (K - 1) * M < (2 * Rh + 2 - M) * (2 * Sh + 2 - M) := by
    have hR2_ge : (2 * (K : ℝ) / (11 * lp)) < ((2 * Rh + 2 - M : ℕ) : ℝ) := by
      have hle : M ≤ 2 * Rh + 2 := by omega
      have hdiv : 2 * ((K : ℝ) / (11 * lp)) = 2 * (K : ℝ) / (11 * lp) := by ring
      rw [Nat.cast_sub hle]; push_cast; linarith only [hRh_ge, hM21, hdiv]
    have hS2_ge : (2 * (K : ℝ) / (11 * lq)) < ((2 * Sh + 2 - M : ℕ) : ℝ) := by
      have hle : M ≤ 2 * Sh + 2 := by omega
      have hdiv : 2 * ((K : ℝ) / (11 * lq)) = 2 * (K : ℝ) / (11 * lq) := by ring
      rw [Nat.cast_sub hle]; push_cast; linarith only [hSh_ge, hM21, hdiv]
    have hprod_gt : (2 * (K : ℝ) / (11 * lp)) * (2 * (K : ℝ) / (11 * lq)) <
        (((2 * Rh + 2 - M) * (2 * Sh + 2 - M) : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_lt_mul'' hR2_ge hS2_ge (by positivity) (by positivity)
    have hK2 : 2 * (K : ℝ) * (M : ℝ) ≤ (2 * (K : ℝ) / (11 * lp)) * (2 * (K : ℝ) / (11 * lq)) := by
      have hlhs : (2 * (K : ℝ) / (11 * lp)) * (2 * (K : ℝ) / (11 * lq)) =
          4 * (K : ℝ) * (K : ℝ) / (121 * lp * lq) := by ring
      rw [hlhs, le_div_iff₀ (by positivity)]
      have h1 : 2 * (K : ℝ) * (M : ℝ) * (121 * lp * lq) = 242 * (K : ℝ) * ((M : ℝ) * lp * lq) := by ring
      have hK61 : 61 * (M : ℝ) * lp * lq ≤ (K : ℝ) := by
        have hpos5 : (0 : ℝ) < 5 * (M : ℝ) * lq := mul_pos (by linarith only [hM21]) hlq_pos
        linarith only [hK_ge_real, hpos5]
      have h2 : 4 * (K : ℝ) * (61 * (M : ℝ) * lp * lq) ≤ 4 * (K : ℝ) * (K : ℝ) :=
        mul_le_mul_of_nonneg_left hK61 (by linarith only [hK_ge_6000])
      have h3 : (0 : ℝ) ≤ (K : ℝ) * ((M : ℝ) * lp * lq) := by positivity
      linarith only [h1, h2, h3]
    have hsub : ((2 * (K - 1) * M : ℕ) : ℝ) ≤ 2 * (K : ℝ) * (M : ℝ) := by
      have : 2 * (K - 1) * M ≤ 2 * K * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 2 (Nat.sub_le K 1))
      exact_mod_cast this
    have hlt_real : ((2 * (K - 1) * M : ℕ) : ℝ) < (((2 * Rh + 2 - M) * (2 * Sh + 2 - M) : ℕ) : ℝ) := by
      linarith only [hsub, hK2, hprod_gt]
    exact_mod_cast hlt_real
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hC_pos : 0 < C_max := by rw [hCmax_eq]; positivity
  have hN0_cast : (N0 : ℝ) = (K : ℝ) * (K : ℝ) * (M : ℝ) * (m : ℝ) := by rw [hN0_eq]; push_cast; ring
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by rw [hN0_cast]; positivity
  have hC_div_N0 : C_max / (N0 : ℝ) = (((m : ℝ) + 1) / (M : ℝ)) * (X_tilde / (K : ℝ)) := by
    rw [hCmax_eq, hN0_cast]; push_cast; field_simp
  have hC_div_N0_ge : (1 / 11 : ℝ) ≤ C_max / (N0 : ℝ) := by
    rw [hC_div_N0]
    have h1 : (1 / 2 : ℝ) ≤ ((m : ℝ) + 1) / (M : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hM_real]
    have h2 : (2 / 11 : ℝ) ≤ X_tilde / (K : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hXtilde_eq, hXmax_ge]
    calc (1 / 11 : ℝ) = (1 / 2 : ℝ) * (2 / 11 : ℝ) := by norm_num
      _ ≤ (((m : ℝ) + 1) / (M : ℝ)) * (X_tilde / (K : ℝ)) := mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hC_div_N0_le : C_max / (N0 : ℝ) ≤ (11 / 105 : ℝ) := by
    rw [hC_div_N0]
    have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge10
    have h1 : ((m : ℝ) + 1) / (M : ℝ) ≤ (11 / 21 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith only [hM_real, hm10]
    have h2 : X_tilde / (K : ℝ) ≤ (1 / 5 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith only [hXtilde_le]
    calc (((m : ℝ) + 1) / (M : ℝ)) * (X_tilde / (K : ℝ))
        ≤ (11 / 21 : ℝ) * (1 / 5 : ℝ) := mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = (11 / 105 : ℝ) := by norm_num
  have hCN : C_max ≤ (N0 : ℝ) := by
    have := (div_le_iff₀ hN0_pos).mp hC_div_N0_le
    linarith only [this, hN0_pos]
  have hN0_div_C_le : (N0 : ℝ) / C_max ≤ 11 := by
    rw [div_le_iff₀ hC_pos]
    have := (le_div_iff₀ hN0_pos).mp hC_div_N0_ge
    linarith only [this]
  have hs2_pos : (0 : ℝ) < (s2 : ℝ) := by
    have : 0 < (L_prob - 1) / lq := div_pos (by linarith only [hL]) hlq_pos
    linarith only [this, hs2_lo]
  have hs2_ge : L_prob / (2 * lL) ≤ (s2 : ℝ) := by
    have h1 : L_prob / (2 * lL) ≤ (L_prob - 1) / lq := by
      rw [div_le_div_iff₀ (by positivity) hlq_pos]
      nlinarith only [hlq_lL, hlL, hL]
    linarith only [h1, hs2_lo]
  have hSh_le_L : (Sh : ℝ) ≤ (L : ℝ) := by
    have h1 : (K : ℝ) / (11 * lq) ≤ (K : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hK_pos_real, hlp, hlp_lq]
    nlinarith only [hSh_lt, h1, hL_cast, hM21, hK_ge_6000]
  have hm_le_L : (m : ℝ) ≤ (L : ℝ) := by
    nlinarith only [hM_real, hL_cast, hK_ge_6000, hm_pos_real]
  have hδ_le : δ ≤ 8 * lL * (L : ℝ) ^ 2 * Real.exp (-L_prob) := by
    have hSh_s2 : (Sh : ℝ) / (s2 : ℝ) ≤ (L : ℝ) / (L_prob / (2 * lL)) :=
      div_le_div₀ (by positivity) hSh_le_L (by positivity) hs2_ge
    rw [hδ_eq]
    calc 2 * (m : ℝ) * ((Sh : ℝ) / (s2 : ℝ)) * Λ
        ≤ 2 * (L : ℝ) * ((L : ℝ) / (L_prob / (2 * lL))) * (2 * L_prob * Real.exp (-L_prob)) := by
          have h2m : 2 * (m : ℝ) * ((Sh : ℝ) / (s2 : ℝ)) ≤ 2 * (L : ℝ) * ((L : ℝ) / (L_prob / (2 * lL))) :=
            mul_le_mul (by linarith only [hm_le_L]) hSh_s2 (by positivity) (by positivity)
          exact mul_le_mul h2m hΛ_le (le_of_lt hΛ_pos) (by positivity)
      _ = 8 * lL * (L : ℝ) ^ 2 * Real.exp (-L_prob) := by field_simp; ring
  have hL_pos_real : (0 : ℝ) < (L : ℝ) := by rw [hL_cast]; positivity
  have hpert_le : δ * ((N0 : ℝ) / C_max) ^ L ≤ ((L : ℝ))⁻¹ := by
    have h1 : δ * ((N0 : ℝ) / C_max) ^ L * (L : ℝ) ≤ 1 := by
      calc δ * ((N0 : ℝ) / C_max) ^ L * (L : ℝ)
          ≤ (8 * lL * (L : ℝ) ^ 2 * Real.exp (-L_prob)) * (11 : ℝ) ^ L * (L : ℝ) := by
            have hpow : ((N0 : ℝ) / C_max) ^ L ≤ (11 : ℝ) ^ L := pow_le_pow_left₀ (by positivity) hN0_div_C_le L
            have hmul := mul_le_mul hδ_le hpow (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hmul (le_of_lt hL_pos_real)
        _ = (8 * lL * (L : ℝ) ^ 3) * (11 : ℝ) ^ L * Real.exp (-L_prob) := by ring
        _ ≤ Real.exp (5 * lL) * Real.exp ((12 / 5 : ℝ) * (L : ℝ)) * Real.exp (-L_prob) := by
            have ha : 8 * lL * (L : ℝ) ^ 3 ≤ Real.exp (5 * lL) := by
              have h8 : (8 : ℝ) * lL ≤ Real.exp (2 * lL) := by
                have h2 : (8 : ℝ) * lL ≤ L_prob := by
                  have hlL3 : (1 : ℝ) ≤ lL ^ 3 := one_le_pow₀ (by linarith only [hlL])
                  nlinarith only [hexp_lL, hlL3, hlL_pos]
                have h3 : L_prob = Real.exp lL := by rw [hlL_eq, Real.exp_log hL_pos]
                have h4 : Real.exp lL ≤ Real.exp (2 * lL) := Real.exp_le_exp.mpr (by linarith only [hlL_pos])
                linarith only [h2, h3, h4]
              have hL3 : (L : ℝ) ^ 3 ≤ Real.exp (3 * lL) := by
                have : (L : ℝ) ^ 3 ≤ L_prob ^ 3 := pow_le_pow_left₀ (by positivity) hL_le_Lprob 3
                have h3 : L_prob ^ 3 = Real.exp (3 * lL) := by
                  rw [show (3 : ℝ) * lL = (3 : ℕ) * lL by norm_num, Real.exp_nat_mul, hlL_eq, Real.exp_log hL_pos]
                linarith only [this, h3]
              calc 8 * lL * (L : ℝ) ^ 3 ≤ Real.exp (2 * lL) * Real.exp (3 * lL) :=
                    mul_le_mul h8 hL3 (by positivity) (le_of_lt (Real.exp_pos _))
                _ = Real.exp (5 * lL) := by rw [← Real.exp_add]; congr 1; ring
            have hb : (11 : ℝ) ^ L ≤ Real.exp ((12 / 5 : ℝ) * (L : ℝ)) := by
              have h11 : (11 : ℝ) ≤ Real.exp (12 / 5 : ℝ) := le_of_lt ((Real.log_lt_iff_lt_exp (by norm_num)).mp log_eleven_lt)
              calc (11 : ℝ) ^ L ≤ (Real.exp (12 / 5 : ℝ)) ^ L := pow_le_pow_left₀ (by norm_num) h11 L
                _ = Real.exp ((12 / 5 : ℝ) * (L : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
            have hab := mul_le_mul ha hb (by positivity) (le_of_lt (Real.exp_pos _))
            exact mul_le_mul_of_nonneg_right hab (le_of_lt (Real.exp_pos _))
        _ = Real.exp (5 * lL + (12 / 5 : ℝ) * (L : ℝ) - L_prob) := by
            rw [← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
        _ ≤ Real.exp 0 := by
            apply Real.exp_le_exp.mpr
            have hlL3 : (17 : ℝ) ^ 3 ≤ lL ^ 3 := pow_le_pow_left₀ (by norm_num) (le_of_lt hlL) 3
            have hlL4 : (17 : ℝ) ^ 3 * lL ≤ lL ^ 4 := by nlinarith only [hlL3, hlL_pos]
            linarith only [hL_le_lL4, hexp_lL, hlL4]
        _ = 1 := Real.exp_zero
    rw [inv_eq_one_div, le_div_iff₀ hL_pos_real]
    exact h1
  have hη_le : (m : ℝ) * ((Sh : ℝ) / (s2 : ℝ)) * Λ ≤ 1 / 2 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by nlinarith only [hL_cast, hK_ge_6000, hM21]
    have hpow1 : (1 : ℝ) ≤ ((N0 : ℝ) / C_max) ^ L :=
      one_le_pow₀ ((one_le_div hC_pos).mpr hCN)
    have hδ_nn : 0 ≤ δ := by rw [hδ_eq]; positivity
    have hδ_le1 : δ ≤ 1 := by
      have hinv_le1 : ((L : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      have : δ ≤ δ * ((N0 : ℝ) / C_max) ^ L := le_mul_of_one_le_right hδ_nn hpow1
      linarith only [this, hpert_le, hinv_le1]
    linarith only [hδ_le1, show δ = 2 * ((m : ℝ) * ((Sh : ℝ) / (s2 : ℝ)) * Λ) by rw [hδ_eq]; ring]
  have hShΛ_le1 : (Sh : ℝ) / (s2 : ℝ) * Λ ≤ 1 := by
    have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge10
    nlinarith only [hη_le, hm10, show (0 : ℝ) ≤ (Sh : ℝ) / (s2 : ℝ) * Λ by positivity]
  exact ⟨⟨hK_ge1, hm_ge10, h2Rh_le_s1, hRS1, hRS2, by omega, by omega,
    hΛ_pos, hShΛ_le1, hη_le, hC_pos, hCN⟩,
    ⟨hlp, hlp_lq, hlq_lL, hlL, hm_ge_real, hs2_hi, hs2_pos, hL_le_Lprob, hK_ge_300lL,
      hXtilde_pos, hXtilde_le, hC_div_N0_le, hpert_le⟩⟩

theorem two_log_main_contra {s2 m M K L S_K N0 : ℕ}
    {L_prob lp lq lL X_max X_tilde C_max δ : ℝ}
    (hK_ge1 : 1 ≤ K) (hm_ge10 : 10 ≤ m) (hM_eq : M = 2 * m + 1)
    (hL_prod : L = K * M) (hS_K_eq : S_K = L * (K - 1) / 2) (hN0_eq : N0 = K * K * M * m)
    (hXtilde_eq : X_tilde = X_max + 1)
    (hL : (30000000 : ℝ) ≤ L_prob) (hlL_eq : lL = Real.log L_prob)
    (hlp : (5 / 2 : ℝ) < lp) (hlp_lq : lp < lq) (hlL : (17 : ℝ) < lL)
    (hm_ge_real : (56 / 100 : ℝ) * lL ≤ (m : ℝ))
    (hs2_hi : (s2 : ℝ) < L_prob / lq) (hs2_pos : (0 : ℝ) < (s2 : ℝ))
    (hL_le_Lprob : (L : ℝ) ≤ L_prob) (hK_ge_300lL : 300 * lL ≤ (K : ℝ))
    (hXtilde_pos : 0 < X_tilde) (hXtilde_le : X_tilde ≤ (1 / 5 : ℝ) * (K : ℝ))
    (hC_pos : 0 < C_max) (hC_div_N0_le : C_max / (N0 : ℝ) ≤ (11 / 105 : ℝ))
    (hδ_nn : 0 ≤ δ) (hpert_le : δ * ((N0 : ℝ) / C_max) ^ L ≤ ((L : ℝ))⁻¹)
    (hineq : (1 : ℝ) ≤
      (Real.exp ((L : ℝ) * (m : ℝ) * X_max) / ((∏ k : Fin K, (k.1.factorial : ℝ)) ^ M)) *
      (((s2 : ℝ) / lp) ^ S_K *
        ((L.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) *
          Real.exp C_max * (1 + δ * ((N0 : ℝ) / C_max) ^ L) ^ L))) :
    False := by
  have hL_pos : 0 < L_prob := by linarith
  have hlp_pos : 0 < lp := by linarith
  have hlq_pos : 0 < lq := by linarith
  have hlL_pos : 0 < lL := by linarith
  have hM_ge21 : 21 ≤ M := by omega
  have hL_ge1 : 1 ≤ L := by rw [hL_prod]; exact Nat.mul_pos hK_ge1 (by omega)
  have hN0_ge1 : 1 ≤ N0 := by
    rw [hN0_eq]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK_ge1 hK_ge1) (by omega)) (by omega)
  have hL_cast : (L : ℝ) = (K : ℝ) * (M : ℝ) := by rw [hL_prod]; push_cast; ring
  have hN0_cast : (N0 : ℝ) = (K : ℝ) * (K : ℝ) * (M : ℝ) * (m : ℝ) := by rw [hN0_eq]; push_cast; ring
  have hL_pos_real : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_ge1
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast hN0_ge1
  have hpert_exp : (1 + δ * ((N0 : ℝ) / C_max) ^ L) ^ L ≤ Real.exp 1 := by
    calc (1 + δ * ((N0 : ℝ) / C_max) ^ L) ^ L
        ≤ (1 + (L : ℝ)⁻¹) ^ L := pow_le_pow_left₀ (by positivity) (by linarith) L
      _ ≤ Real.exp 1 := one_add_inv_pow_le_exp hL_ge1
  have hprod_fac_pos : 0 < (∏ k : Fin K, (k.1.factorial : ℝ)) ^ M :=
    pow_pos (Finset.prod_pos fun k _ => Nat.cast_pos.mpr (Nat.factorial_pos _)) M
  have hlog_ge0 : (0 : ℝ) ≤ Real.log ((Real.exp ((L : ℝ) * (m : ℝ) * X_max) / ((∏ k : Fin K, (k.1.factorial : ℝ)) ^ M)) *
      (((s2 : ℝ) / lp) ^ S_K *
        ((L.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) *
          Real.exp C_max * (1 + δ * ((N0 : ℝ) / C_max) ^ L) ^ L))) := by
    simpa [Real.log_one] using Real.log_le_log (by norm_num) hineq
  have hlog_expand :
      Real.log ((Real.exp ((L : ℝ) * (m : ℝ) * X_max) / ((∏ k : Fin K, (k.1.factorial : ℝ)) ^ M)) *
        (((s2 : ℝ) / lp) ^ S_K *
          ((L.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) *
            Real.exp C_max * (1 + δ * ((N0 : ℝ) / C_max) ^ L) ^ L))) =
      (L : ℝ) * (m : ℝ) * X_max - (M : ℝ) * ∑ k : Fin K, Real.log (k.1.factorial : ℝ) +
        (S_K : ℝ) * Real.log ((s2 : ℝ) * X_tilde / lp) +
        Real.log (L.factorial : ℝ) +
        (N0 : ℝ) * Real.log C_max - Real.log (N0.factorial : ℝ) +
        C_max + Real.log ((1 + δ * ((N0 : ℝ) / C_max) ^ L) ^ L) := by
    have hLfac_pos : (0 : ℝ) < (L.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hN0fac_pos : (0 : ℝ) < (N0.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hs2_lp_pos : (0 : ℝ) < (s2 : ℝ) / lp := div_pos hs2_pos hlp_pos
    have h1p_pos : (0 : ℝ) < (1 + δ * ((N0 : ℝ) / C_max) ^ L) ^ L :=
      pow_pos (by linarith only [mul_nonneg hδ_nn (pow_nonneg (div_nonneg (le_of_lt hN0_pos) (le_of_lt hC_pos)) L)]) L
    have hA_pos : 0 < Real.exp ((L : ℝ) * (m : ℝ) * X_max) / (∏ k : Fin K, (k.1.factorial : ℝ)) ^ M :=
      div_pos (Real.exp_pos _) hprod_fac_pos
    have hB1_pos : 0 < ((s2 : ℝ) / lp) ^ S_K := pow_pos hs2_lp_pos S_K
    have hB2_pos : 0 < (L.factorial : ℝ) * X_tilde ^ S_K := mul_pos hLfac_pos (pow_pos hXtilde_pos S_K)
    have hB3_pos : 0 < C_max ^ N0 / (N0.factorial : ℝ) := div_pos (pow_pos hC_pos N0) hN0fac_pos
    have hB4_pos : 0 < (L.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) := mul_pos hB2_pos hB3_pos
    have hB5_pos : 0 < (L.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) * Real.exp C_max :=
      mul_pos hB4_pos (Real.exp_pos _)
    have hB6_pos : 0 < (L.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) *
        Real.exp C_max * (1 + δ * ((N0 : ℝ) / C_max) ^ L) ^ L := mul_pos hB5_pos h1p_pos
    rw [Real.log_mul (ne_of_gt hA_pos) (ne_of_gt (mul_pos hB1_pos hB6_pos)),
        Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hprod_fac_pos),
        Real.log_exp, Real.log_pow,
        Real.log_prod (fun k _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
        Real.log_mul (ne_of_gt hB1_pos) (ne_of_gt hB6_pos),
        Real.log_mul (ne_of_gt hB5_pos) (ne_of_gt h1p_pos),
        Real.log_mul (ne_of_gt hB4_pos) (ne_of_gt (Real.exp_pos _)),
        Real.log_mul (ne_of_gt hB2_pos) (ne_of_gt hB3_pos),
        Real.log_mul (ne_of_gt hLfac_pos) (ne_of_gt (pow_pos hXtilde_pos S_K)),
        Real.log_div (ne_of_gt (pow_pos hC_pos N0)) (ne_of_gt hN0fac_pos),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
    have hcomb : (S_K : ℝ) * Real.log ((s2 : ℝ) / lp) + (S_K : ℝ) * Real.log X_tilde =
        (S_K : ℝ) * Real.log ((s2 : ℝ) * X_tilde / lp) := by
      rw [← mul_add, ← Real.log_mul (ne_of_gt hs2_lp_pos) (ne_of_gt hXtilde_pos)]
      congr 2; ring
    linarith only [hcomb]
  rw [hlog_expand] at hlog_ge0
  have hS_K_cast : (S_K : ℝ) = (M : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 2) := by
    have heven : 2 ∣ K * (K - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self K)
    have hnat : 2 * S_K = M * (K * (K - 1)) := by
      have h1 : L * (K - 1) = M * (K * (K - 1)) := by rw [hL_prod]; ring
      have h2 : 2 ∣ M * (K * (K - 1)) := dvd_mul_of_dvd_right heven M
      rw [hS_K_eq, h1]
      omega
    have hcast : (2 : ℝ) * (S_K : ℝ) = (M : ℝ) * ((K * (K - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hsum_kfac := sum_log_factorial_ge K hK_ge1
  have hLfac_log : Real.log (L.factorial : ℝ) ≤ (L : ℝ) * Real.log (L : ℝ) := by
    calc Real.log (L.factorial : ℝ) ≤ Real.log ((L : ℝ) ^ L) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) (factorial_le_pow L)
      _ = (L : ℝ) * Real.log (L : ℝ) := Real.log_pow _ _
  have hN0fac_log := log_factorial_ge N0 hN0_ge1
  have hpert_log : Real.log ((1 + δ * ((N0 : ℝ) / C_max) ^ L) ^ L) ≤ 1 := by
    calc Real.log ((1 + δ * ((N0 : ℝ) / C_max) ^ L) ^ L) ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by positivity) hpert_exp
      _ = 1 := Real.log_exp 1
  have hcomb_S :
      -(M : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 2 * Real.log (K : ℝ) - ((K * (K - 1) : ℕ) : ℝ)) +
        (S_K : ℝ) * Real.log ((s2 : ℝ) * X_tilde / lp) ≤
      (K : ℝ) ^ 2 * (M : ℝ) * (lL / 2) := by
    have hratio_le : (s2 : ℝ) * X_tilde / ((K : ℝ) * lp) ≤ L_prob * Real.exp (-2) := by
      have h1 : (s2 : ℝ) * X_tilde / ((K : ℝ) * lp) ≤ (L_prob / lq) * ((1 / 5 : ℝ) * (K : ℝ)) / ((K : ℝ) * lp) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (le_of_lt hs2_hi) hXtilde_le (le_of_lt hXtilde_pos) (by positivity)
      have h2 : (L_prob / lq) * ((1 / 5 : ℝ) * (K : ℝ)) / ((K : ℝ) * lp) = L_prob / (5 * lp * lq) := by
        field_simp
      have h3 : L_prob / (5 * lp * lq) ≤ L_prob / (125 / 4 : ℝ) := by
        apply div_le_div_of_nonneg_left (le_of_lt hL_pos) (by norm_num)
        nlinarith
      have he2 : Real.exp 2 ≤ (125 / 4 : ℝ) := by
        have h1 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h1]
        calc (Real.exp 1) ^ 2 ≤ (27183 / 10000 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt exp_one_bounds.2) 2
          _ ≤ (125 / 4 : ℝ) := by norm_num
      have h4 : L_prob / (125 / 4 : ℝ) ≤ L_prob * Real.exp (-2) := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (le_of_lt hL_pos) (Real.exp_pos 2) he2
      linarith
    have hlog_ratio : Real.log ((s2 : ℝ) * X_tilde / lp) - Real.log (K : ℝ) ≤ lL - 2 := by
      rw [← Real.log_div (by positivity) (ne_of_gt hK_pos_real)]
      have hdiv_eq : ((s2 : ℝ) * X_tilde / lp) / (K : ℝ) = (s2 : ℝ) * X_tilde / ((K : ℝ) * lp) := by ring
      rw [hdiv_eq]
      calc Real.log ((s2 : ℝ) * X_tilde / ((K : ℝ) * lp))
          ≤ Real.log (L_prob * Real.exp (-2)) := Real.log_le_log (by positivity) hratio_le
        _ = lL - 2 := by rw [Real.log_mul (ne_of_gt hL_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp, hlL_eq]; ring
    have hKK1_le : ((K * (K - 1) : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 := by
      have : K * (K - 1) ≤ K * K := Nat.mul_le_mul_left K (Nat.sub_le K 1)
      have hcast : ((K * (K - 1) : ℕ) : ℝ) ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast this
      simpa [sq] using hcast
    rw [hS_K_cast]
    have hstep1 : -(M : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 2 * Real.log (K : ℝ) - ((K * (K - 1) : ℕ) : ℝ)) +
        (M : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 2) * Real.log ((s2 : ℝ) * X_tilde / lp) =
        (M : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 2) *
          (Real.log ((s2 : ℝ) * X_tilde / lp) - Real.log (K : ℝ) + 2) := by ring
    rw [hstep1]
    calc (M : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 2) *
            (Real.log ((s2 : ℝ) * X_tilde / lp) - Real.log (K : ℝ) + 2)
        ≤ (M : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 2) * lL := by
          apply mul_le_mul_of_nonneg_left (by linarith only [hlog_ratio]) (by positivity)
      _ ≤ (M : ℝ) * ((K : ℝ) ^ 2 / 2) * lL := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hlL_pos)
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hM_pos_real)
          linarith only [hKK1_le]
      _ = (K : ℝ) ^ 2 * (M : ℝ) * (lL / 2) := by ring
  have hN0_term : (N0 : ℝ) * Real.log C_max - ((N0 : ℝ) * Real.log (N0 : ℝ) - (N0 : ℝ)) ≤
      -(5 / 4 : ℝ) * (N0 : ℝ) := by
    have heC : Real.exp 1 * (C_max / (N0 : ℝ)) ≤ 2 / 7 := by
      calc Real.exp 1 * (C_max / (N0 : ℝ)) ≤ (27183 / 10000 : ℝ) * (11 / 105 : ℝ) :=
            mul_le_mul (le_of_lt exp_one_bounds.2) hC_div_N0_le (by positivity) (by norm_num)
        _ ≤ 2 / 7 := by norm_num
    have hlog_eC : Real.log (C_max / (N0 : ℝ)) + 1 ≤ -(5 / 4 : ℝ) := by
      have h1 : Real.log (Real.exp 1 * (C_max / (N0 : ℝ))) ≤ Real.log (2 / 7 : ℝ) :=
        Real.log_le_log (by positivity) heC
      rw [Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity), Real.log_exp] at h1
      linarith only [h1, log_two_div_seven_lt]
    have hlog_diff : Real.log C_max - Real.log (N0 : ℝ) = Real.log (C_max / (N0 : ℝ)) :=
      (Real.log_div (ne_of_gt hC_pos) (ne_of_gt hN0_pos)).symm
    have hrew : (N0 : ℝ) * Real.log C_max - ((N0 : ℝ) * Real.log (N0 : ℝ) - (N0 : ℝ)) =
        (N0 : ℝ) * (Real.log (C_max / (N0 : ℝ)) + 1) := by rw [← hlog_diff]; ring
    rw [hrew]
    calc (N0 : ℝ) * (Real.log (C_max / (N0 : ℝ)) + 1)
        ≤ (N0 : ℝ) * (-(5 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hlog_eC (le_of_lt hN0_pos)
      _ = -(5 / 4 : ℝ) * (N0 : ℝ) := by ring
  have hT1 : (L : ℝ) * (m : ℝ) * X_max ≤ (K : ℝ) ^ 2 * (M : ℝ) * ((1 / 5 : ℝ) * (m : ℝ)) := by
    rw [hL_cast]
    have hXmax_le : X_max ≤ (1 / 5 : ℝ) * (K : ℝ) := by linarith only [hXtilde_eq, hXtilde_le]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : (K : ℝ) * (M : ℝ) * (m : ℝ) * X_max ≤ (K : ℝ) * (M : ℝ) * (m : ℝ) * ((1 / 5 : ℝ) * (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hXmax_le (by positivity)
    linarith only [h1]
  have hT4 : (L : ℝ) * Real.log (L : ℝ) + 1 ≤ (K : ℝ) ^ 2 * (M : ℝ) * (1 / 100 : ℝ) := by
    have hlogL_le : Real.log (L : ℝ) ≤ lL := by rw [hlL_eq]; exact Real.log_le_log hL_pos_real hL_le_Lprob
    have hKM : (L : ℝ) * (Real.log (L : ℝ) + 1) ≤ (K : ℝ) ^ 2 * (M : ℝ) * (1 / 100 : ℝ) := by
      have h1 : Real.log (L : ℝ) + 1 ≤ (K : ℝ) / 100 := by linarith only [hlogL_le, hK_ge_300lL, hlL]
      calc (L : ℝ) * (Real.log (L : ℝ) + 1) ≤ (L : ℝ) * ((K : ℝ) / 100) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hL_pos_real)
        _ = (K : ℝ) ^ 2 * (M : ℝ) * (1 / 100 : ℝ) := by rw [hL_cast]; ring
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
    linarith only [hKM, hL1]
  have hT5 : C_max ≤ (K : ℝ) ^ 2 * (M : ℝ) * ((11 / 105 : ℝ) * (m : ℝ)) := by
    have h1 := (div_le_iff₀ hN0_pos).mp hC_div_N0_le
    rw [hN0_cast] at h1
    linarith only [h1]
  have hK2M_pos : (0 : ℝ) < (K : ℝ) ^ 2 * (M : ℝ) := by positivity
  have htotal_neg :
      (K : ℝ) ^ 2 * (M : ℝ) * ((1 / 5 : ℝ) * (m : ℝ) + lL / 2 + (1 / 100 : ℝ) +
        (11 / 105 : ℝ) * (m : ℝ) - (5 / 4 : ℝ) * (m : ℝ)) < 0 := by
    apply mul_neg_of_pos_of_neg hK2M_pos
    linarith only [hm_ge_real, hlL]
  have hN0_rew : -(5 / 4 : ℝ) * (N0 : ℝ) = (K : ℝ) ^ 2 * (M : ℝ) * (-(5 / 4 : ℝ) * (m : ℝ)) := by
    rw [hN0_cast]; ring
  have hM_sum_le : -(M : ℝ) * ∑ k : Fin K, Real.log (k.1.factorial : ℝ) ≤
      -(M : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 2 * Real.log (K : ℝ) - ((K * (K - 1) : ℕ) : ℝ)) :=
    mul_le_mul_of_nonpos_left hsum_kfac (by linarith only [hM_pos_real])
  linarith only [hlog_ge0, hM_sum_le, hcomb_S, hLfac_log, hN0fac_log, hN0_term, hN0_rew,
    hT1, hT4, hT5, hpert_log, htotal_neg]

end OMA.A265402.Step5b

-- ==================== Step6_Glue ====================

namespace OMA.A265402.Final

open OMA.A265402

-- ============================================================================
-- Glue A: Connecting Step2 + Step3 + Step3b to produce (p1, p2, s1, s2)
-- ============================================================================

lemma Gval_seven_bounds :
    (177 : ℝ) / 100 ≤ Step3.Gval 32 ∧
    (1905 : ℝ) / 1000 ≤ Step3.Gval 64 ∧
    (2126 : ℝ) / 1000 ≤ Step3.Gval 128 ∧
    (2357 : ℝ) / 1000 ≤ Step3.Gval 256 ∧
    (2588 : ℝ) / 1000 ≤ Step3.Gval 512 ∧
    (2819 : ℝ) / 1000 ≤ Step3.Gval 1024 ∧
    (3050 : ℝ) / 1000 ≤ Step3.Gval 2048 := by
  have hlog2 : (693147 : ℝ) / 1000000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog3 : (19 : ℝ) / 12 * Real.log 2 < Real.log 3 := Step3b.log_three_gt
  have hlog11 : (7 : ℝ) / 11 * Real.log 2 < Real.log ((11 : ℝ) / 7) := Step3b.log_eleven_div_seven_gt
  have h64 : (1905 : ℝ) / 1000 ≤ Step3.Gval 64 := by
    have h := Step3.Gval_ge_blocks (z := 64) (by norm_num)
    norm_num at h; linarith
  have h128 : (2126 : ℝ) / 1000 ≤ Step3.Gval 128 := by
    have h := Step3.Gval_ge_blocks (z := 128) (by norm_num)
    norm_num at h; linarith
  have h256 : (2357 : ℝ) / 1000 ≤ Step3.Gval 256 := by
    have h := Step3.Gval_ge_blocks (z := 256) (by norm_num)
    have hlog : Real.log 2 + Real.log 3 ≤ Real.log ((43 : ℝ) / 7) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_le_log (by norm_num) (by norm_num)
    norm_num at h; linarith
  have h512 : (2588 : ℝ) / 1000 ≤ Step3.Gval 512 := by
    have h := Step3.Gval_ge_blocks (z := 512) (by norm_num)
    have hlog : 2 * Real.log 2 + Real.log 3 ≤ Real.log ((85 : ℝ) / 7) := by
      have h1 : 2 * Real.log 2 + Real.log 3 = Real.log (2 ^ 2 * 3) := by
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
      rw [h1]; exact Real.log_le_log (by norm_num) (by norm_num)
    norm_num at h; linarith
  have h1024 : (2819 : ℝ) / 1000 ≤ Step3.Gval 1024 := by
    have h := Step3.Gval_ge_blocks (z := 1024) (by norm_num)
    have hlog : 3 * Real.log 2 + Real.log 3 ≤ Real.log ((171 : ℝ) / 7) := by
      have h1 : 3 * Real.log 2 + Real.log 3 = Real.log (2 ^ 3 * 3) := by
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
      rw [h1]; exact Real.log_le_log (by norm_num) (by norm_num)
    norm_num at h; linarith
  have h2048 : (3050 : ℝ) / 1000 ≤ Step3.Gval 2048 := by
    have h := Step3.Gval_ge_blocks (z := 2048) (by norm_num)
    have hlog : 4 * Real.log 2 + Real.log 3 ≤ Real.log ((341 : ℝ) / 7) := by
      have h1 : 4 * Real.log 2 + Real.log 3 = Real.log (2 ^ 4 * 3) := by
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
      rw [h1]; exact Real.log_le_log (by norm_num) (by norm_num)
    norm_num at h; linarith
  exact ⟨Step3.Gval_32_ge, h64, h128, h256, h512, h1024, h2048⟩

lemma coprime_exponents_of_eq {p1 p2 s1 s2 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (h12 : p1 < p2)
    (hs1 : 2 ≤ s1) (hs2 : 2 ≤ s2) (heq : p1 + p1 ^ s1 = p2 + p2 ^ s2) :
    Nat.Coprime s1 s2 := by
  by_contra hnc
  set d := Nat.gcd s1 s2
  have hd2 : 2 ≤ d := by
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s2 (by omega)
    have hd1 : d ≠ 1 := hnc
    omega
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left s1 s2
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right s1 s2
  have hb1 : 1 ≤ b := by
    rcases eq_or_ne b 0 with rfl | hb0
    · simp at hb; omega
    · omega
  set X := p1 ^ a
  set Y := p2 ^ b
  have hY_ge : p2 ≤ Y := by
    calc p2 = p2 ^ 1 := (pow_one p2).symm
      _ ≤ p2 ^ b := Nat.pow_le_pow_right hp2.pos hb1
  have hXd_gt : Y ^ d < X ^ d := by
    have hX : X ^ d = p1 ^ s1 := by rw [← pow_mul, mul_comm, ← ha]
    have hY : Y ^ d = p2 ^ s2 := by rw [← pow_mul, mul_comm, ← hb]
    omega
  have hX_gt_Y : Y < X := by
    by_contra hle
    push Not at hle
    have := Nat.pow_le_pow_left hle d
    omega
  have hpow_step : ∀ k : ℕ, 2 ≤ k → Y ^ k + 2 * Y ≤ (Y + 1) ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 1 with rfl | hk1
      · ring_nf; omega
      · have hih := ih (by omega)
        have hY1 : 1 ≤ Y := le_trans hp2.pos hY_ge
        calc Y ^ (k + 1) + 2 * Y = Y ^ k * Y + 2 * Y := by rw [pow_succ]
          _ ≤ (Y ^ k + 2 * Y) * (Y + 1) := by
              have : (Y ^ k + 2 * Y) * (Y + 1) = Y ^ k * Y + 2 * Y + (Y ^ k + 2 * Y * Y) := by ring
              omega
          _ ≤ (Y + 1) ^ k * (Y + 1) := Nat.mul_le_mul_right _ hih
          _ = (Y + 1) ^ (k + 1) := (pow_succ _ _).symm
  have hXd_ge : Y ^ d + 2 * Y ≤ X ^ d :=
    le_trans (hpow_step d hd2) (Nat.pow_le_pow_left (by omega) d)
  have hX : X ^ d = p1 ^ s1 := by rw [← pow_mul, mul_comm, ← ha]
  have hY : Y ^ d = p2 ^ s2 := by rw [← pow_mul, mul_comm, ← hb]
  omega

lemma allGood_produces_two_log_instance {n : ℕ} (h : Step2.AllGood n) (hn15 : n ≠ 15) :
    ∃ p1 p2 s1 s2 : ℕ,
      p1.Prime ∧ p2.Prime ∧ 13 ≤ p1 ∧ p1 < p2 ∧ Nat.Coprime s1 s2 ∧
      p1 + p1 ^ s1 = p2 + p2 ^ s2 ∧
      (30000000 : ℝ) ≤ Real.log ((p1 + p1 ^ s1 : ℕ) : ℝ) ∧
      (p2 : ℝ) < Real.log ((p1 + p1 ^ s1 : ℕ) : ℝ) := by
  have hn0 : n ≠ 0 := by have := h.1; omega
  have hsq : Squarefree n := Step2.squarefree_of_allGood h
  have hprod : ∏ p ∈ n.primeFactors, p = n := Step2.prod_primeFactors_eq_of_squarefree hn0 hsq
  have hcard : 2 ≤ n.primeFactors.card := Step2.two_le_primeFactors_card h
  have hgiuga : (1 : ℝ) / 2 < ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) := Step2.giuga_sum_gt_half h
  have hall4 : ∀ p ∈ n.primeFactors, p % 4 = 1 := Step2.all_mod4_one h hn15
  -- Tail bound via Selberg sieve for any residue class a ∈ {1, 5}:
  have htail_of_mod : ∀ a : ℕ, a < 12 → (∀ p ∈ n.primeFactors, p % 12 = a) →
      ∑ p ∈ n.primeFactors.filter (fun p => 20000 < p ∧ p ≤ 81920000), (1 : ℝ) / (p : ℝ) ≤ 351 / 1000 := by
    intro a ha hmod
    obtain ⟨h32, h64, h128, h256, h512, h1024, h2048⟩ := Gval_seven_bounds
    apply Step3b.selberg_tail_le_351 n.primeFactors a Step3.Gval _ h32 h64 h128 h256 h512 h1024 h2048
    intro t z hz1 hzB ht
    have hsub : n.primeFactors.filter (fun p => 20000 < p ∧ p ≤ t) ⊆
        (Finset.Ioc 20000 t).filter (fun p => p.Prime ∧ p % 12 = a) := by
      intro p hp
      have ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hp2, Nat.prime_of_mem_primeFactors hp1, hmod p hp1⟩
    have hcard_le : ((n.primeFactors.filter (fun p => 20000 < p ∧ p ≤ t)).card : ℝ) ≤
        (((Finset.Ioc 20000 t).filter (fun p => p.Prime ∧ p % 12 = a)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans hcard_le (Step3.selberg_interval_bound ha hz1 hzB ht)
  -- Small-prime sum ≤ 122 / 1000 and all primes ≥ 13 in both mod-12 classes!
  have hsmall_and_ge13 :
      (∑ p ∈ n.primeFactors.filter (· ≤ 81920000), (1 : ℝ) / (p : ℝ) ≤ 473 / 1000) ∧
      (∀ p ∈ n.primeFactors, 13 ≤ p) := by
    have hsplit_le : ∑ p ∈ n.primeFactors.filter (· ≤ 81920000), (1 : ℝ) / (p : ℝ) =
        (∑ p ∈ n.primeFactors.filter (· ≤ 20000), (1 : ℝ) / (p : ℝ)) +
        (∑ p ∈ n.primeFactors.filter (fun p => 20000 < p ∧ p ≤ 81920000), (1 : ℝ) / (p : ℝ)) := by
      rw [← Finset.sum_union]
      · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]
        by_cases hle : p ≤ 20000
        · simp only [hle, and_true, show ¬ (20000 < p ∧ p ≤ 81920000) by omega, and_false, or_false]
          exact ⟨fun hp => hp.1, fun hp => ⟨hp, by omega⟩⟩
        · simp only [hle, and_false, false_or]
          exact ⟨fun hp => ⟨hp.1, by omega, hp.2⟩, fun hp => ⟨hp.1, hp.2.2⟩⟩
      · rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2; omega
    rcases Step2.all_mod12_same h hn15 with h1 | h5
    · have hpow1 : ∀ p ∈ n.primeFactors, ∃ k < (p - 1).factorization 2, (p ^ (2 ^ k) + 1) / 2 ∣ n := by
        intro p hp
        obtain ⟨k, hk, _, hdvd⟩ := Step2.pow_two_pow_add_one_dvd h hn15 hp
        exact ⟨k, hk, hdvd⟩
      have ⟨hnot13, hnot61⟩ := Step3b.elim_small_class1 hn0 h1 hpow1
      have hcand1 : ∀ p ∈ n.primeFactors, p ≤ 20000 → Step3b.isCand1 p = true := by
        intro p hp _
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp1 := h1 p hp
        have hp_ge13 : 13 ≤ p := by have := hpp.two_le; omega
        have hp_ne61 : p ≠ 61 := fun h61 => hnot61 (h61 ▸ hp)
        simp only [Step3b.isCand1, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          bne_iff_ne, ne_eq, List.all_eq_true]
        refine ⟨⟨⟨hp_ge13, hp_ne61⟩, ?_⟩, ?_⟩
        · intro d hd
          by_cases hdp : p ≤ d
          · left; exact hdp
          · right
            have hd2 : 2 ≤ d := Step3b.smallDivs_ge2 d hd
            intro hmod0
            have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod0
            rcases hpp.eq_one_or_self_of_dvd d hdvd with h_1 | h_p <;> omega
        · by_cases hp8 : p % 8 = 5
          · right
            intro q hq
            obtain ⟨k, hk_lt, hdvd⟩ := hpow1 p hp
            have hk1 := Step3b.force_k1_of_mod8_five hp8 hk_lt hall4 hn0 hdvd
            subst hk1
            intro hmod0
            have hq_dvd_pp : q ∣ (p * p + 1) / 2 := Nat.dvd_of_mod_eq_zero hmod0
            have hq_dvd_n : q ∣ n := dvd_trans (by simpa [sq] using hq_dvd_pp) hdvd
            obtain ⟨hqp, hqbad⟩ := Step3b.bad1_spec q hq
            have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hq_dvd_n, hn0⟩
            rcases hqbad with hne1 | rfl
            · exact hne1 (h1 q hqmem)
            · exact hnot13 hqmem
          · left; exact hp8
      have hsm := Step3b.small_sum_le_of_cand n.primeFactors 1 Step3b.isCand1 (Or.inl rfl)
        (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, h1 p hp⟩) hcand1 (by norm_num)
      have hbin : (Step3b.binSum Step3b.isCand1 1 1667 1 11 : ℝ) / 1000000000 ≤ 122 / 1000 := by
        have hle : (Step3b.binSum Step3b.isCand1 1 1667 1 11 : ℝ) ≤ 122000000 := by
          exact_mod_cast Step3b.binSum_1_le
        linarith
      have htail := htail_of_mod 1 (by norm_num) h1
      refine ⟨by linarith, fun p hp => ?_⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      have := h1 p hp; have := hpp.two_le; omega
    · have hpow5 : ∀ p ∈ n.primeFactors, ∃ k, 1 ≤ k ∧ k < (p - 1).factorization 2 ∧ (p ^ (2 ^ k) + 1) / 2 ∣ n := by
        intro p hp
        obtain ⟨k, hk, hk1, hdvd⟩ := Step2.pow_two_pow_add_one_dvd h hn15 hp
        exact ⟨k, hk1 h5, hk, hdvd⟩
      have ⟨hnot5, hnot17, hnot29, hnot41, hnot101, hnot137, hnot233, hnot401⟩ :=
        Step3b.elim_small_class5 hn0 hsq h5 hpow5
      have hcand5 : ∀ p ∈ n.primeFactors, p ≤ 20000 → Step3b.isCand5 p = true := by
        intro p hp _
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp5 := h5 p hp
        have hp_ne5 : p ≠ 5 := fun h5' => hnot5 (h5' ▸ hp)
        have hp_ge17 : 17 ≤ p := by have := hpp.two_le; omega
        simp only [Step3b.isCand5, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
          bne_iff_ne, ne_eq, List.all_eq_true]
        refine ⟨⟨⟨⟨⟨⟨⟨⟨hp_ge17, fun h => hnot17 (h ▸ hp)⟩, fun h => hnot41 (h ▸ hp)⟩,
          fun h => hnot101 (h ▸ hp)⟩, fun h => hnot137 (h ▸ hp)⟩, fun h => hnot233 (h ▸ hp)⟩,
          fun h => hnot401 (h ▸ hp)⟩, ?_⟩, ?_⟩
        · intro d hd
          by_cases hdp : p ≤ d
          · left; exact hdp
          · right
            have hd2 : 2 ≤ d := Step3b.smallDivs_ge2 d hd
            intro hmod0
            have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod0
            rcases hpp.eq_one_or_self_of_dvd d hdvd with h_1 | h_p <;> omega
        · by_cases hp8 : p % 8 = 5
          · right
            intro q hq
            obtain ⟨k, _, hk_lt, hdvd⟩ := hpow5 p hp
            have hk1 := Step3b.force_k1_of_mod8_five hp8 hk_lt hall4 hn0 hdvd
            subst hk1
            intro hmod0
            have hq_dvd_pp : q ∣ (p * p + 1) / 2 := Nat.dvd_of_mod_eq_zero hmod0
            have hq_dvd_n : q ∣ n := dvd_trans (by simpa [sq] using hq_dvd_pp) hdvd
            obtain ⟨hqp, hqbad⟩ := Step3b.bad5_spec q hq
            have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hq_dvd_n, hn0⟩
            rcases hqbad with hne5 | rfl | rfl | rfl
            · exact hne5 (h5 q hqmem)
            · exact hnot5 hqmem
            · exact hnot17 hqmem
            · exact hnot29 hqmem
          · left; exact hp8
      have hsm := Step3b.small_sum_le_of_cand n.primeFactors 5 Step3b.isCand5 (Or.inr rfl)
        (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, h5 p hp⟩) hcand5 (fun _ => hnot5)
      have hbin : (Step3b.binSum Step3b.isCand5 5 1667 1 11 : ℝ) / 1000000000 ≤ 111 / 1000 := by
        have hle : (Step3b.binSum Step3b.isCand5 5 1667 1 11 : ℝ) ≤ 111000000 := by
          exact_mod_cast Step3b.binSum_5_le
        linarith
      have htail := htail_of_mod 5 (by norm_num) h5
      refine ⟨by linarith, fun p hp => ?_⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp_ne5 : p ≠ 5 := fun h5' => hnot5 (h5' ▸ hp)
      have := h5 p hp; have := hpp.two_le; omega
  have hlog_sum : (30000000 : ℝ) ≤ ∑ p ∈ n.primeFactors, Real.log (p : ℝ) :=
    Step3b.log_sum_ge_30M n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) hgiuga hsmall_and_ge13.1
  have hlog_n_eq : Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
    have hprod_r : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, hprod]
    rw [hprod_r, Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  have hlog_2n_ge : Real.log (n : ℝ) ≤ Real.log ((2 * n : ℕ) : ℝ) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
    exact_mod_cast (by omega : n ≤ 2 * n)
  -- Pick the two smallest primes p1 < p2 in n.primeFactors!
  have hne1 : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  set p1 := n.primeFactors.min' hne1
  have hp1_mem : p1 ∈ n.primeFactors := Finset.min'_mem _ hne1
  have hp1_pr : p1.Prime := Nat.prime_of_mem_primeFactors hp1_mem
  have hp1_ge13 : 13 ≤ p1 := hsmall_and_ge13.2 p1 hp1_mem
  set S2 := n.primeFactors.erase p1
  have hne2 : S2.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp1_mem]; omega)
  set p2 := S2.min' hne2
  have hp2_S2 : p2 ∈ S2 := Finset.min'_mem _ hne2
  have hp2_mem : p2 ∈ n.primeFactors := Finset.mem_of_mem_erase hp2_S2
  have hp2_ne1 : p2 ≠ p1 := Finset.ne_of_mem_erase hp2_S2
  have hp2_pr : p2.Prime := Nat.prime_of_mem_primeFactors hp2_mem
  have hp1_lt_p2 : p1 < p2 := by
    have hle := Finset.min'_le n.primeFactors p2 hp2_mem
    omega
  -- Prove (p2 : ℝ) < Real.log (n : ℝ) ≤ Real.log (2 * n : ℝ)!
  have hp2_lt_log : (p2 : ℝ) < Real.log ((2 * n : ℕ) : ℝ) := by
    have hgiuga_S2 : (11 : ℝ) / 26 < ∑ q ∈ S2, (1 : ℝ) / (q : ℝ) := by
      have hsplit := Finset.add_sum_erase n.primeFactors (fun q => (1 : ℝ) / (q : ℝ)) hp1_mem
      have h13 : (1 : ℝ) / (p1 : ℝ) ≤ 1 / 13 := by
        apply one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp1_ge13)
      linarith
    have hS2_ub : ∑ q ∈ S2, (1 : ℝ) / (q : ℝ) ≤ (S2.card : ℝ) / (p2 : ℝ) := by
      calc ∑ q ∈ S2, (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ S2, (1 : ℝ) / (p2 : ℝ) := Finset.sum_le_sum fun q hq =>
              one_div_le_one_div_of_le (by exact_mod_cast hp2_pr.pos) (by exact_mod_cast Finset.min'_le S2 q hq)
        _ = (S2.card : ℝ) / (p2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hcard_gt : (11 : ℝ) / 26 * (p2 : ℝ) < (S2.card : ℝ) := by
      have h1 : (11 : ℝ) / 26 < (S2.card : ℝ) / (p2 : ℝ) := lt_of_lt_of_le hgiuga_S2 hS2_ub
      rwa [lt_div_iff₀ (by exact_mod_cast hp2_pr.pos)] at h1
    have hlogp2 : (5 : ℝ) / 2 < Real.log (p2 : ℝ) :=
      lt_of_lt_of_le Step5b.log_thirteen_gt (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 13 ≤ p2)))
    have hsum_log_S2 : (S2.card : ℝ) * Real.log (p2 : ℝ) ≤ ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
      calc (S2.card : ℝ) * Real.log (p2 : ℝ)
          = ∑ _q ∈ S2, Real.log (p2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ S2, Real.log (q : ℝ) := Finset.sum_le_sum fun q hq =>
              Real.log_le_log (by exact_mod_cast hp2_pr.pos) (by exact_mod_cast Finset.min'_le S2 q hq)
        _ ≤ ∑ q ∈ n.primeFactors, Real.log (q : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun q hq _ =>
                Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)
    have hmul : (11 : ℝ) / 26 * (p2 : ℝ) * (5 / 2) < (S2.card : ℝ) * Real.log (p2 : ℝ) :=
      mul_lt_mul'' hcard_gt hlogp2 (by positivity) (by norm_num)
    have hp2_pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2_pr.pos
    linarith
  obtain ⟨s1, hs1, h2n1⟩ := h.2.2 p1 hp1_pr (Nat.dvd_of_mem_primeFactors hp1_mem)
  obtain ⟨s2, hs2, h2n2⟩ := h.2.2 p2 hp2_pr (Nat.dvd_of_mem_primeFactors hp2_mem)
  have heq : p1 + p1 ^ s1 = p2 + p2 ^ s2 := by omega
  have hcop : Nat.Coprime s1 s2 := coprime_exponents_of_eq hp1_pr hp2_pr hp1_lt_p2 hs1 hs2 heq
  refine ⟨p1, p2, s1, s2, hp1_pr, hp2_pr, hp1_ge13, hp1_lt_p2, hcop, heq, ?_, ?_⟩
  · rw [← h2n1]; linarith
  · rw [← h2n1]; exact hp2_lt_log

-- ============================================================================
-- Glue B: Connecting Step4 + Step4b + Step5 + Step5b to derive False!
-- ============================================================================

lemma sum_abs_sub_m (m : ℕ) :
    ∑ l0 : Fin (2 * m + 1), |((l0.1 : ℝ) - (m : ℝ))| = (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
  have hnat : ∑ l0 : Fin (2 * m + 1), Int.natAbs ((l0.1 : ℤ) - (m : ℤ)) = m * (m + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun l0 => Int.natAbs ((l0 : ℤ) - (m : ℤ))) (2 * m + 1)]
    have hsplit : Finset.range (2 * m + 1) = Finset.range (m + 1) ∪ Finset.Ico (m + 1) (2 * m + 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega)]
    have h1 : ∑ k ∈ Finset.range (m + 1), Int.natAbs ((k : ℤ) - (m : ℤ)) = ∑ k ∈ Finset.range (m + 1), (m - k) :=
      Finset.sum_congr rfl fun k hk => by rw [Finset.mem_range] at hk; omega
    have h2 : ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), Int.natAbs ((k : ℤ) - (m : ℤ)) =
        ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), (k - m) :=
      Finset.sum_congr rfl fun k hk => by rw [Finset.mem_Ico] at hk; omega
    rw [h1, h2]
    have hs1 : ∑ k ∈ Finset.range (m + 1), (m - k) = ∑ i ∈ Finset.range (m + 1), i := by
      apply Finset.sum_nbij (fun k => m - k)
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb h; dsimp at h; simp only [Finset.mem_coe, Finset.mem_range] at ha hb; omega
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_range] at hi
        refine ⟨m - i, ?_, by dsimp; omega⟩
        simp only [Finset.mem_coe, Finset.mem_range]; omega
      · intro _ _; rfl
    have hs2 : ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), (k - m) = ∑ i ∈ Finset.range (m + 1), i := by
      have h0 : ∑ i ∈ Finset.range (m + 1), i = ∑ i ∈ Finset.Ico 1 (m + 1), i := by
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < m + 1)]; simp
      rw [h0]
      apply Finset.sum_nbij (fun k => k - m)
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro a ha b hb h; dsimp at h; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_Ico] at hi
        refine ⟨i + m, ?_, by dsimp; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Ico]; omega
      · intro _ _; rfl
    rw [hs1, hs2, ← two_mul]
    have htri := Finset.sum_range_id_mul_two (m + 1)
    simp only [Nat.add_sub_cancel] at htri
    linarith
  have hcast : ∑ l0 : Fin (2 * m + 1), ((Int.natAbs ((l0.1 : ℤ) - (m : ℤ)) : ℕ) : ℝ) =
      (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum, hnat]; push_cast; ring
  rw [← hcast]
  refine Finset.sum_congr rfl fun l0 _ => ?_
  symm
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

lemma natDegree_finsetSum_lt {R : Type*} [Semiring R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial R) {B : ℕ} (hB : 0 < B)
    (hf : ∀ i ∈ s, (f i).natDegree < B) :
    (∑ i ∈ s, f i).natDegree < B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem two_log_contradiction_aux {p q s1 s2 m M K Rh Sh L S_K N0 : ℕ}
    {L_prob lp lq lL X_max X_tilde C_max Λ δ : ℝ}
    (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hpq : p < q)
    (hcop : Nat.Coprime s1 s2) (heq : p + p ^ s1 = q + q ^ s2)
    (hL_eq : L_prob = Real.log ((p + p ^ s1 : ℕ) : ℝ))
    (hL : (30000000 : ℝ) ≤ L_prob) (hqL : (q : ℝ) < L_prob)
    (hlp_eq : lp = Real.log (p : ℝ)) (hlq_eq : lq = Real.log (q : ℝ)) (hlL_eq : lL = Real.log L_prob)
    (hm_eq : m = Nat.ceil ((56 / 100 : ℝ) * lL))
    (hM_eq : M = 2 * m + 1)
    (hK_eq : K = Nat.ceil (61 * (M : ℝ) * lp * lq) + 5 * M * Nat.ceil lq)
    (hRh_eq : Rh = Nat.ceil ((K : ℝ) / (11 * lp)) + M)
    (hSh_eq : Sh = Nat.ceil ((K : ℝ) / (11 * lq)) + M)
    (hL_prod : L = K * M) (hS_K_eq : S_K = L * (K - 1) / 2) (hN0_eq : N0 = K * K * M * m)
    (hXmax_eq : X_max = (Rh : ℝ) * lp + (Sh : ℝ) * lq)
    (hXtilde_eq : X_tilde = X_max + 1)
    (hCmax_eq : C_max = (K : ℝ) * (m : ℝ) * ((m + 1 : ℕ) : ℝ) * X_tilde)
    (hΛ_eq : Λ = (s1 : ℝ) * lp - (s2 : ℝ) * lq)
    (hδ_eq : δ = 2 * (m : ℝ) * ((Sh : ℝ) / (s2 : ℝ)) * Λ) : False := by
  classical
  obtain ⟨⟨hK1, hm10, h2Rh_s1, hRS1, hRS2, hR12, hS12, hΛ_pos, hShΛ_le1, hη_le, hC_pos, hCN⟩,
          ⟨hlp, hlp_lq, hlq_lL, hlL, hm_ge_real, hs2_hi, hs2_pos, hL_le_Lprob, hK_ge_300lL,
            hXtilde_pos, hXtilde_le, hC_div_N0_le, hpert_le⟩⟩ :=
    Step5b.two_log_side_bounds h13 hpq heq hL_eq hL hqL hlp_eq hlq_eq hlL_eq
      hm_eq hM_eq hK_eq hRh_eq hSh_eq hL_prod hN0_eq hXmax_eq hXtilde_eq hCmax_eq hΛ_eq hδ_eq
  have hM1 : 1 ≤ M := by omega
  have hp_pos_q : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hq_pos_q : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq.pos
  -- 1. Build the interpolation matrix over ℚ on rows (Fin K × Fin M) and columns (Fin (2*Rh+1) × Fin (2*Sh+1))!
  let rOf : Fin (2 * Rh + 1) → ℤ := fun a => (a.1 : ℤ) - (Rh : ℤ)
  let sOf : Fin (2 * Sh + 1) → ℤ := fun b => (b.1 : ℤ) - (Sh : ℤ)
  let Mat : Matrix (Fin K × Fin M) (Fin (2 * Rh + 1) × Fin (2 * Sh + 1)) ℚ :=
    Matrix.of fun ⟨k, l0⟩ ⟨a, b⟩ =>
      ((s2 : ℚ) * rOf a + (s1 : ℚ) * sOf b) ^ k.1 *
      ((p : ℚ) ^ rOf a * (q : ℚ) ^ sOf b) ^ ((l0.1 : ℤ) - (m : ℤ))
  -- 2. Show Mat has trivial left kernel via bivariate_zero_estimate!
  have hker : ∀ v : Fin K × Fin M → ℚ, Mat.vecMul v = 0 → v = 0 := by
    intro v hv
    by_contra hv_ne
    let P : Polynomial (Polynomial ℚ) :=
      ∑ l0 : Fin M, Polynomial.monomial l0.1 (∑ k : Fin K, Polynomial.monomial k.1 (v (k, l0)))
    have hP_coeff : ∀ l0 : Fin M, ∀ k : Fin K, (P.coeff l0.1).coeff k.1 = v (k, l0) := by
      intro l0 k
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single l0]
      · rw [if_pos rfl, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hne; rw [Polynomial.coeff_monomial, if_neg (Fin.val_ne_of_ne hne)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l0' _ hne; rw [if_neg (Fin.val_ne_of_ne hne), Polynomial.coeff_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP0 : P ≠ 0 := by
      intro h0
      apply hv_ne; funext ⟨k, l0⟩
      rw [← hP_coeff l0 k, h0, Polynomial.coeff_zero, Polynomial.coeff_zero]; rfl
    have hPdegY : P.natDegree < M :=
      natDegree_finsetSum_lt Finset.univ _ (by omega) fun l0 _ =>
        lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) l0.2
    have hPdegX : ∀ j, (P.coeff j).natDegree < K := by
      intro j
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      apply natDegree_finsetSum_lt Finset.univ _ (by omega)
      intro l0 _
      split_ifs
      · exact natDegree_finsetSum_lt Finset.univ _ (by omega) fun k _ =>
          lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) k.2
      · rw [Polynomial.natDegree_zero]; omega
    have hzero : ∀ r s : ℤ, |r| ≤ Rh → |s| ≤ Sh →
        P.eval₂ (Polynomial.evalRingHom ((s2 : ℚ) * r + (s1 : ℚ) * s)) ((p : ℚ) ^ r * (q : ℚ) ^ s) = 0 := by
      intro r s hr hs
      have hr_le := abs_le.mp hr
      have hs_le := abs_le.mp hs
      let a : Fin (2 * Rh + 1) := ⟨(r + (Rh : ℤ)).toNat, by omega⟩
      let b : Fin (2 * Sh + 1) := ⟨(s + (Sh : ℤ)).toNat, by omega⟩
      have hra : rOf a = r := by simp only [rOf, a]; omega
      have hsb : sOf b = s := by simp only [sOf, b]; omega
      have hvm := congrFun hv (a, b)
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fintype.sum_prod_type, Mat, Matrix.of_apply, hra, hsb] at hvm
      set xq : ℚ := (s2 : ℚ) * r + (s1 : ℚ) * s
      set yq : ℚ := (p : ℚ) ^ r * (q : ℚ) ^ s
      have hyq_ne : yq ≠ 0 := mul_ne_zero (zpow_ne_zero r (ne_of_gt hp_pos_q)) (zpow_ne_zero s (ne_of_gt hq_pos_q))
      have heval : P.eval₂ (Polynomial.evalRingHom xq) yq = yq ^ (m : ℤ) *
          ∑ k : Fin K, ∑ l0 : Fin M, v (k, l0) * (xq ^ k.1 * yq ^ ((l0.1 : ℤ) - (m : ℤ))) := by
        simp only [P, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial, Polynomial.coe_evalRingHom,
          Polynomial.eval_finsetSum, Polynomial.eval_monomial]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l0 _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hy_pow : yq ^ (m : ℤ) * yq ^ ((l0.1 : ℤ) - (m : ℤ)) = yq ^ l0.1 := by
          rw [← zpow_add₀ hyq_ne, add_sub_cancel, zpow_natCast]
        calc v (k, l0) * xq ^ k.1 * yq ^ l0.1
            = v (k, l0) * xq ^ k.1 * (yq ^ (m : ℤ) * yq ^ ((l0.1 : ℤ) - (m : ℤ))) := by rw [hy_pow]
          _ = yq ^ (m : ℤ) * (v (k, l0) * (xq ^ k.1 * yq ^ ((l0.1 : ℤ) - (m : ℤ)))) := by ring
      rw [heval, hvm, mul_zero]
    exact Step4.bivariate_zero_estimate hp hq (ne_of_lt hpq) hcop hK1 hM1 (Or.inl h2Rh_s1)
      hR12 hS12 hRS1 hRS2 P hP0 hPdegY hPdegX hzero
  -- 3. Extract nonzero L × L minor N!
  obtain ⟨f, hN_det⟩ := Step4b.exists_nonzero_minor_of_left_kernel_trivial Mat hker
  subst hM_eq
  let pts : Fin K × Fin (2 * m + 1) → ℤ × ℤ := fun j => (rOf (f j).1, sOf (f j).2)
  let N : Matrix (Fin K × Fin (2 * m + 1)) (Fin K × Fin (2 * m + 1)) ℚ := Matrix.of fun i j => Mat i (f j)
  have hN_form : ∀ (k : Fin K) (l0 : Fin (2 * m + 1)) (j : Fin K × Fin (2 * m + 1)),
      N (k, l0) j = ((s2 : ℚ) * (pts j).1 + (s1 : ℚ) * (pts j).2) ^ k.1 *
        ((p : ℚ) ^ (pts j).1 * (q : ℚ) ^ (pts j).2) ^ ((l0.1 : ℤ) - (m : ℤ)) := fun _ _ _ => rfl
  have hpts_bound : ∀ j : Fin K × Fin (2 * m + 1), |(pts j).1| ≤ Rh ∧ |(pts j).2| ≤ Sh := by
    intro j
    have ha := (f j).1.2
    have hb := (f j).2.2
    exact ⟨abs_le.mpr ⟨by simp only [pts, rOf]; omega, by simp only [pts, rOf]; omega⟩,
           abs_le.mpr ⟨by simp only [pts, sOf]; omega, by simp only [pts, sOf]; omega⟩⟩
  -- 4. Lower bound on |det N_ℝ| from Step4b!
  have hlower := Step4b.det_lower_bound_of_ne_zero hp.pos hq.pos pts N hN_form hN_det
  have hdenom_le : ∏ j : Fin K × Fin (2 * m + 1),
        (p : ℝ) ^ (m * (pts j).1.natAbs) * (q : ℝ) ^ (m * (pts j).2.natAbs) ≤
      Real.exp ((L : ℝ) * (m : ℝ) * X_max) := by
    have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
    have hterm : ∀ j : Fin K × Fin (2 * m + 1),
        (p : ℝ) ^ (m * (pts j).1.natAbs) * (q : ℝ) ^ (m * (pts j).2.natAbs) ≤
        Real.exp ((m : ℝ) * X_max) := by
      intro j
      have hb := hpts_bound j
      have hr_le : ((pts j).1.natAbs : ℝ) ≤ (Rh : ℝ) := by
        have : ((pts j).1.natAbs : ℤ) ≤ (Rh : ℤ) := by rw [← Int.abs_eq_natAbs]; exact hb.1
        exact_mod_cast this
      have hs_le : ((pts j).2.natAbs : ℝ) ≤ (Sh : ℝ) := by
        have : ((pts j).2.natAbs : ℤ) ≤ (Sh : ℤ) := by rw [← Int.abs_eq_natAbs]; exact hb.2
        exact_mod_cast this
      have hp_eq : (p : ℝ) ^ (m * (pts j).1.natAbs) = Real.exp ((m : ℝ) * ((pts j).1.natAbs : ℝ) * lp) := by
        rw [show (m : ℝ) * ((pts j).1.natAbs : ℝ) * lp = ((m * (pts j).1.natAbs : ℕ) : ℝ) * lp by push_cast; ring,
            Real.exp_nat_mul, hlp_eq, Real.exp_log hp_pos_r]
      have hq_eq : (q : ℝ) ^ (m * (pts j).2.natAbs) = Real.exp ((m : ℝ) * ((pts j).2.natAbs : ℝ) * lq) := by
        rw [show (m : ℝ) * ((pts j).2.natAbs : ℝ) * lq = ((m * (pts j).2.natAbs : ℕ) : ℝ) * lq by push_cast; ring,
            Real.exp_nat_mul, hlq_eq, Real.exp_log hq_pos_r]
      rw [hp_eq, hq_eq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlp_nn : 0 ≤ lp := by linarith only [hlp]
      have hlq_nn : 0 ≤ lq := by linarith only [hlp, hlp_lq]
      have hsum_x : ((pts j).1.natAbs : ℝ) * lp + ((pts j).2.natAbs : ℝ) * lq ≤ X_max := by
        rw [hXmax_eq]; nlinarith only [hr_le, hs_le, hlp_nn, hlq_nn]
      nlinarith only [hsum_x, Nat.cast_nonneg (α := ℝ) m]
    calc ∏ j : Fin K × Fin (2 * m + 1), (p : ℝ) ^ (m * (pts j).1.natAbs) * (q : ℝ) ^ (m * (pts j).2.natAbs)
        ≤ ∏ _j : Fin K × Fin (2 * m + 1), Real.exp ((m : ℝ) * X_max) :=
          Finset.prod_le_prod (fun _ _ => by positivity) (fun j _ => hterm j)
      _ = Real.exp ((m : ℝ) * X_max) ^ (K * (2 * m + 1)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      _ = Real.exp ((L : ℝ) * (m : ℝ) * X_max) := by
          rw [← Real.exp_nat_mul]; congr 1; rw [hL_prod]; push_cast; ring
  -- 5. Upper bound on |det N_ℝ| via row scaling + Step5.abs_det_add_le!
  let e : Fin K × Fin (2 * m + 1) ≃ Fin L := finProdFinEquiv.trans (finCongr hL_prod.symm)
  let kf : Fin L → ℕ := fun i => (e.symm i).1.1
  let lf : Fin L → ℝ := fun i => ((e.symm i).2.1 : ℝ) - (m : ℝ)
  let xf : Fin L → ℝ := fun j => (lp / (s2 : ℝ)) * ((s2 : ℝ) * ((pts (e.symm j)).1 : ℝ) + (s1 : ℝ) * ((pts (e.symm j)).2 : ℝ))
  let Ef : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun i j =>
    (xf j) ^ (kf i) * Real.exp (lf i * xf j) *
      (Real.exp (-lf i * (((pts (e.symm j)).2 : ℝ) / (s2 : ℝ)) * Λ) - 1)
  have hsum_kf : ∑ i : Fin L, kf i = S_K := by
    have h1 : ∑ i : Fin L, kf i = ∑ p : Fin K × Fin (2 * m + 1), p.1.1 :=
      Fintype.sum_equiv e.symm _ (fun p : Fin K × Fin (2 * m + 1) => p.1.1) (fun _ => rfl)
    rw [h1, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum]
    have htri := Finset.sum_range_id_mul_two K
    have hfin : ∑ k : Fin K, k.1 = ∑ k ∈ Finset.range K, k := Fin.sum_univ_eq_sum_range id K
    rw [hfin]
    have heven : 2 ∣ K * (K - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self K)
    have hnat : 2 * S_K = (2 * m + 1) * (K * (K - 1)) := by
      have hmul : L * (K - 1) = (2 * m + 1) * (K * (K - 1)) := by rw [hL_prod]; ring
      have hdvd : 2 ∣ (2 * m + 1) * (K * (K - 1)) := dvd_mul_of_dvd_right heven (2 * m + 1)
      rw [hS_K_eq, hmul]; omega
    have : 2 * ((2 * m + 1) * ∑ k ∈ Finset.range K, k) = (2 * m + 1) * (K * (K - 1)) := by
      calc 2 * ((2 * m + 1) * ∑ k ∈ Finset.range K, k)
          = (2 * m + 1) * ((∑ k ∈ Finset.range K, k) * 2) := by ring
        _ = (2 * m + 1) * (K * (K - 1)) := by rw [htri]
    omega
  have hN0_eq_sub : L * (L - 1) / 2 - S_K = N0 := by
    have hevenL : 2 ∣ L * (L - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self L)
    have hevenK : 2 ∣ K * (K - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self K)
    have h2SK : 2 * S_K = L * (K - 1) := by
      have : 2 ∣ L * (K - 1) := by
        rw [show L * (K - 1) = (2 * m + 1) * (K * (K - 1)) by rw [hL_prod]; ring]
        exact dvd_mul_of_dvd_right hevenK (2 * m + 1)
      rw [hS_K_eq]; omega
    have hdiff : L * (L - 1) = L * (K - 1) + 2 * N0 := by
      have hL1' : 1 ≤ L := by rw [hL_prod]; exact Nat.mul_pos hK1 (by omega)
      zify [hK1, hL1']
      rw [hL_prod, hN0_eq]; push_cast; ring
    omega
  have hN_det_factor : |(N.map (algebraMap ℚ ℝ)).det| =
      ((s2 : ℝ) / lp) ^ S_K *
        |Matrix.det (Matrix.of fun i j : Fin L => (xf j) ^ (kf i) * Real.exp (lf i * xf j) + Ef i j)| := by
    let Nr : Matrix (Fin L) (Fin L) ℝ := Matrix.reindex e e (N.map (algebraMap ℚ ℝ))
    have hreidx : (N.map (algebraMap ℚ ℝ)).det = Nr.det := (Matrix.det_reindex_self e _).symm
    let Drow : Matrix (Fin L) (Fin L) ℝ := Matrix.diagonal fun i => ((s2 : ℝ) / lp) ^ (kf i)
    let Msc : Matrix (Fin L) (Fin L) ℝ := Matrix.of fun i j => (xf j) ^ (kf i) * Real.exp (lf i * xf j) + Ef i j
    have hNr_eq : Nr = Drow * Msc := by
      ext i j
      simp only [Nr, Drow, Msc, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.map_apply, Matrix.of_apply, Ef]
      have hlp_ne : lp ≠ 0 := by linarith only [hlp]
      have hs2_ne : (s2 : ℝ) ≠ 0 := ne_of_gt hs2_pos
      have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
      have hN_entry : (algebraMap ℚ ℝ) (N (e.symm i) (e.symm j)) =
          ((s2 : ℝ) * ((pts (e.symm j)).1 : ℝ) + (s1 : ℝ) * ((pts (e.symm j)).2 : ℝ)) ^ (kf i) *
            ((p : ℝ) ^ (pts (e.symm j)).1 * (q : ℝ) ^ (pts (e.symm j)).2) ^ ((e.symm i).2.1 - (m : ℤ)) := by
        have h := hN_form (e.symm i).1 (e.symm i).2 (e.symm j)
        rw [show (e.symm i) = ((e.symm i).1, (e.symm i).2) from rfl, h]
        simp only [map_mul, map_pow, map_zpow₀, map_add, map_natCast, map_intCast, kf]
      rw [hN_entry]
      have hx_pow : ((s2 : ℝ) / lp) ^ (kf i) * (xf j) ^ (kf i) =
          ((s2 : ℝ) * ((pts (e.symm j)).1 : ℝ) + (s1 : ℝ) * ((pts (e.symm j)).2 : ℝ)) ^ (kf i) := by
        rw [← mul_pow]
        congr 1
        simp only [xf]; field_simp
      have hx_diff : xf j - (((pts (e.symm j)).2 : ℝ) / (s2 : ℝ)) * Λ =
          ((pts (e.symm j)).1 : ℝ) * lp + ((pts (e.symm j)).2 : ℝ) * lq := by
        simp only [xf, hΛ_eq]; field_simp; ring
      have hexp_eq : Real.exp (lf i * xf j) + Real.exp (lf i * xf j) *
          (Real.exp (-lf i * (((pts (e.symm j)).2 : ℝ) / (s2 : ℝ)) * Λ) - 1) =
          ((p : ℝ) ^ (pts (e.symm j)).1 * (q : ℝ) ^ (pts (e.symm j)).2) ^ ((e.symm i).2.1 - (m : ℤ)) := by
        have h1 : Real.exp (lf i * xf j) + Real.exp (lf i * xf j) *
            (Real.exp (-lf i * (((pts (e.symm j)).2 : ℝ) / (s2 : ℝ)) * Λ) - 1) =
            Real.exp (lf i * (xf j - (((pts (e.symm j)).2 : ℝ) / (s2 : ℝ)) * Λ)) := by
          rw [show Real.exp (lf i * xf j) + Real.exp (lf i * xf j) *
                (Real.exp (-lf i * (((pts (e.symm j)).2 : ℝ) / (s2 : ℝ)) * Λ) - 1) =
                Real.exp (lf i * xf j) * Real.exp (-lf i * (((pts (e.symm j)).2 : ℝ) / (s2 : ℝ)) * Λ) by ring,
              ← Real.exp_add]
          congr 1; ring
        rw [h1, hx_diff]
        have hpz : (p : ℝ) ^ (pts (e.symm j)).1 = Real.exp (((pts (e.symm j)).1 : ℝ) * lp) := by
          rw [hlp_eq, mul_comm ((pts (e.symm j)).1 : ℝ) (Real.log (p : ℝ)),
              Real.exp_mul, Real.exp_log hp_pos_r, Real.rpow_intCast]
        have hqz : (q : ℝ) ^ (pts (e.symm j)).2 = Real.exp (((pts (e.symm j)).2 : ℝ) * lq) := by
          rw [hlq_eq, mul_comm ((pts (e.symm j)).2 : ℝ) (Real.log (q : ℝ)),
              Real.exp_mul, Real.exp_log hq_pos_r, Real.rpow_intCast]
        rw [hpz, hqz, ← Real.exp_add, ← Real.rpow_intCast, ← Real.exp_mul]
        congr 1
        simp only [lf]; push_cast; ring
      calc ((s2 : ℝ) * ((pts (e.symm j)).1 : ℝ) + (s1 : ℝ) * ((pts (e.symm j)).2 : ℝ)) ^ (kf i) *
              ((p : ℝ) ^ (pts (e.symm j)).1 * (q : ℝ) ^ (pts (e.symm j)).2) ^ ((e.symm i).2.1 - (m : ℤ))
          = (((s2 : ℝ) / lp) ^ (kf i) * (xf j) ^ (kf i)) *
              (Real.exp (lf i * xf j) + Real.exp (lf i * xf j) *
                (Real.exp (-lf i * (((pts (e.symm j)).2 : ℝ) / (s2 : ℝ)) * Λ) - 1)) := by
            rw [hx_pow, hexp_eq]
        _ = ((s2 : ℝ) / lp) ^ (kf i) * ((xf j) ^ (kf i) * Real.exp (lf i * xf j) +
              (xf j) ^ (kf i) * Real.exp (lf i * xf j) *
                (Real.exp (-lf i * (((pts (e.symm j)).2 : ℝ) / (s2 : ℝ)) * Λ) - 1)) := by ring
    rw [hreidx, hNr_eq, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, hsum_kf,
        abs_mul, abs_of_pos (pow_pos (div_pos hs2_pos (by linarith only [hlp])) S_K)]
  -- Verify all hypotheses of Step5.abs_det_add_le!
  have hx_bound : ∀ j : Fin L, |xf j| ≤ X_tilde := by
    intro j
    have hb := hpts_bound (e.symm j)
    have hr : |((pts (e.symm j)).1 : ℝ)| ≤ (Rh : ℝ) := by exact_mod_cast hb.1
    have hs : |((pts (e.symm j)).2 : ℝ)| ≤ (Sh : ℝ) := by exact_mod_cast hb.2
    have hxf_eq : xf j = ((pts (e.symm j)).1 : ℝ) * lp + ((pts (e.symm j)).2 : ℝ) * lq +
        (((pts (e.symm j)).2 : ℝ) / (s2 : ℝ)) * Λ := by
      have : (s2 : ℝ) ≠ 0 := ne_of_gt hs2_pos
      simp only [xf, hΛ_eq]; field_simp; ring
    rw [hxf_eq]
    have h1 := abs_add_le (((pts (e.symm j)).1 : ℝ) * lp + ((pts (e.symm j)).2 : ℝ) * lq)
      ((((pts (e.symm j)).2 : ℝ) / (s2 : ℝ)) * Λ)
    have h2 := abs_add_le (((pts (e.symm j)).1 : ℝ) * lp) (((pts (e.symm j)).2 : ℝ) * lq)
    have hlp_pos : 0 < lp := by linarith only [hlp]
    have hlq_pos : 0 < lq := by linarith only [hlp, hlp_lq]
    have h3 : |((pts (e.symm j)).1 : ℝ) * lp| ≤ (Rh : ℝ) * lp := by
      rw [abs_mul, abs_of_pos hlp_pos]; exact mul_le_mul_of_nonneg_right hr (le_of_lt hlp_pos)
    have h4 : |((pts (e.symm j)).2 : ℝ) * lq| ≤ (Sh : ℝ) * lq := by
      rw [abs_mul, abs_of_pos hlq_pos]; exact mul_le_mul_of_nonneg_right hs (le_of_lt hlq_pos)
    have h5 : |(((pts (e.symm j)).2 : ℝ) / (s2 : ℝ)) * Λ| ≤ (Sh : ℝ) / (s2 : ℝ) * Λ := by
      rw [abs_mul, abs_div, abs_of_pos hs2_pos, abs_of_pos hΛ_pos]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs (le_of_lt hs2_pos)) (le_of_lt hΛ_pos)
    linarith only [h1, h2, h3, h4, h5, hShΛ_le1, hXmax_eq, hXtilde_eq]
  have hsum_lf : (∑ i : Fin L, |lf i|) * X_tilde ≤ C_max := by
    have hsum : ∑ i : Fin L, |lf i| = (K : ℝ) * (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      have h1 : ∑ i : Fin L, |lf i| = ∑ p : Fin K × Fin (2 * m + 1), |((p.2.1 : ℝ) - (m : ℝ))| :=
        Fintype.sum_equiv e.symm _ (fun p : Fin K × Fin (2 * m + 1) => |((p.2.1 : ℝ) - (m : ℝ))|) (fun _ => rfl)
      rw [h1, Fintype.sum_prod_type]
      simp only [sum_abs_sub_m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum, hCmax_eq]
  have hE_bound : ∀ i j : Fin L, |Ef i j| ≤ δ * X_tilde ^ (kf i) * Real.exp (|lf i| * X_tilde) := by
    intro i j
    simp only [Ef, Matrix.of_apply, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hlf_le : |lf i| ≤ (m : ℝ) := by
      have hi := (e.symm i).2.2
      have h1 : -((m : ℝ)) ≤ lf i := by simp only [lf]; linarith [Nat.cast_nonneg (α := ℝ) (e.symm i).2.1]
      have h2 : lf i ≤ (m : ℝ) := by
        have : ((e.symm i).2.1 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : (e.symm i).2.1 ≤ 2 * m)
        simp only [lf]; linarith
      exact abs_le.mpr ⟨h1, h2⟩
    have hs_le : |((pts (e.symm j)).2 : ℝ)| ≤ (Sh : ℝ) := by exact_mod_cast (hpts_bound (e.symm j)).2
    set u : ℝ := -lf i * (((pts (e.symm j)).2 : ℝ) / (s2 : ℝ)) * Λ
    have hu_le : |u| ≤ (m : ℝ) * ((Sh : ℝ) / (s2 : ℝ)) * Λ := by
      simp only [u, abs_mul, abs_neg, abs_div, abs_of_pos hs2_pos, abs_of_pos hΛ_pos]
      have h1 : |lf i| * (|((pts (e.symm j)).2 : ℝ)| / (s2 : ℝ)) ≤ (m : ℝ) * ((Sh : ℝ) / (s2 : ℝ)) :=
        mul_le_mul hlf_le (div_le_div_of_nonneg_right hs_le (le_of_lt hs2_pos)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hΛ_pos)
    have hexp_diff : |Real.exp u - 1| ≤ δ := by
      have h1 := Step5b.abs_exp_sub_one_le (le_trans hu_le hη_le)
      linarith only [h1, hu_le, hδ_eq]
    have hpow_le : |xf j| ^ (kf i) ≤ X_tilde ^ (kf i) := pow_le_pow_left₀ (abs_nonneg _) (hx_bound j) _
    have hexp_le : Real.exp (lf i * xf j) ≤ Real.exp (|lf i| * X_tilde) := by
      apply Real.exp_le_exp.mpr
      have h1 := le_abs_self (lf i * xf j)
      rw [abs_mul] at h1
      have h2 : |lf i| * |xf j| ≤ |lf i| * X_tilde := mul_le_mul_of_nonneg_left (hx_bound j) (abs_nonneg _)
      linarith only [h1, h2]
    have hprod1 : |xf j| ^ (kf i) * Real.exp (lf i * xf j) ≤ X_tilde ^ (kf i) * Real.exp (|lf i| * X_tilde) :=
      mul_le_mul hpow_le hexp_le (le_of_lt (Real.exp_pos _)) (pow_nonneg (le_of_lt hXtilde_pos) _)
    have hprod2 := mul_le_mul hprod1 hexp_diff (abs_nonneg _) (by positivity)
    linarith only [hprod2]
  have hk_half : ∀ i : Fin L, 2 * kf i + 1 ≤ L := by
    intro i
    have hk : kf i < K := (e.symm i).1.2
    have h2K : 2 * K ≤ K * (2 * m + 1) := by
      have := Nat.mul_le_mul_left K (by omega : 2 ≤ 2 * m + 1)
      linarith
    rw [hL_prod]; omega
  have hδ_nn : 0 ≤ δ := by rw [hδ_eq]; positivity
  have hupper := Step5.abs_det_add_le kf lf xf Ef (le_of_lt hXtilde_pos) hx_bound hC_pos hsum_lf
    hδ_nn hE_bound hk_half (by rw [hsum_kf, hN0_eq_sub]; exact hCN)
  rw [hsum_kf, hN0_eq_sub] at hupper
  -- 6. Combine hlower, hdenom_le, hN_det_factor, hupper and apply two_log_main_contra!
  have hcomb_ineq : (1 : ℝ) ≤
      (Real.exp ((L : ℝ) * (m : ℝ) * X_max) / ((∏ k : Fin K, (k.1.factorial : ℝ)) ^ (2 * m + 1))) *
      (((s2 : ℝ) / lp) ^ S_K *
        ((L.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) *
          Real.exp C_max * (1 + δ * ((N0 : ℝ) / C_max) ^ L) ^ L)) := by
    have hfac_pos : 0 < (∏ k : Fin K, (k.1.factorial : ℝ)) ^ (2 * m + 1) :=
      pow_pos (Finset.prod_pos fun k _ => Nat.cast_pos.mpr (Nat.factorial_pos _)) (2 * m + 1)
    have h1 : (∏ j : Fin K × Fin (2 * m + 1), (p : ℝ) ^ (m * (pts j).1.natAbs) * (q : ℝ) ^ (m * (pts j).2.natAbs)) /
          ((∏ k : Fin K, (k.1.factorial : ℝ)) ^ (2 * m + 1)) ≤
        Real.exp ((L : ℝ) * (m : ℝ) * X_max) / ((∏ k : Fin K, (k.1.factorial : ℝ)) ^ (2 * m + 1)) :=
      div_le_div_of_nonneg_right hdenom_le (le_of_lt hfac_pos)
    have h2 : |(N.map (algebraMap ℚ ℝ)).det| ≤
        ((s2 : ℝ) / lp) ^ S_K *
          ((L.factorial : ℝ) * X_tilde ^ S_K * (C_max ^ N0 / (N0.factorial : ℝ)) *
            Real.exp C_max * (1 + δ * ((N0 : ℝ) / C_max) ^ L) ^ L) := by
      rw [hN_det_factor]
      exact mul_le_mul_of_nonneg_left hupper (pow_nonneg (div_nonneg (le_of_lt hs2_pos) (by linarith only [hlp])) S_K)
    exact le_trans hlower (mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hfac_pos)))
  exact Step5b.two_log_main_contra hK1 hm10 rfl hL_prod hS_K_eq hN0_eq hXtilde_eq hL hlL_eq hlp hlp_lq hlL
    hm_ge_real hs2_hi hs2_pos hL_le_Lprob hK_ge_300lL hXtilde_pos hXtilde_le hC_pos hC_div_N0_le
    hδ_nn hpert_le hcomb_ineq

theorem two_log_contradiction {p q s1 s2 : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h13 : 13 ≤ p) (hpq : p < q)
    (hcop : Nat.Coprime s1 s2) (heq : p + p ^ s1 = q + q ^ s2)
    (hL : (30000000 : ℝ) ≤ Real.log ((p + p ^ s1 : ℕ) : ℝ))
    (hqL : (q : ℝ) < Real.log ((p + p ^ s1 : ℕ) : ℝ)) : False :=
  two_log_contradiction_aux hp hq h13 hpq hcop heq rfl hL hqL rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end OMA.A265402.Final

theorem OMA.solution : type_of% @OMA.S_oeis_a265402.main := by
  intro n hn
  constructor
  · intro hG
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      have h0 : (Finset.Icc 1 (1 - 1)).gcd (fun k => (2 * 1).choose (2 * k)) = 0 := by simp
      omega
    have hnp : ¬ IsPrimePow (2 * n - 1) := OMA.A265402.Step1.not_isPrimePow_of_gcd_eq n hn2 hG
    refine ⟨?_, hnp⟩
    by_contra hcomp
    have hall : ∀ k ∈ Finset.Icc 1 (n - 1), n ∣ (2 * n).choose (2 * k) := fun k hk => by
      have hd := Finset.gcd_dvd (s := Finset.Icc 1 (n - 1)) (f := fun k => (2 * n).choose (2 * k)) hk
      rwa [hG] at hd
    have hgood : OMA.A265402.Step2.AllGood n :=
      ⟨by omega, hcomp, OMA.A265402.Step1.kummer_step n (by omega) hcomp hall⟩
    have hn15 : n ≠ 15 := by
      rintro rfl
      exact hnp (by norm_num : Nat.Prime (2 * 15 - 1)).isPrimePow
    obtain ⟨p1, p2, s1, s2, hp1, hp2, h13, hp12, hcop, heq, hL, hqL⟩ :=
      OMA.A265402.Final.allGood_produces_two_log_instance hgood hn15
    exact OMA.A265402.Final.two_log_contradiction hp1 hp2 h13 hp12 hcop heq hL hqL
  · rintro ⟨hp, hnp⟩
    exact OMA.A265402.Step1.gcd_eq_of_prime n hp hnp
