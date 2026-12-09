import OMAReductions.R_oeis_a107655_R1

private def sq1 (m x : ℕ) : ℕ := (x * x) % m
private def sq4 (m x : ℕ) : ℕ := sq1 m (sq1 m (sq1 m (sq1 m x)))
private def sq8 (m x : ℕ) : ℕ := sq4 m (sq4 m x)
private def sq16 (m x : ℕ) : ℕ := sq8 m (sq8 m x)

private lemma sq1_eq (m x : ℕ) : sq1 m x = x ^ 2 % m := by simp only [sq1, sq]

private lemma sq4_eq (m x : ℕ) : sq4 m x = x ^ (2 ^ 4) % m := by
  simp only [sq4, sq1_eq]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
  rfl

private lemma sq8_eq (m x : ℕ) : sq8 m x = x ^ (2 ^ 8) % m := by
  simp only [sq8, sq4_eq]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
  rfl

private lemma sq16_eq (m x : ℕ) : sq16 m x = x ^ (2 ^ 16) % m := by
  simp only [sq16, sq8_eq]
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← pow_mul]
  rfl

private def powMod16 (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, c =>
    if c == 0 then 1 % m
    else
      let h := powMod16 a m k (c / 2)
      let s := (h * h) % m
      if c % 2 == 1 then (s * a) % m else s

private lemma powMod16_eq (a m : ℕ) :
    ∀ k c, c < 2 ^ k → powMod16 a m k c = a ^ c % m := by
  intro k
  induction k with
  | zero =>
    intro c hc
    have hc0 : c = 0 := by omega
    subst hc0
    simp [powMod16]
  | succ k ih =>
    intro c hc
    simp only [powMod16]
    by_cases h0 : c = 0
    · subst h0; simp
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      have hdiv : c / 2 < 2 ^ k := by rw [pow_succ'] at hc; omega
      rw [ih (c / 2) hdiv]
      by_cases hodd : c % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have heq : c = 2 * (c / 2) + 1 := by omega
        calc
          ((a ^ (c / 2) % m * (a ^ (c / 2) % m)) % m * a) % m
              = ((a ^ (c / 2) * a ^ (c / 2)) * a) % m := by simp only [Nat.mul_mod, Nat.mod_mod]
          _ = a ^ c % m := by congr 1; conv_rhs => rw [heq, pow_succ, two_mul, pow_add]
      · simp only [hodd, ↓reduceIte]
        have heq : c = 2 * (c / 2) := by omega
        calc
          (a ^ (c / 2) % m * (a ^ (c / 2) % m)) % m
              = (a ^ (c / 2) * a ^ (c / 2)) % m := by simp only [Nat.mul_mod, Nat.mod_mod]
          _ = a ^ c % m := by congr 1; conv_rhs => rw [heq, two_mul, pow_add]

private def checkChainAux (a m eTarget vTarget : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | eAcc, vPrev, [] => eAcc == eTarget && vPrev == vTarget
  | eAcc, vPrev, (c, vNext) :: rest =>
    c < 2 ^ 16 &&
    (sq16 m vPrev * powMod16 a m 16 c) % m == vNext &&
    checkChainAux a m eTarget vTarget (eAcc * 2 ^ 16 + c) vNext rest

private def checkChain (a m eTarget vTarget : ℕ) (steps : List (ℕ × ℕ)) : Bool :=
  checkChainAux a m eTarget vTarget 0 (1 % m) steps

private lemma checkChainAux_sound (a m eTarget vTarget : ℕ) :
    ∀ steps eAcc vPrev,
      vPrev = a ^ eAcc % m →
      checkChainAux a m eTarget vTarget eAcc vPrev steps = true →
      a ^ eTarget % m = vTarget := by
  intro steps
  induction steps with
  | nil =>
    intro eAcc vPrev hv h
    simp only [checkChainAux, Bool.and_eq_true, beq_iff_eq] at h
    rw [← h.1, ← h.2, hv]
  | cons hd tl ih =>
    rcases hd with ⟨c, vNext⟩
    intro eAcc vPrev hv h
    simp only [checkChainAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hc, hvstep⟩, hrest⟩
    have hvnext : vNext = a ^ (eAcc * 2 ^ 16 + c) % m := by
      rw [← hvstep, sq16_eq, powMod16_eq a m 16 c hc, hv]
      calc
        ((a ^ eAcc % m) ^ (2 ^ 16) % m * (a ^ c % m)) % m
            = ((a ^ eAcc) ^ (2 ^ 16) * a ^ c) % m := by
              simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
        _ = a ^ (eAcc * 2 ^ 16 + c) % m := by rw [← pow_mul, ← pow_add]
    exact ih (eAcc * 2 ^ 16 + c) vNext hvnext hrest

private lemma checkChain_sound {a m eTarget vTarget : ℕ} {steps : List (ℕ × ℕ)}
    (h : checkChain a m eTarget vTarget steps = true) :
    a ^ eTarget % m = vTarget :=
  checkChainAux_sound a m eTarget vTarget steps 0 (1 % m) (by simp) h

private lemma proth_prime {p a k : ℕ} (hp2 : 2 < p) (hk : 1 ≤ k)
    (h2k : 2 ^ k ∣ p - 1) (hsq : p < (2 ^ k) ^ 2)
    (hpow : a ^ ((p - 1) / 2) % p = p - 1) : p.Prime := by
  have hodd : p % 2 = 1 := by
    have h2 : 2 ∣ p - 1 := dvd_trans (dvd_pow_self 2 (by omega)) h2k
    omega
  have hfull : a ^ (p - 1) % p = 1 := by
    have heq : p - 1 = (p - 1) / 2 + (p - 1) / 2 := by omega
    rw [heq, pow_add, Nat.mul_mod, hpow]
    have hmul : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
      zify [show 1 ≤ p by omega, show 2 ≤ p by omega]
      ring
    rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  by_contra hcomp
  let r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrp : r ∣ p := Nat.minFac_dvd p
  have hrsq : r ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hcomp
  have hrodd : r % 2 = 1 := by
    by_contra heven
    have hr2 : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
    have hp2' : 2 ∣ p := dvd_trans hr2 hrp
    omega
  have _ : Fact r.Prime := ⟨hr⟩
  have ha_full : (a : ZMod r) ^ (p - 1) = 1 := by
    rw [← Nat.cast_pow]
    have h1 : (1 : ZMod r) = ((1 : ℕ) : ZMod r) := Nat.cast_one.symm
    rw [h1, ZMod.natCast_eq_natCast_iff', ← Nat.mod_mod_of_dvd _ hrp, hfull]
  have ha_half : (a : ZMod r) ^ ((p - 1) / 2) ≠ 1 := by
    intro heq
    rw [← Nat.cast_pow] at heq
    have h1 : (1 : ZMod r) = ((1 : ℕ) : ZMod r) := Nat.cast_one.symm
    rw [h1, ZMod.natCast_eq_natCast_iff', ← Nat.mod_mod_of_dvd _ hrp, hpow] at heq
    have hr_dvd_p2 : r ∣ p - 2 := by
      have hr1 : 1 < r := hr.one_lt
      rw [Nat.mod_eq_of_lt hr1] at heq
      exact ⟨(p - 1) / r, by
        have := Nat.div_add_mod (p - 1) r
        omega⟩
    have hr_dvd_2 : r ∣ 2 := by
      have : p = (p - 2) + 2 := by omega
      exact (Nat.dvd_add_right hr_dvd_p2).mp (this ▸ hrp)
    have hle2 := Nat.le_of_dvd (by decide) hr_dvd_2
    have hge2 := hr.two_le
    omega
  let d := orderOf (a : ZMod r)
  have hd_dvd_pm1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one ha_full
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
    rw [h0] at hd_dvd_pm1
    have := zero_dvd_iff.mp hd_dvd_pm1
    omega)
  have hd_ndvd_half : ¬ d ∣ (p - 1) / 2 := fun hdiv => by
    rcases hdiv with ⟨t, ht⟩
    apply ha_half
    rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
  have h2k_dvd_d : 2 ^ k ∣ d := by
    rw [(by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hd_pos.ne']
    have hpm1_ge : k ≤ (p - 1).factorization 2 :=
      ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization (by omega)).mp h2k
    by_contra! hlt
    rcases hd_dvd_pm1 with ⟨m, hm⟩
    have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hm; omega
    have hfac : (p - 1).factorization 2 = d.factorization 2 + m.factorization 2 := by
      rw [hm, Nat.factorization_mul hd_pos.ne' hm0, Finsupp.add_apply]
    have h2m : 2 ∣ m := ((by decide : Nat.Prime 2).dvd_iff_one_le_factorization hm0).mpr (by omega)
    rcases h2m with ⟨t, rfl⟩
    apply hd_ndvd_half
    have hm' : p - 1 = 2 * (d * t) := by rw [hm]; ring
    exact ⟨t, by omega⟩
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : p - 1 ≠ 0)] at ha_full
    exact zero_ne_one ha_full
  have hd_dvd_rm1 : d ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have hd_lt_r : d < r := lt_of_le_of_lt (Nat.le_of_dvd (by have := hr.two_le; omega) hd_dvd_rm1)
    (by have := hr.two_le; omega)
  have h2k_lt_r : 2 ^ k < r := lt_of_le_of_lt (Nat.le_of_dvd hd_pos h2k_dvd_d) hd_lt_r
  have h2k_sq : (2 ^ k) ^ 2 < r ^ 2 := Nat.pow_lt_pow_left h2k_lt_r (by decide)
  omega

private lemma prime_p11 : Nat.Prime 123834728449 :=
  proth_prime (a := 7) (k := 21) (by decide) (by decide) (by decide) (by decide)
    (checkChain_sound (steps := [(14, 59049430604), (27280, 49339920147), (0, 123834728448)]) rfl)

private lemma prime_p13 : Nat.Prime 17832200896513 :=
  proth_prime (a := 5) (k := 25) (by decide) (by decide) (by decide) (by decide)
    (checkChain_sound (steps := [(2075, 2560806845216), (61696, 6527673325894), (0, 17832200896512)]) rfl)

private lemma prime_p15 : Nat.Prime 3851755393646593 :=
  proth_prime (a := 5) (k := 28) (by decide) (by decide) (by decide) (by decide)
    (checkChain_sound (steps := [(6, 15625), (55187, 3633410335153720), (22528, 3358717899368765), (0, 3851755393646592)]) rfl)

private lemma card_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  rw [h.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]

private lemma card_divisors_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm]

private lemma witness_prime {n p : ℕ} (hp : p.Prime) (hphi : p - 1 = 2 ^ n) (hlt : p < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n :=
  ⟨p, hp.one_lt, by rw [Nat.totient_prime hp, card_divisors_prime hp, hphi], hlt⟩

private lemma witness_pq {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hphi : (p - 1) * (q - 1) = 4 ^ n) (hlt : p * q < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  refine ⟨p * q, by have := hp.two_le; have := hq.two_le; nlinarith, ?_, hlt⟩
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq,
    card_divisors_mul_coprime hcop, card_divisors_prime hp, card_divisors_prime hq]
  exact hphi

private lemma witness_base_q {n b q db phib : ℕ} (hq : q.Prime) (hcop : Nat.Coprime b q)
    (hb : 0 < b) (hdb : b.divisors.card = db) (hphib : b.totient = phib)
    (hphi : phib * (q - 1) = (db * 2) ^ n) (hlt : b * q < 14 ^ n) :
    ∃ m : ℕ, 1 < m ∧ m.totient = m.divisors.card ^ n ∧ m < 14 ^ n := by
  refine ⟨b * q, by have := hq.two_le; nlinarith, ?_, hlt⟩
  rw [Nat.totient_mul hcop, hphib, Nat.totient_prime hq,
    card_divisors_mul_coprime hcop, hdb, card_divisors_prime hq]
  exact hphi

theorem OMA.solution : OMA.R_oeis_a107655_R1.H1 := by
  intro n h1 h17
  interval_cases n
  · exact witness_prime (p := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact witness_prime (p := 5) (by norm_num) (by norm_num) (by norm_num)
  · exact witness_pq (p := 5) (q := 17) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  · exact witness_prime (p := 17) (by norm_num) (by norm_num) (by norm_num)
  · exact witness_pq (p := 5) (q := 257) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  · exact witness_pq (p := 17) (q := 257) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  · exact witness_base_q (b := 4) (q := 139969) (db := 3) (phib := 2)
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact witness_prime (p := 257) (by norm_num) (by norm_num) (by norm_num)
  · exact witness_pq (p := 5) (q := 65537) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  · exact witness_pq (p := 17) (q := 65537) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  · exact witness_base_q (b := 18) (q := 123834728449) (db := 6) (phib := 6)
      prime_p11 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact witness_pq (p := 257) (q := 65537) (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
  · exact witness_base_q (b := 18) (q := 17832200896513) (db := 6) (phib := 6)
      prime_p13 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact witness_base_q (b := 148) (q := 17832200896513) (db := 6) (phib := 72)
      prime_p13 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact witness_base_q (b := 12) (q := 3851755393646593) (db := 6) (phib := 4)
      prime_p15 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  · exact witness_prime (p := 65537) (by norm_num) (by norm_num) (by norm_num)
