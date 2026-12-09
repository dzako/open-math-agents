import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2.H1 := by
  intro p e hp he_odd hk2
  set k : ℕ := padicValNat 3 e
  have he_pos : 0 < e := by
    by_contra h0; have : e = 0 := by omega
    subst this; simp [k] at hk2
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3k_dvd : 3 ^ k ∣ e := pow_padicValNat_dvd
  rcases h3k_dvd with ⟨u, hu⟩
  have hu_odd : Odd u := by
    rcases Nat.even_or_odd u with ⟨v, hv⟩ | hodd
    · exfalso
      have he_even : Even e := ⟨3 ^ k * v, by rw [hu, hv]; ring⟩
      rcases he_even with ⟨a, ha⟩
      rcases he_odd with ⟨b, hb⟩
      omega
    · exact hodd
  set b : ℕ := p ^ (3 ^ (k - 1))
  have hb_ge8 : 8 ≤ b := by
    have h1 : 3 ≤ 3 ^ (k - 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (3 ^ (k - 1)) := Nat.pow_le_pow_right (by norm_num) h1
      _ ≤ p ^ (3 ^ (k - 1)) := Nat.pow_le_pow_left hp.two_le _
  set M : ℕ := b ^ 2 - b + 1
  have hM_mul : (b + 1) * M = b ^ 3 + 1 := by
    have h1 : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
    dsimp only [M]
    zify [h1]; ring
  have hM_gt3 : 3 < M := by
    have : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
    nlinarith
  have hM_odd : M % 2 = 1 := by
    have h1 : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
    have h2 : 2 ∣ b ^ 2 - b := by
      have : b ^ 2 - b = b * (b - 1) := by zify [h1, (show 1 ≤ b by omega)]; ring
      rw [this]
      rcases Nat.even_or_odd b with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact ⟨v * (b - 1), by rw [hv]; ring⟩
      · refine ⟨b * v, ?_⟩
        have hb1 : b - 1 = 2 * v := by omega
        rw [hb1]; ring
    rcases h2 with ⟨w, hw⟩
    dsimp only [M]; omega
  have h9_ndvd_M : ¬ 9 ∣ M := by
    intro h9
    have h3M : 3 ∣ M := dvd_trans (by decide : 3 ∣ 9) h9
    have hM_mod9 : (M : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h9
    have h1 : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
    have hM_eq : (M : ZMod 9) = (b : ZMod 9) ^ 2 - (b : ZMod 9) + 1 := by
      have hcast : ((M : ℕ) : ZMod 9) = ((b ^ 2 - b + 1 : ℕ) : ZMod 9) := rfl
      rw [hcast, Nat.cast_add, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    rw [hM_eq] at hM_mod9
    have hbad : ∀ x : ZMod 9, x ^ 2 - x + 1 ≠ 0 := by decide
    exact hbad (b : ZMod 9) hM_mod9
  have hex_q : ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q ∣ M := by
    by_cases h3M : 3 ∣ M
    · have hM3_gt1 : 1 < M / 3 := by
        have := Nat.mul_div_cancel' h3M; omega
      obtain ⟨q, hqP, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : M / 3 ≠ 1)
      have hq3 : q ≠ 3 := by
        intro heq; subst heq
        have : 9 ∣ M := by
          rw [← Nat.mul_div_cancel' h3M]
          exact mul_dvd_mul_left 3 hq_dvd
        exact h9_ndvd_M this
      exact ⟨q, hqP, hq3, dvd_trans hq_dvd (Nat.div_dvd_of_dvd h3M)⟩
    · obtain ⟨q, hqP, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : M ≠ 1)
      have hq3 : q ≠ 3 := fun heq => h3M (heq ▸ hq_dvd)
      exact ⟨q, hqP, hq3, hq_dvd⟩
  obtain ⟨q, hqP, hq3, hq_dvd_M⟩ := hex_q
  have hq2 : q ≠ 2 := by
    intro h2; subst h2
    have := Nat.mod_eq_zero_of_dvd hq_dvd_M; omega
  have hpm_eq : b ^ 3 = p ^ (3 ^ k) := by
    dsimp only [b]
    rw [← pow_mul, ← pow_succ, show k - 1 + 1 = k by omega]
  have hq_dvd_pm1 : q ∣ p ^ (3 ^ k) + 1 := by
    rw [← hpm_eq, ← hM_mul]
    exact dvd_mul_of_dvd_right hq_dvd_M _
  have hq_dvd_pe1 : q ∣ p ^ e + 1 := by
    have hdvd_u : p ^ (3 ^ k) + 1 ∣ (p ^ (3 ^ k)) ^ u + 1 := by
      simpa using hu_odd.nat_add_dvd_pow_add_pow (p ^ (3 ^ k)) 1
    rw [hu, pow_mul]
    exact dvd_trans hq_dvd_pm1 hdvd_u
  refine ⟨q, hqP, hq_dvd_pe1, ?_⟩
  haveI : Fact q.Prime := ⟨hqP⟩
  have hpm_neg1 : (p : ZMod q) ^ (3 ^ k) = -1 := by
    have h0 : ((p ^ (3 ^ k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_pm1
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hp_ne0 : (p : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.pow_pos (by norm_num)).ne'] at hpm_neg1
    exact one_ne_zero (by linear_combination hpm_neg1 : (1 : ZMod q) = 0)
  have hneg1_ne1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h20 : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by linear_combination -h
      simpa [one_add_one_eq_two] using this
    have hq_dvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h20
    have := Nat.le_of_dvd (by norm_num) hq_dvd2
    have := hqP.two_le; omega
  have hord_dvd : orderOf (p : ZMod q) ∣ 2 * 3 ^ k := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hpm_neg1]
    ring
  have hord_ndvd_3k : ¬ orderOf (p : ZMod q) ∣ 3 ^ k := by
    intro hd
    have := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hpm_neg1] at this
    exact hneg1_ne1 this
  have hord_ndvd_prev : ¬ orderOf (p : ZMod q) ∣ 2 * 3 ^ (k - 1) := by
    intro hd
    have hpow1 : (p : ZMod q) ^ (2 * 3 ^ (k - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hb2_eq : (b : ZMod q) ^ 2 = 1 := by
      dsimp only [b]; push_cast
      rw [← pow_mul, mul_comm]; exact hpow1
    have hM0 : (b : ZMod q) ^ 2 - (b : ZMod q) + 1 = 0 := by
      have h0 : ((M : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_M
      have h1 : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
      have hcast : ((M : ℕ) : ZMod q) = (b : ZMod q) ^ 2 - (b : ZMod q) + 1 := by
        dsimp only [M]; rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
      rwa [hcast] at h0
    have hfac : ((b : ZMod q) - 1) * ((b : ZMod q) + 1) = 0 := by linear_combination hb2_eq
    rcases mul_eq_zero.mp hfac with hb1 | hbn1
    · have hb_eq1 : (b : ZMod q) = 1 := sub_eq_zero.mp hb1
      rw [hb_eq1] at hM0
      exact one_ne_zero (by linear_combination hM0 : (1 : ZMod q) = 0)
    · have hb_eqn1 : (b : ZMod q) = -1 := eq_neg_of_add_eq_zero_left hbn1
      rw [hb_eqn1] at hM0
      have h30 : (3 : ZMod q) = 0 := by
        have : (1 : ZMod q) + 1 + 1 = 0 := by linear_combination hM0
        norm_num at this; exact this
      have hq_dvd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h30
      exact hq3 ((Nat.prime_dvd_prime_iff_eq hqP (by decide)).mp hq_dvd3)
  set d : ℕ := orderOf (p : ZMod q)
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isUnit_iff_ne_zero.mpr hp_ne0).isOfFinOrder
  have h2_dvd_d : 2 ∣ d := by
    by_contra h2
    have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    exact hord_ndvd_3k (hcop.dvd_of_dvd_mul_left hord_dvd)
  rcases h2_dvd_d with ⟨v, hv⟩
  have hv_dvd : v ∣ 3 ^ k := by
    rw [hv] at hord_dvd
    exact (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp hord_dvd
  obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hv_dvd
  have hjeq : j = k := by
    by_contra hne
    have hjle : j ≤ k - 1 := by omega
    apply hord_ndvd_prev
    rw [hv]
    exact mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 hjle)
  rw [hv, hjeq]
