import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R2.H1 := by
  intro p q e hp hp3 hq1 he hpe hdvd
  have hp5 : 5 ≤ p := by
    have : p ≠ 4 := fun h => by subst h; norm_num at hp
    omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set k : ℕ := e / p
  have he_eq : k * p = e := Nat.div_mul_cancel hpe
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
    rw [hk0, zero_mul] at he_eq
    omega
  set a : ℕ := q ^ k
  have ha2 : 2 ≤ a := le_trans (by omega : 2 ≤ q) (Nat.le_self_pow hk_pos.ne' q)
  have hqe_eq : q ^ e = a ^ p := by rw [← he_eq, pow_mul]
  rw [hqe_eq] at hdvd ⊢
  haveI : Fact p.Prime := ⟨hp⟩
  have hp_dvd_a1 : p ∣ a + 1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hdvd ⊢
    push_cast at hdvd ⊢
    rwa [ZMod.pow_card] at hdvd
  refine ⟨hp_dvd_a1, ?_⟩
  have hdiv_exact : a + 1 ∣ a ^ p + 1 := by
    simpa using hp_odd.nat_add_dvd_pow_add_pow a 1
  set M : ℕ := (a ^ p + 1) / (a + 1)
  have hM_mul : (a + 1) * M = a ^ p + 1 := Nat.mul_div_cancel' hdiv_exact
  have hM_int : (M : ℤ) = ∑ i ∈ Finset.range p, (-(a : ℤ)) ^ i := by
    have hgeom : (-(a : ℤ) - 1) * (∑ i ∈ Finset.range p, (-(a : ℤ)) ^ i) = (-(a : ℤ)) ^ p - 1 :=
      mul_geom_sum (-(a : ℤ)) p
    have hneg : (-(a : ℤ)) ^ p = -((a : ℤ) ^ p) := hp_odd.neg_pow (a : ℤ)
    rw [hneg] at hgeom
    have hmul_int : ((a : ℤ) + 1) * (M : ℤ) = (a : ℤ) ^ p + 1 := by exact_mod_cast hM_mul
    have hpos : ((a : ℤ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    linarith
  have hpow2 : 2 * p + 1 ≤ 2 ^ (p - 1) := by
    have hgen : ∀ n : ℕ, 4 ≤ n → 2 * (n + 1) + 1 ≤ 2 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h4 : n = 3
        · subst h4; decide
        · have := ih (by omega)
          rw [pow_succ]; omega
    have := hgen (p - 1) (by omega)
    rwa [show p - 1 + 1 = p by omega] at this
  have hM_gt_p : p < M := by
    have h1 : a * (2 * p + 1) ≤ a ^ p := by
      calc a * (2 * p + 1) ≤ a * 2 ^ (p - 1) := Nat.mul_le_mul_left a hpow2
        _ ≤ a * a ^ (p - 1) := Nat.mul_le_mul_left a (Nat.pow_le_pow_left ha2 (p - 1))
        _ = a ^ p := by rw [← pow_succ', show p - 1 + 1 = p by omega]
    have h2 : (a + 1) * p < (a + 1) * M := by
      rw [hM_mul]
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left h2
  have hM_mod_p2 : (M : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
    rcases hp_dvd_a1 with ⟨t, ht⟩
    have ha_int : (-(a : ℤ)) = 1 - (t : ℤ) * (p : ℤ) := by
      have h1 : (a : ℤ) + 1 = (p : ℤ) * (t : ℤ) := by exact_mod_cast ht
      linarith
    have hpow_mod : ∀ i : ℕ, (-(a : ZMod (p ^ 2))) ^ i =
        1 - (i : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have hp2_zero : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
          have : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
          simpa [sq] using this
        have hcast : -(a : ZMod (p ^ 2)) = 1 - (t : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
          have h := congrArg (Int.cast (R := ZMod (p ^ 2))) ha_int
          simpa using h
        calc (-(a : ZMod (p ^ 2))) ^ (i + 1)
            = (-(a : ZMod (p ^ 2))) ^ i * (-(a : ZMod (p ^ 2))) := pow_succ _ _
          _ = (1 - (i : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
              (1 - (t : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by rw [ih, hcast]
          _ = 1 - ((i + 1 : ℕ) : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
              push_cast; linear_combination (i : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) ^ 2 * hp2_zero
    have h1 : (M : ZMod (p ^ 2)) = ∑ i ∈ Finset.range p,
        (1 - (i : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
      have hcastM : (M : ZMod (p ^ 2)) = ((M : ℤ) : ZMod (p ^ 2)) := by simp
      rw [hcastM, hM_int, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Int.cast_pow, Int.cast_neg, Int.cast_natCast]
      exact hpow_mod i
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hsum_i : ∑ i ∈ Finset.range p, i = p * ((p - 1) / 2) := by
      have h2 := Finset.sum_range_id_mul_two p
      rcases hp_odd with ⟨m, rfl⟩
      have hmul : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * ((2 * m + 1 - 1) / 2)) := by
        have hsub : 2 * m + 1 - 1 = 2 * m := by omega
        rw [hsub, show 2 * m / 2 = m by omega]; ring
      omega
    have hzero : (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
      have hcast : (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) =
          (((∑ i ∈ Finset.range p, i) * t * p : ℕ) : ZMod (p ^ 2)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; push_cast; rfl
      rw [hcast, ZMod.natCast_eq_zero_iff, hsum_i]
      refine ⟨((p - 1) / 2) * t, ?_⟩; ring
    rw [hzero, sub_zero]
  have hp_dvd_M : p ∣ M := by
    have h0 : ((M - p : ℕ) : ZMod (p ^ 2)) = 0 := by
      rw [Nat.cast_sub hM_gt_p.le, hM_mod_p2, sub_self]
    have hd2 : p ^ 2 ∣ M - p := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hd1 : p ∣ M - p := dvd_trans (dvd_pow_self p (by norm_num)) hd2
    have := dvd_add hd1 (dvd_refl p)
    rwa [Nat.sub_add_cancel hM_gt_p.le] at this
  have hp2_ndvd_M : ¬ p ^ 2 ∣ M := by
    intro hdiv
    have h0 : (M : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    rw [hM_mod_p2] at h0
    have hle := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    nlinarith
  have hMp_gt1 : 1 < M / p := by
    have hmul := Nat.mul_div_cancel' hp_dvd_M
    nlinarith
  obtain ⟨r, hrP, hr_dvd_Mp⟩ := Nat.exists_prime_and_dvd (by omega : M / p ≠ 1)
  have hr_ne_p : r ≠ p := by
    intro heq
    have : p ^ 2 ∣ M := by
      rw [← Nat.mul_div_cancel' hp_dvd_M, sq]
      exact mul_dvd_mul_left p (heq ▸ hr_dvd_Mp)
    exact hp2_ndvd_M this
  have hr_dvd_M : r ∣ M := dvd_trans hr_dvd_Mp (Nat.div_dvd_of_dvd hp_dvd_M)
  have hr_dvd_ap1 : r ∣ a ^ p + 1 := dvd_trans hr_dvd_M ⟨a + 1, by rw [mul_comm]; exact hM_mul.symm⟩
  have hM_odd : M % 2 = 1 := by
    have h2 : (M : ZMod 2) = 1 := by
      have hcast : (M : ZMod 2) = ((M : ℤ) : ZMod 2) := by simp
      rw [hcast, hM_int, Int.cast_sum]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rcases Nat.even_or_odd a with ⟨m, hm⟩ | ⟨m, hm⟩
      · have ha0 : -(a : ZMod 2) = 0 := by
          rw [hm]; push_cast; rw [← two_mul, h20, zero_mul, neg_zero]
        rw [show p = (p - 1) + 1 by omega, Finset.sum_range_succ']
        simp [Int.cast_pow, Int.cast_neg, ha0]
      · have ha1 : -(a : ZMod 2) = 1 := by
          rw [hm]; push_cast; rw [h20, zero_mul, zero_add]; decide
        have hp2 : (p : ZMod 2) = 1 := by
          rcases hp_odd with ⟨u, rfl⟩; push_cast; rw [h20, zero_mul, zero_add]
        simp [Int.cast_pow, Int.cast_neg, ha1, hp2]
    have hne : M % 2 ≠ 0 := by
      intro h0
      have hd2 : 2 ∣ M := Nat.dvd_of_mod_eq_zero h0
      have : (M : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd2
      rw [h2] at this; exact one_ne_zero this
    omega
  have hr_ne_2 : r ≠ 2 := by
    intro h2; subst h2
    have := Nat.mod_eq_zero_of_dvd hr_dvd_M; omega
  haveI : Fact r.Prime := ⟨hrP⟩
  have hap_neg1 : (a : ZMod r) ^ p = -1 := by
    have h0 : ((a ^ p + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr_dvd_ap1
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have ha_ne0 : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hap_neg1
    have h10 : (1 : ZMod r) = 0 := by linear_combination hap_neg1
    exact one_ne_zero h10
  have hneg1_ne1 : (-1 : ZMod r) ≠ 1 := by
    intro h
    have h20 : (2 : ZMod r) = 0 := by
      have : (1 : ZMod r) + 1 = 0 := by linear_combination -h
      simpa [one_add_one_eq_two] using this
    have hr2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h20
    have := Nat.le_of_dvd (by norm_num) hr2
    have := hrP.two_le; omega
  have ha_ne_neg1 : (a : ZMod r) ≠ -1 := by
    intro hneg
    have hMr : (M : ZMod r) = (p : ZMod r) := by
      have hcast : (M : ZMod r) = ((M : ℤ) : ZMod r) := by simp
      rw [hcast, hM_int, Int.cast_sum]
      have hna : -(a : ZMod r) = 1 := by rw [hneg, neg_neg]
      simp [Int.cast_pow, Int.cast_neg, hna]
    have h0 : (M : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr_dvd_M
    rw [hMr] at h0
    have hrp : r ∣ p := (ZMod.natCast_eq_zero_iff _ _).mp h0
    exact hr_ne_p ((Nat.prime_dvd_prime_iff_eq hrP hp).mp hrp)
  have ha_ne_1 : (a : ZMod r) ≠ 1 := by
    intro h1
    rw [h1, one_pow] at hap_neg1
    exact hneg1_ne1 hap_neg1.symm
  have hord_dvd : orderOf (a : ZMod r) ∣ 2 * p := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hap_neg1]
    ring
  have hord_ndvd_p : ¬ orderOf (a : ZMod r) ∣ p := by
    intro hd
    have := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hap_neg1] at this
    exact hneg1_ne1 this
  have hord_ndvd_2 : ¬ orderOf (a : ZMod r) ∣ 2 := by
    intro hd
    have hsq : (a : ZMod r) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hfac : ((a : ZMod r) - 1) * ((a : ZMod r) + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact ha_ne_1 (sub_eq_zero.mp h1)
    · exact ha_ne_neg1 (eq_neg_of_add_eq_zero_left h2)
  have hord_eq : orderOf (a : ZMod r) = 2 * p := by
    have hpos : 0 < orderOf (a : ZMod r) := orderOf_pos_iff.mpr (isUnit_iff_ne_zero.mpr ha_ne0).isOfFinOrder
    have hdiv_list : orderOf (a : ZMod r) ∣ 2 * p := hord_dvd
    by_cases h2 : 2 ∣ orderOf (a : ZMod r)
    · rcases h2 with ⟨u, hu⟩
      have hup : u ∣ p := by
        rw [hu] at hdiv_list
        exact (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp hdiv_list
      rcases (Nat.dvd_prime hp).mp hup with rfl | rfl
      · exfalso; apply hord_ndvd_2; rw [hu]
      · exact hu
    · have hcop : Nat.Coprime (orderOf (a : ZMod r)) 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
      have hp_div : orderOf (a : ZMod r) ∣ p := hcop.dvd_of_dvd_mul_left hdiv_list
      exact absurd hp_div hord_ndvd_p
  have h2p_dvd : 2 * p ∣ r - 1 := by
    rw [← hord_eq]
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one ha_ne0
  exact ⟨r, hrP, h2p_dvd, hr_dvd_ap1⟩
