import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H2_R1.H1 := by
  intro p q e hp hq hq2 he hdvd
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by rcases hq_odd with ⟨k, rfl⟩; have := hq.two_le; omega
  have hgeom : ∀ (a n : ℕ), 1 ≤ a → (a - 1) * (∑ i ∈ Finset.range n, a ^ i) = a ^ n - 1 := by
    intro a n ha
    have h1 : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
    zify [ha, h1]
    have := mul_geom_sum (a : ℤ) n
    linarith
  have hstep_cop : ∀ (a n : ℕ), 1 < a → q ∣ a - 1 → ¬ q ∣ n →
      (a ^ n - 1).factorization q = (a - 1).factorization q := by
    intro a n ha hqa hqn
    have hn0 : 0 < n := by
      by_contra h
      have hn0' : n = 0 := by omega
      subst hn0'
      exact hqn (dvd_zero q)
    set S : ℕ := ∑ i ∈ Finset.range n, a ^ i
    have hSpos : 0 < S := by
      have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn0
      have hle := Finset.single_le_sum (f := fun i => a ^ i) (fun _ _ => Nat.zero_le _) h0
      simp at hle; omega
    have hmod_a : (a : ZMod q) = 1 := by
      have h0 : ((a - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqa
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    have hmod_S : (S : ZMod q) = (n : ZMod q) := by
      simp [S, hmod_a]
    have hqS : ¬ q ∣ S := by
      intro hdiv
      have h0 : (S : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      rw [hmod_S] at h0
      exact hqn ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    rw [← hgeom a n (by omega), Nat.factorization_mul (by omega) hSpos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hqS, add_zero]
  have hstep_q : ∀ (a : ℕ), 1 < a → q ∣ a - 1 →
      (a ^ q - 1).factorization q = (a - 1).factorization q + 1 := by
    intro a ha hqa
    rcases hqa with ⟨t, ht⟩
    have ha_eq : a = 1 + t * q := by
      have h1 : a = 1 + (a - 1) := by omega
      linarith
    set S : ℕ := ∑ i ∈ Finset.range q, a ^ i
    have hSpos : 0 < S := by
      have h0 : 0 ∈ Finset.range q := Finset.mem_range.mpr hq.pos
      have hle := Finset.single_le_sum (f := fun i => a ^ i) (fun _ _ => Nat.zero_le _) h0
      simp at hle; omega
    have hpow_mod : ∀ i : ℕ, (a : ZMod (q ^ 2)) ^ i = 1 + (i : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have hq2_zero : ((q : ZMod (q ^ 2))) * (q : ZMod (q ^ 2)) = 0 := by
          have : ((q ^ 2 : ℕ) : ZMod (q ^ 2)) = 0 := ZMod.natCast_self (q ^ 2)
          simpa [sq] using this
        have ha_cast : (a : ZMod (q ^ 2)) = 1 + (t : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) := by
          rw [ha_eq]; push_cast; rfl
        calc (a : ZMod (q ^ 2)) ^ (i + 1)
            = (a : ZMod (q ^ 2)) ^ i * (a : ZMod (q ^ 2)) := pow_succ _ _
          _ = (1 + (i : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) *
              (1 + (t : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) := by rw [ih, ha_cast]
          _ = 1 + ((i + 1 : ℕ) : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) * (q : ZMod (q ^ 2)) := by
              push_cast; linear_combination (i : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) ^ 2 * hq2_zero
    have hsum_mod : (S : ZMod (q ^ 2)) = (q : ZMod (q ^ 2)) := by
      have h1 : (S : ZMod (q ^ 2)) = ∑ i ∈ Finset.range q,
          (1 + (i : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) := by
        dsimp only [S]
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.cast_pow]
        exact hpow_mod i
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hsum_i : ∑ i ∈ Finset.range q, i = q * ((q - 1) / 2) := by
        have h2 := Finset.sum_range_id_mul_two q
        rcases hq_odd with ⟨k, rfl⟩
        have hmul : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * ((2 * k + 1 - 1) / 2)) := by
          have hsub : 2 * k + 1 - 1 = 2 * k := by omega
          rw [hsub, show 2 * k / 2 = k by omega]; ring
        omega
      have hsum_mul_q : ((∑ i ∈ Finset.range q, i) * t * q : ℕ) ≡ 0 [MOD q ^ 2] := by
        rw [Nat.modEq_zero_iff_dvd, hsum_i]
        refine ⟨((q - 1) / 2) * t, ?_⟩; ring
      have hzero : (∑ i ∈ Finset.range q, (i : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) = 0 := by
        have hcast : (∑ i ∈ Finset.range q, (i : ZMod (q ^ 2)) * (t : ZMod (q ^ 2)) * (q : ZMod (q ^ 2))) =
            (((∑ i ∈ Finset.range q, i) * t * q : ℕ) : ZMod (q ^ 2)) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          push_cast; rfl
        rw [hcast, ZMod.natCast_eq_zero_iff]
        exact Nat.modEq_zero_iff_dvd.mp hsum_mul_q
      rw [hzero, add_zero]
    have hS_ge_q : q ≤ S := by
      calc q = ∑ _i ∈ Finset.range q, 1 := by simp
        _ ≤ ∑ i ∈ Finset.range q, a ^ i := Finset.sum_le_sum (fun i _ => Nat.one_le_pow i a (by omega))
    have hq_dvd_S : q ∣ S := by
      have h0 : ((S - q : ℕ) : ZMod (q ^ 2)) = 0 := by
        rw [Nat.cast_sub hS_ge_q, hsum_mod, sub_self]
      have hd2 : q ^ 2 ∣ S - q := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hd1 : q ∣ S - q := dvd_trans (dvd_pow_self q (by norm_num)) hd2
      have := dvd_add hd1 (dvd_refl q)
      rwa [Nat.sub_add_cancel hS_ge_q] at this
    have hq2_ndvd_S : ¬ q ^ 2 ∣ S := by
      intro hdiv
      have h0 : (S : ZMod (q ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      rw [hsum_mod] at h0
      have hqd : q ^ 2 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hle := Nat.le_of_dvd hq.pos hqd
      nlinarith
    have hSfac : S.factorization q = 1 := by
      have h1 : 1 ≤ S.factorization q := by
        rw [Nat.Prime.dvd_iff_one_le_factorization hq hSpos.ne'] at hq_dvd_S
        exact hq_dvd_S
      have h2 : ¬ 2 ≤ S.factorization q := by
        intro hge
        have : q ^ 2 ∣ S := by
          rw [hq.pow_dvd_iff_le_factorization hSpos.ne']; exact hge
        exact hq2_ndvd_S this
      omega
    rw [← hgeom a q (by omega), Nat.factorization_mul (by omega) hSpos.ne', Finsupp.add_apply, hSfac]
  have hlte : ∀ (n : ℕ), 0 < n → ∀ (a : ℕ), 1 < a → q ∣ a - 1 →
      (a ^ n - 1).factorization q = (a - 1).factorization q + n.factorization q := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn a ha hqa
      by_cases hqn : q ∣ n
      · rcases hqn with ⟨m, rfl⟩
        have hm_pos : 0 < m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          subst hm0
          simp at hn
        have hm_lt : m < q * m := by nlinarith
        have haq_gt1 : 1 < a ^ q := Nat.one_lt_pow hq.ne_zero ha
        have haq_dvd : q ∣ a ^ q - 1 := by
          rw [← hgeom a q (by omega)]
          exact dvd_mul_of_dvd_left hqa _
        have h1 := ih m hm_lt hm_pos (a ^ q) haq_gt1 haq_dvd
        rw [← pow_mul] at h1
        rw [h1, hstep_q a ha hqa, Nat.factorization_mul hq.ne_zero hm_pos.ne', Finsupp.add_apply,
          hq.factorization_self]
        omega
      · rw [hstep_cop a n ha hqa hqn, Nat.factorization_eq_zero_of_not_dvd hqn, add_zero]
  have hpe_gt1 : 1 < p ^ e := Nat.one_lt_pow he.ne' hp.one_lt
  have hp_ndvd_q : ¬ q ∣ p := by
    intro hqp
    have hd1 : q ∣ p ^ e := dvd_trans hqp (dvd_pow_self p he.ne')
    have h1 : q ∣ 1 := by
      have := (Nat.dvd_add_left hd1).mp (by rwa [add_comm] at hdvd)
      exact this
    exact hq.not_dvd_one h1
  have hq_ndvd_sub : ¬ q ∣ p ^ e - 1 := by
    intro hsub
    have hadd : q ∣ (p ^ e - 1) + (1 + p ^ e) := dvd_add hsub hdvd
    have heq : (p ^ e - 1) + (1 + p ^ e) = 2 * p ^ e := by omega
    rw [heq] at hadd
    rcases hq.dvd_mul.mp hadd with h2 | hpe
    · have := Nat.le_of_dvd (by norm_num) h2; omega
    · exact hp_ndvd_q (hq.dvd_of_dvd_pow hpe)
  have hprod_eq : (p ^ e - 1) * (1 + p ^ e) = p ^ (2 * e) - 1 := by
    have h1 : 1 ≤ p ^ e := by omega
    have h2 : 1 ≤ p ^ (2 * e) := Nat.one_le_pow _ _ hp.pos
    zify [h1, h2]
    rw [pow_mul']; ring
  have hstep_2e : (1 + p ^ e).factorization q = (p ^ (2 * e) - 1).factorization q := by
    rw [← hprod_eq, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvd_sub, zero_add]
  haveI : Fact q.Prime := ⟨hq⟩
  have hpZ_ne0 : (p : ZMod q) ≠ 0 := fun h => hp_ndvd_q ((ZMod.natCast_eq_zero_iff _ _).mp h)
  set d : ℕ := orderOf (p : ZMod q)
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isUnit_iff_ne_zero.mpr hpZ_ne0).isOfFinOrder
  have hd_dvd_2e : d ∣ 2 * e := by
    apply orderOf_dvd_of_pow_eq_one
    have h0 : ((p ^ (2 * e) - 1 : ℕ) : ZMod q) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, ← hprod_eq]
      exact dvd_mul_of_dvd_right hdvd _
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have hd_dvd_q1 : d ∣ q - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one hpZ_ne0
  rcases hd_dvd_2e with ⟨m, hm⟩
  rcases hd_dvd_q1 with ⟨r, hr⟩
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hm
    omega
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    simp at hr
    omega
  have hpd_gt1 : 1 < p ^ d := Nat.one_lt_pow hd_pos.ne' hp.one_lt
  have hpd_dvd : q ∣ p ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one]
    rw [pow_orderOf_eq_one, sub_self]
  have h1 : (p ^ (2 * e) - 1).factorization q = (p ^ d - 1).factorization q + m.factorization q := by
    rw [hm, pow_mul]
    exact hlte m hm_pos (p ^ d) hpd_gt1 hpd_dvd
  have h2 : (p ^ (q - 1) - 1).factorization q = (p ^ d - 1).factorization q + r.factorization q := by
    rw [hr, pow_mul]
    exact hlte r hr_pos (p ^ d) hpd_gt1 hpd_dvd
  have hqr : ¬ q ∣ r := by
    intro hdiv
    have hle1 : q ≤ r := Nat.le_of_dvd hr_pos hdiv
    have hle2 : r ≤ q - 1 := by nlinarith
    omega
  have hqd : ¬ q ∣ d := by
    intro hdiv
    have hle1 : q ≤ d := Nat.le_of_dvd hd_pos hdiv
    have hle2 : d ≤ q - 1 := Nat.le_of_dvd (by omega) ⟨r, hr⟩
    omega
  have hq2_ndvd : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hm_fac : m.factorization q = e.factorization q := by
    have h2e := congrArg (fun x => x.factorization q) hm
    rw [Nat.factorization_mul (by norm_num) he.ne', Nat.factorization_mul hd_pos.ne' hm_pos.ne',
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq2_ndvd,
      Nat.factorization_eq_zero_of_not_dvd hqd, zero_add, zero_add] at h2e
    exact h2e.symm
  rw [hstep_2e, h1, h2, Nat.factorization_eq_zero_of_not_dvd hqr, add_zero, hm_fac]
