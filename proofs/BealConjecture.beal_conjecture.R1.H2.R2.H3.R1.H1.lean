import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H2.R2.H3.R1.H1`

Establishes oddness of `u, v`, `w % 4 = 1`, pairwise coprimality via `Nat.coprime_self_add_right`,
and the exact sum-of-two-squares descent for `(u^2)^p + (v^2)^p = 2 * w^p` (`p ≥ 5` prime).
A single binomial expansion of `x^p + y^p = (s - y)^p + y^p` (`s = x + y`) in `ℤ` yields
`Q = p * y^(p - 1) + T` where `s ∣ T` and `p ∣ s → p^2 ∣ T`, simultaneously giving
`gcd(M, Q) ∣ p` and exact valuation `p ∥ Q`, followed by `ZMod.exists_sq_eq_neg_one_iff` and
`exists_eq_pow_of_mul_eq_pow`.
-/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H3_R1.H1 := by
  intro p u v w hp hp5 hv _ _ huv heq
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hodd
  have hsq8 : ∀ {n : ℕ}, n % 2 = 1 → n ^ 2 % 8 = 1 := fun {n} hn => by
    rw [Nat.pow_mod]
    rcases (by omega : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7) with h | h | h | h <;> rw [h]
  have hp2e : ∀ {n : ℕ}, n ^ (2 * p) % 2 = n % 2 := fun {n} => by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [h, zero_pow (by omega)]; rfl
    · rw [h, one_pow]; rfl
  have huv_mod2 : (u + v) % 2 = 0 := by
    have h2 := congrArg (· % 2) heq
    rw [← pow_mul, ← pow_mul, Nat.add_mod, hp2e, hp2e, Nat.mul_mod_right] at h2; omega
  have hu1 : u % 2 = 1 := by
    by_contra h
    have hg : 2 ∣ u.gcd v := Nat.dvd_gcd ⟨u / 2, by omega⟩ ⟨v / 2, by omega⟩
    rw [huv.gcd_eq_one] at hg; omega
  have hv1 : v % 2 = 1 := by omega
  have hw4 : w % 4 = 1 := by
    have h2w8 : (2 * w ^ p) % 8 = 2 := by
      rw [← heq, Nat.add_mod, Nat.pow_mod (u ^ 2), hsq8 hu1, one_pow,
        Nat.pow_mod (v ^ 2), hsq8 hv1, one_pow]; decide
    have hwp4 : w ^ p % 4 = 1 := by omega
    have hw_odd : w % 2 = 1 := by
      by_contra h
      have h0 : w ^ p % 2 = 0 := by
        rw [Nat.pow_mod, show w % 2 = 0 by omega, zero_pow hp.ne_zero]; rfl
      omega
    obtain ⟨m, hm⟩ := hodd
    have hwp : w ^ p % 4 = w % 4 := by
      have hwsq : w ^ 2 % 4 = 1 := by have := hsq8 hw_odd; omega
      rw [hm, pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod (w ^ 2), hwsq]; simp
    omega
  have hcop_w : ∀ {a b : ℕ}, a.Coprime b → (a ^ 2) ^ p + (b ^ 2) ^ p = 2 * w ^ p → a.Coprime w :=
    fun {a b} hab h => by
      have h1 : ((a ^ 2) ^ p).Coprime (w ^ p) :=
        (h ▸ Nat.coprime_self_add_right.mpr
          ((((hab.pow_left 2).pow_right 2).pow_left p).pow_right p)).coprime_dvd_right
          (dvd_mul_left _ _)
      rw [Nat.coprime_pow_left_iff hp.pos, Nat.coprime_pow_left_iff (by decide : 0 < 2),
        Nat.coprime_pow_right_iff hp.pos] at h1
      exact h1
  refine ⟨hu1, hv1, hw4, hcop_w huv heq, hcop_w huv.symm (by rw [add_comm]; exact heq), ?_⟩
  set x := u ^ 2
  set y := v ^ 2
  have hxy_cop : x.Coprime y := (huv.pow_left 2).pow_right 2
  have hypos : 0 < y := by positivity
  set M := (x + y) / 2
  set Q := (x ^ p + y ^ p) / (x + y)
  have h2M : x + y = 2 * M := by
    have hx4 : x % 4 = 1 := by have := hsq8 hu1; omega
    have hy4 : y % 4 = 1 := by have := hsq8 hv1; omega
    omega
  have hMpos : 0 < M := by omega
  have hMQ : M * Q = w ^ p := by
    have h2 : 2 * (M * Q) = 2 * w ^ p := by
      calc 2 * (M * Q) = (x + y) * Q := by rw [h2M]; ring
        _ = x ^ p + y ^ p := Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow x y)
        _ = 2 * w ^ p := heq
    omega
  set s : ℤ := ((x + y : ℕ) : ℤ)
  set T : ℤ := ∑ k ∈ Finset.range (p - 1),
    s ^ (k + 1) * (-(y : ℤ)) ^ (p - (k + 2)) * (p.choose (k + 2) : ℤ)
  have hQ_eq : (Q : ℤ) = (p : ℤ) * (y : ℤ) ^ (p - 1) + T := by
    have hmul : s * (Q : ℤ) = (x : ℤ) ^ p + (y : ℤ) ^ p := by
      have hN : (x + y) * Q = x ^ p + y ^ p :=
        Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow x y)
      dsimp only [s]
      exact_mod_cast hN
    have hbin := add_pow s (-(y : ℤ)) p
    rw [show s + -(y : ℤ) = (x : ℤ) by dsimp [s]; push_cast; ring, Finset.sum_range_succ'] at hbin
    rw [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Odd.neg_pow hodd] at hbin
    have hsum2 : s * (Q : ℤ) = s * ∑ j ∈ Finset.range p,
        s ^ j * (-(y : ℤ)) ^ (p - (j + 1)) * (p.choose (j + 1) : ℤ) := by
      rw [Finset.mul_sum]
      have h1 : s * (Q : ℤ) = ∑ j ∈ Finset.range p,
          s ^ (j + 1) * (-(y : ℤ)) ^ (p - (j + 1)) * (p.choose (j + 1) : ℤ) := by
        linarith only [hmul, hbin]
      rw [h1]; exact Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
    have hQ1 := mul_left_cancel₀ (by dsimp [s]; omega : s ≠ 0) hsum2
    have hrange : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
    rw [hrange, Finset.sum_range_succ'] at hQ1
    have hev : Even (p - 1) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
    rw [pow_zero, one_mul, zero_add, Nat.choose_one_right, Even.neg_pow hev,
      mul_comm ((y : ℤ) ^ (p - 1)) (p : ℤ)] at hQ1
    exact hQ1.trans (add_comm _ _)
  have hS_dvd_T : s ∣ T := Finset.dvd_sum fun k _ =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self s (by omega : k + 1 ≠ 0)) _) _
  have hcommon : ∀ q : ℕ, q.Prime → q ∣ M → q ∣ Q → q = p := fun q hq hqM hqQ => by
    have hqS : q ∣ x + y := dvd_trans hqM ⟨2, by omega⟩
    have hqpyZ : (q : ℤ) ∣ ((p * y ^ (p - 1) : ℕ) : ℤ) := by
      push_cast
      exact (dvd_add_left (dvd_trans (Int.natCast_dvd_natCast.mpr hqS) hS_dvd_T)).mp
        (hQ_eq ▸ Int.natCast_dvd_natCast.mpr hqQ)
    rcases hq.dvd_mul.mp (Int.natCast_dvd_natCast.mp hqpyZ) with hqp | hqy
    · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    · exfalso; have hy' := hq.dvd_of_dvd_pow hqy
      exact hq.ne_one (Nat.eq_one_of_dvd_one
        (hxy_cop.gcd_eq_one ▸ Nat.dvd_gcd ((Nat.dvd_add_left hy').mp hqS) hy'))
  by_cases hpM : p ∣ M
  · have hpS : p ∣ x + y := dvd_trans hpM ⟨2, by omega⟩
    have hps : (p : ℤ) ∣ s := Int.natCast_dvd_natCast.mpr hpS
    have hpw : p ∣ w := hp.dvd_of_dvd_pow (hMQ ▸ dvd_mul_of_dvd_left hpM Q)
    have hnpv : ¬ p ∣ v := fun hpv => by
      have hpy : p ∣ y := dvd_pow hpv (by decide : 2 ≠ 0)
      exact hp.ne_one (Nat.eq_one_of_dvd_one
        (huv.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow ((Nat.dvd_add_left hpy).mp hpS)) hpv))
    have hp4 : p % 4 = 1 := by
      have : Fact p.Prime := ⟨hp⟩
      have huv0 : (u : ZMod p) ^ 2 + (v : ZMod p) ^ 2 = 0 := by
        have hZ := (ZMod.natCast_eq_zero_iff (u ^ 2 + v ^ 2) p).mpr hpS
        push_cast at hZ; exact hZ
      have hv0 : (v : ZMod p) ≠ 0 := fun h => hnpv ((ZMod.natCast_eq_zero_iff v p).mp h)
      have hsq : ((u : ZMod p) * (v : ZMod p)⁻¹) ^ 2 = -1 := by
        rw [mul_pow, inv_pow, eq_neg_of_add_eq_zero_left huv0, neg_mul,
          mul_inv_cancel₀ (pow_ne_zero 2 hv0)]
      have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨_, by rw [← sq, hsq]⟩
      omega
    have hpQ : p ∣ Q := Int.natCast_dvd_natCast.mp
      (hQ_eq.symm ▸ dvd_add (dvd_mul_right _ _) (dvd_trans hps hS_dvd_T))
    have hp2T : (p : ℤ) ^ 2 ∣ T := Finset.dvd_sum fun k _ => by
      rcases k with _ | k
      · have h1 : (p : ℤ) * (p : ℤ) ∣ s * (p.choose 2 : ℤ) :=
          mul_dvd_mul hps (Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by decide) (by omega)))
        rw [sq]; exact dvd_trans h1 ⟨(-(y : ℤ)) ^ (p - 2), by ring⟩
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_trans (pow_dvd_pow_of_dvd hps 2) (pow_dvd_pow s (by omega : 2 ≤ k + 1 + 1))) _) _
    have hnot_p2Q : ¬ p ^ 2 ∣ Q := fun hp2Q => by
      have h1 : (p : ℤ) ^ 2 ∣ (p : ℤ) * (y : ℤ) ^ (p - 1) :=
        (dvd_add_left hp2T).mp (hQ_eq ▸ (by exact_mod_cast hp2Q : (p : ℤ) ^ 2 ∣ (Q : ℤ)))
      have hdvd : p * p ∣ p * y ^ (p - 1) := by rw [← sq]; exact_mod_cast h1
      exact hnpv (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow ((Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd)))
    obtain ⟨Q1, hQ1⟩ := hpQ
    have hnot_pQ1 : ¬ p ∣ Q1 := fun ⟨k, hk⟩ => hnot_p2Q ⟨k, by rw [hQ1, hk]; ring⟩
    have hcop_pM : (p * M).Coprime Q1 := Nat.coprime_of_dvd fun q hq hqpM hqQ1 => by
      rcases hq.dvd_mul.mp hqpM with hqp | hqM
      · exact hnot_pQ1 ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp ▸ hqQ1)
      · exact hnot_pQ1 (hcommon q hq hqM (hQ1 ▸ dvd_mul_of_dvd_right hqQ1 p) ▸ hqQ1)
    have hfac' : (p * M) * Q1 = w ^ p := by
      calc (p * M) * Q1 = M * (p * Q1) := by ring
        _ = w ^ p := by rw [← hQ1, hMQ]
    obtain ⟨c1, hc1⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop_pM.gcd_eq_one) hfac'
    obtain ⟨a, rfl⟩ := hp.dvd_of_dvd_pow (hc1 ▸ dvd_mul_right p M)
    have hM_eq : M = p ^ (p - 1) * a ^ p := Nat.eq_of_mul_eq_mul_left hp.pos (by
      rw [hc1, mul_pow, ← mul_assoc, ← pow_succ', show p - 1 + 1 = p by omega])
    have ha0 : 0 < a := by
      by_contra h; rw [show a = 0 by omega, zero_pow hp.ne_zero, mul_zero] at hM_eq; omega
    have haw : a ∣ w := dvd_trans (dvd_mul_left a p)
      ((Nat.pow_dvd_pow_iff hp.ne_zero).mp ⟨Q1, by rw [← hc1, hfac']⟩)
    exact ⟨a, ha0, haw, Or.inr ⟨hp4, hpw, by rw [h2M, hM_eq]; ring⟩⟩
  · have hcopMQ : M.Coprime Q :=
      Nat.coprime_of_dvd fun q hq hqM hqQ => hpM (hcommon q hq hqM hqQ ▸ hqM)
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcopMQ.gcd_eq_one) hMQ
    have ha0 : 0 < a := by
      by_contra h; rw [show a = 0 by omega, zero_pow hp.ne_zero] at ha; omega
    exact ⟨a, ha0, (Nat.pow_dvd_pow_iff hp.ne_zero).mp ⟨Q, by rw [← ha, hMQ]⟩,
      Or.inl (by rw [h2M, ha])⟩
