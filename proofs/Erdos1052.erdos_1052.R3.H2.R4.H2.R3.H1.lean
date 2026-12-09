import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R4.H2.R3.H1

If `d ∣ 1 + 2 ^ a` (`0 < a`) and every prime factor of `d` is `≤ B`, then every `p ∈ d.primeFactors`
is an odd prime `p ≤ B` dividing `2 ^ (2 * a) - 1`. Writing `a = p ^ e * b` (`p ∤ b`) and
`g = Nat.gcd (2 * b) (p - 1)`, we have `p ∣ 2 ^ g - 1` and `2 * a = g * m * p ^ e` with `p ∤ m`.
By Lifting the Exponent for odd primes `p`, `v_p(x ^ m - 1) = v_p(x - 1)` when `p ∤ m` and
`v_p(x ^ p - 1) ≤ v_p(x - 1) + 1`, giving
`d.factorization p ≤ (2 ^ (p - 1) - 1).factorization p + a.factorization p`.
Multiplying over `p ∈ d.primeFactors` yields `d ≤ (∏ p ∈ (Icc 3 B).filter Nat.Prime, (2 ^ (p - 1) - 1)) * a`.
-/

open Finset

private lemma val_pow_sub_one_of_not_dvd (p x m : ℕ) (hp : p.Prime) (hx : 1 < x)
    (hpx : p ∣ x - 1) (hpm : ¬ p ∣ m) :
    (x ^ m - 1).factorization p = (x - 1).factorization p := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => hpm (h0 ▸ dvd_zero p)
  have hdvd : x - 1 ∣ x ^ m - 1 := by
    have h := Nat.sub_dvd_pow_sub_pow x 1 m
    simpa using h
  set Q : ℕ := (x ^ m - 1) / (x - 1)
  have hmul : (x - 1) * Q = x ^ m - 1 := Nat.mul_div_cancel' hdvd
  have hQ_ne0 : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    have : 1 < x ^ m := one_lt_pow₀ hx hm_pos.ne'
    omega
  have hnot_dvd : ¬ p ∣ Q := by
    intro hpQ
    have : Fact p.Prime := ⟨hp⟩
    have hgeom : ((x : ℤ) - 1) * (∑ i ∈ Finset.range m, (x : ℤ) ^ i) = (x : ℤ) ^ m - 1 := by
      have h := geom_sum_mul (x : ℤ) m
      linarith
    have hQZ : (Q : ℤ) = ∑ i ∈ Finset.range m, (x : ℤ) ^ i := by
      have h1 : ((x : ℤ) - 1) * (Q : ℤ) = (x : ℤ) ^ m - 1 := by
        have h1' : (x - 1) * Q = x ^ m - 1 := hmul
        have hxm : 1 ≤ x ^ m := Nat.one_le_pow m x (by omega)
        zify [show 1 ≤ x by omega, hxm] at h1'
        exact h1'
      have hx0 : ((x : ℤ) - 1) ≠ 0 := by omega
      exact mul_left_cancel₀ hx0 (h1.trans hgeom.symm)
    have hx_mod : (x : ZMod p) = 1 := by
      have h0 : ((x - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpx
      have hcast : ((x - 1 : ℕ) : ZMod p) = (x : ZMod p) - 1 := by
        simpa using Nat.cast_sub (show 1 ≤ x by omega)
      rw [hcast] at h0
      linear_combination h0
    have hQ_mod : ((Q : ℤ) : ZMod p) = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff Q p).mpr hpQ
    rw [hQZ] at hQ_mod
    push_cast at hQ_mod
    simp only [hx_mod, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hQ_mod
    exact hpm ((ZMod.natCast_eq_zero_iff m p).mp hQ_mod)
  rw [← hmul, Nat.factorization_mul (by omega) hQ_ne0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnot_dvd, add_zero]

private lemma val_pow_prime_sub_one_le (p x : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hx : 1 < x)
    (hpx : p ∣ x - 1) :
    (x ^ p - 1).factorization p ≤ (x - 1).factorization p + 1 := by
  have hdvd : x - 1 ∣ x ^ p - 1 := by simpa using Nat.sub_dvd_pow_sub_pow x 1 p
  set Q : ℕ := (x ^ p - 1) / (x - 1)
  have hmul : (x - 1) * Q = x ^ p - 1 := Nat.mul_div_cancel' hdvd
  have hQ_ne0 : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    have : 1 < x ^ p := one_lt_pow₀ hx hp.ne_zero
    omega
  have hnot_p2 : ¬ p ^ 2 ∣ Q := by
    intro hp2Q
    obtain ⟨t, ht⟩ := hpx
    have ht_pos : 0 < t := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at ht; omega
    have hx_eq : x = p * t + 1 := by omega
    have hbin : ((p : ℤ) ^ 3 * (t : ℤ)) ∣ ((x : ℤ) ^ p - 1 - (p : ℤ) ^ 2 * (t : ℤ)) := by
      have hxZ : (x : ℤ) = (p : ℤ) * (t : ℤ) + 1 := by exact_mod_cast hx_eq
      rw [hxZ, add_pow, Finset.sum_range_succ']
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
      have hidx : (∑ k ∈ Finset.range p, ((p : ℤ) * (t : ℤ)) ^ (k + 1) * (p.choose (k + 1) : ℤ)) =
          (∑ k ∈ Finset.range (p - 1), ((p : ℤ) * (t : ℤ)) ^ (k + 2) * (p.choose (k + 2) : ℤ)) +
          ((p : ℤ) * (t : ℤ)) * (p : ℤ) := by
        have hpeq : p = (p - 1) + 1 := by omega
        conv_lhs => rw [hpeq]
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_one_right, pow_one, zero_add]
        rw [← hpeq]
      have hgoal_eq : (∑ k ∈ Finset.range p, ((p : ℤ) * (t : ℤ)) ^ (k + 1) * (p.choose (k + 1) : ℤ)) +
            1 - 1 - (p : ℤ) ^ 2 * (t : ℤ) =
          ∑ k ∈ Finset.range (p - 1), ((p : ℤ) * (t : ℤ)) ^ (k + 2) * (p.choose (k + 2) : ℤ) := by
        rw [hidx]; ring
      rw [hgoal_eq]
      apply Finset.dvd_sum
      intro k _
      cases k with
      | zero =>
        simp only [zero_add]
        obtain ⟨c, hc⟩ := hp.dvd_choose_self (by omega : 2 ≠ 0) (by omega : 2 < p)
        refine ⟨(t : ℤ) * (c : ℤ), ?_⟩
        rw [hc]; push_cast; ring
      | succ k' =>
        refine ⟨((p : ℤ) * (t : ℤ)) ^ k' * (t : ℤ) ^ 2 * (p.choose (k' + 3) : ℤ), ?_⟩
        have hpe : ((p : ℤ) * (t : ℤ)) ^ (k' + 1 + 2) =
            (p : ℤ) ^ 3 * (t : ℤ) * (((p : ℤ) * (t : ℤ)) ^ k' * (t : ℤ) ^ 2) := by
          rw [show k' + 1 + 2 = k' + 3 by omega, pow_add]; ring
        rw [hpe]; ring
    obtain ⟨c, hc⟩ := hbin
    have hpt0 : (p : ℤ) * (t : ℤ) ≠ 0 := by positivity
    have hmulZ : (p : ℤ) * (t : ℤ) * (Q : ℤ) = (x : ℤ) ^ p - 1 := by
      have h1 : (p * t) * Q = x ^ p - 1 := by rw [← ht]; exact hmul
      have hxp : 1 ≤ x ^ p := Nat.one_le_pow p x (by omega)
      zify [hxp] at h1
      exact h1
    have hQsub : (p : ℤ) ^ 2 ∣ (Q : ℤ) - (p : ℤ) := by
      refine ⟨c, mul_left_cancel₀ hpt0 ?_⟩
      linear_combination hmulZ + hc
    have hp2QZ : (p : ℤ) ^ 2 ∣ (Q : ℤ) := by exact_mod_cast hp2Q
    have hp2p : (p : ℤ) ^ 2 ∣ (p : ℤ) := by simpa using dvd_sub hp2QZ hQsub
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos (Int.natCast_dvd_natCast.mp (by simpa using hp2p))
    nlinarith
  have hQv_le : Q.factorization p ≤ 1 := by
    by_contra h2
    have hge2 : 2 ≤ Q.factorization p := by omega
    exact hnot_p2 ((hp.pow_dvd_iff_le_factorization hQ_ne0).mpr hge2)
  rw [← hmul, Nat.factorization_mul (by omega) hQ_ne0, Finsupp.add_apply]
  omega

private lemma val_pow_prime_pow_sub_one_le (p x e : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hx : 1 < x)
    (hpx : p ∣ x - 1) :
    (x ^ (p ^ e) - 1).factorization p ≤ (x - 1).factorization p + e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul]
    have hx_pe_gt1 : 1 < x ^ p ^ e := one_lt_pow₀ hx (pow_pos hp.pos e).ne'
    have hpx_pe : p ∣ x ^ p ^ e - 1 :=
      hpx.trans (by simpa using Nat.sub_dvd_pow_sub_pow x 1 (p ^ e))
    have hstep := val_pow_prime_sub_one_le p (x ^ p ^ e) hp hp3 hx_pe_gt1 hpx_pe
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R3.H1 := by
  intro B
  let P : Finset ℕ := (Finset.Icc 3 B).filter Nat.Prime
  let C : ℕ := ∏ p ∈ P, (2 ^ (p - 1) - 1)
  refine ⟨C, fun a d ha hdvd hsmooth => ?_⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hdvd; exact absurd hdvd (by positivity)
  have hfac_d : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
  have hsub_P : d.primeFactors ⊆ P := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ 1 + 2 ^ a := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
    have hpne2 : p ≠ 2 := by
      rintro rfl
      have hodd : Odd (1 + 2 ^ a) := by
        rw [add_comm]
        exact (Nat.even_pow.mpr ⟨even_two, ha.ne'⟩).add_one
      exact hodd.not_two_dvd_nat hpd
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hsmooth p hp⟩, hpp⟩
  have hval_le : ∀ p ∈ d.primeFactors,
      d.factorization p ≤ (2 ^ (p - 1) - 1).factorization p + a.factorization p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpP : p ∈ P := hsub_P hp
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1
    have hpd : p ∣ 1 + 2 ^ a := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
    have h2a_dvd : 1 + 2 ^ a ∣ 2 ^ (2 * a) - 1 := by
      refine ⟨2 ^ a - 1, ?_⟩
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
      have h2 : 1 ≤ 2 ^ (2 * a) := Nat.one_le_pow (2 * a) 2 (by omega)
      zify [h1, h2]
      rw [show (2 : ℤ) ^ (2 * a) = ((2 : ℤ) ^ a) ^ 2 by rw [pow_mul', pow_two]]
      ring
    have hd_dvd_2a : d ∣ 2 ^ (2 * a) - 1 := hdvd.trans h2a_dvd
    have h2a_ne0 : 2 ^ (2 * a) - 1 ≠ 0 := by
      have : 1 < 2 ^ (2 * a) := one_lt_pow₀ (by omega) (by omega)
      omega
    have hdv_le : d.factorization p ≤ (2 ^ (2 * a) - 1).factorization p :=
      (Nat.factorization_le_iff_dvd hd_pos.ne' h2a_ne0).mpr hd_dvd_2a p
    let e : ℕ := a.factorization p
    let b : ℕ := a / p ^ e
    have hab : p ^ e * b = a := Nat.mul_div_cancel' (Nat.ordProj_dvd a p)
    have hpb_not : ¬ p ∣ b := by
      intro hpb
      have hdvd_next : p ^ (e + 1) ∣ a := by
        rw [pow_succ, ← hab]
        exact Nat.mul_dvd_mul_left _ hpb
      have hle := (hpp.pow_dvd_iff_le_factorization ha.ne').mp hdvd_next
      omega
    have hp2b_not : ¬ p ∣ 2 * b := by
      intro h2b
      rcases hpp.dvd_mul.mp h2b with h2 | hb
      · have := Nat.le_of_dvd (by decide) h2; omega
      · exact hpb_not hb
    let g : ℕ := Nat.gcd (2 * b) (p - 1)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (2 * b) (by omega)
    have hg_dvd_2b : g ∣ 2 * b := Nat.gcd_dvd_left _ _
    have hg_dvd_p1 : g ∣ p - 1 := Nat.gcd_dvd_right _ _
    let m : ℕ := (2 * b) / g
    have hgm : g * m = 2 * b := Nat.mul_div_cancel' hg_dvd_2b
    have hpm_not : ¬ p ∣ m := fun hpm => hp2b_not (hpm.trans ⟨g, by rw [mul_comm m g, hgm]⟩)
    -- Show p ∣ 2 ^ g - 1 using Fermat's little theorem and p ∣ 2 ^ (2 * a) - 1
    have hpg : p ∣ 2 ^ g - 1 := by
      have : Fact p.Prime := ⟨hpp⟩
      have h2_ne0 : (2 : ZMod p) ≠ 0 := by
        intro h0
        have := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        have := Nat.le_of_dvd (by decide) this; omega
      let u : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2_ne0
      have hu_2a : u ^ (2 * a) = 1 := by
        apply Units.ext
        dsimp only [u]
        simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        have h0 : ((2 ^ (2 * a) - 1 : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (hpd.trans h2a_dvd)
        have hcast : ((2 ^ (2 * a) - 1 : ℕ) : ZMod p) = (2 : ZMod p) ^ (2 * a) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by omega))]; push_cast; rfl
        rw [hcast] at h0
        linear_combination h0
      have hu_p1 : u ^ (p - 1) = 1 := by
        have h := pow_card_eq_one (x := u)
        rwa [ZMod.card_units_eq_totient, Nat.totient_prime hpp] at h
      have hord_dvd_p1 : orderOf u ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hu_p1
      have hord_dvd_2a : orderOf u ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr hu_2a
      have hcop_ord : Nat.Coprime (orderOf u) (p ^ e) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, hpp.coprime_iff_not_dvd]
        intro hd
        have hle := Nat.le_of_dvd (by omega) (hd.trans hord_dvd_p1)
        omega
      have hord_dvd_2b : orderOf u ∣ 2 * b := by
        have h2a_eq : 2 * a = p ^ e * (2 * b) := by rw [← hab]; ring
        rw [h2a_eq] at hord_dvd_2a
        exact hcop_ord.dvd_of_dvd_mul_left hord_dvd_2a
      have hord_dvd_g : orderOf u ∣ g := Nat.dvd_gcd hord_dvd_2b hord_dvd_p1
      have hu_g : u ^ g = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_g
      have hval : (2 : ZMod p) ^ g = 1 := by
        have := congrArg Units.val hu_g
        simpa [u] using this
      have h0 : ((2 ^ g - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub (Nat.one_le_pow g 2 (by omega))]; push_cast; linear_combination hval
      exact (ZMod.natCast_eq_zero_iff _ _).mp h0
    -- Apply LTE
    have h2a_eq : 2 ^ (2 * a) = ((2 ^ g) ^ m) ^ (p ^ e) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      calc 2 * a = 2 * (p ^ e * b) := by rw [hab]
        _ = (2 * b) * p ^ e := by ring
        _ = (g * m) * p ^ e := by rw [hgm]
        _ = g * (m * p ^ e) := by ring
    have h2g_gt1 : 1 < 2 ^ g := one_lt_pow₀ (by omega) hg_pos.ne'
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => hpm_not (h0 ▸ dvd_zero p)
    have h2gm_gt1 : 1 < (2 ^ g) ^ m := one_lt_pow₀ h2g_gt1 hm_pos.ne'
    have hpgm : p ∣ (2 ^ g) ^ m - 1 :=
      hpg.trans (by simpa using Nat.sub_dvd_pow_sub_pow (2 ^ g) 1 m)
    have hstep1 : (((2 ^ g) ^ m) ^ (p ^ e) - 1).factorization p ≤
        ((2 ^ g) ^ m - 1).factorization p + e :=
      val_pow_prime_pow_sub_one_le p ((2 ^ g) ^ m) e hpp hp3 h2gm_gt1 hpgm
    have hstep2 : ((2 ^ g) ^ m - 1).factorization p = (2 ^ g - 1).factorization p :=
      val_pow_sub_one_of_not_dvd p (2 ^ g) m hpp h2g_gt1 hpg hpm_not
    have hstep3 : (2 ^ g - 1).factorization p ≤ (2 ^ (p - 1) - 1).factorization p := by
      obtain ⟨k, hk⟩ := hg_dvd_p1
      have hdvd_g_p1 : 2 ^ g - 1 ∣ 2 ^ (p - 1) - 1 := by
        rw [hk, pow_mul]
        simpa using Nat.sub_dvd_pow_sub_pow (2 ^ g) 1 k
      have hne0 : 2 ^ (p - 1) - 1 ≠ 0 := by
        have : 1 < 2 ^ (p - 1) := one_lt_pow₀ (by omega) (by omega)
        omega
      exact (Nat.factorization_le_iff_dvd (by omega) hne0).mpr hdvd_g_p1 p
    rw [h2a_eq] at hdv_le
    omega
  -- Multiply over p ∈ d.primeFactors
  have hprod_a_le : ∏ p ∈ d.primeFactors, p ^ a.factorization p ≤ a := by
    have hfa : a = ∏ p ∈ a.primeFactors, p ^ a.factorization p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha.ne']
      rw [Finsupp.prod, Nat.support_factorization]
    have h1 : ∏ p ∈ d.primeFactors, p ^ a.factorization p =
        ∏ p ∈ d.primeFactors ∩ a.primeFactors, p ^ a.factorization p := by
      refine (Finset.prod_subset Finset.inter_subset_left fun p _ hp => ?_).symm
      have hnot : p ∉ a.primeFactors := fun ha_mem => hp (Finset.mem_inter.mpr ⟨‹_›, ha_mem⟩)
      rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]
    rw [h1]
    conv_rhs => rw [hfa]
    exact Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right fun p _ _ =>
      Nat.one_le_pow _ p (Nat.prime_of_mem_primeFactors ‹_›).pos
  have hprod_C_le : ∏ p ∈ d.primeFactors, p ^ (2 ^ (p - 1) - 1).factorization p ≤ C := by
    calc ∏ p ∈ d.primeFactors, p ^ (2 ^ (p - 1) - 1).factorization p
        ≤ ∏ p ∈ d.primeFactors, (2 ^ (p - 1) - 1) := by
          apply Finset.prod_le_prod'
          intro p hp
          have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub_P hp)).1).1
          have hpos : 0 < 2 ^ (p - 1) - 1 := by
            have : 1 < 2 ^ (p - 1) := one_lt_pow₀ (by omega) (by omega)
            omega
          exact Nat.le_of_dvd hpos (Nat.ordProj_dvd _ p)
      _ ≤ ∏ p ∈ P, (2 ^ (p - 1) - 1) := by
          apply Finset.prod_le_prod_of_subset_of_one_le' hsub_P
          intro p hp _
          have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          have : 1 < 2 ^ (p - 1) := one_lt_pow₀ (by omega) (by omega)
          omega
  calc d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := hfac_d
    _ ≤ ∏ p ∈ d.primeFactors, (p ^ (2 ^ (p - 1) - 1).factorization p * p ^ a.factorization p) := by
        apply Finset.prod_le_prod'
        intro p hp
        rw [← pow_add]
        exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hval_le p hp)
    _ = (∏ p ∈ d.primeFactors, p ^ (2 ^ (p - 1) - 1).factorization p) *
          (∏ p ∈ d.primeFactors, p ^ a.factorization p) := Finset.prod_mul_distrib
    _ ≤ C * a := Nat.mul_le_mul hprod_C_le hprod_a_le
