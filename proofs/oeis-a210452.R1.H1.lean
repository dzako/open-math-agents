import OMAReductions.R_oeis_a210452_R1

namespace OMA.P_oeis_a210452_R1_H1

open OMA.S_oeis_a210452

private lemma practical_one : Practical 1 := by
  refine ⟨by omega, fun k hk => ?_⟩
  have h1 : (∑ d ∈ (1 : ℕ).divisors, d) = 1 := by decide
  rw [h1] at hk
  interval_cases k
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma sigma_dvd_le {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) :
    ∑ d ∈ a.divisors, d ≤ ∑ d ∈ b.divisors, d := by
  refine Finset.sum_le_sum_of_subset fun d hd => ?_
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) hdvd, hb⟩

/-- If `m` is practical and `p` is a prime with `¬ p ∣ m` and `p ≤ σ(m) + 1`,
then `m * p ^ e` is practical for every `e : ℕ`. -/
private lemma practical_mul_prime_pow {m p : ℕ} (hm : Practical m) (hp : p.Prime)
    (hndvd : ¬ p ∣ m) (hle : p ≤ (∑ d ∈ m.divisors, d) + 1) :
    ∀ e : ℕ, Practical (m * p ^ e) := by
  have hcop : ∀ e, Nat.Coprime m (p ^ e) := fun e =>
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd).symm.pow_right e
  have hsig : ∀ e, ∑ d ∈ (m * p ^ e).divisors, d =
      (∑ d ∈ m.divisors, d) * ∑ i ∈ Finset.range (e + 1), p ^ i := by
    intro e
    have h1 : ∑ d ∈ (m * p ^ e).divisors, d =
        (∑ d ∈ m.divisors, d) * (∑ d ∈ (p ^ e).divisors, d) := by
      have hm1 := ArithmeticFunction.isMultiplicative_sigma (k := 1)
      have h2 := hm1.map_mul_of_coprime (hcop e)
      simpa only [ArithmeticFunction.sigma_one_apply] using h2
    rw [h1, Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
  have hstep : ∀ e, ∀ k ≤ (∑ d ∈ m.divisors, d) * ∑ i ∈ Finset.range (e + 1), p ^ i,
      ∃ s : Finset ℕ, s ⊆ (m * p ^ e).divisors ∧ ∑ d ∈ s, d = k := by
    intro e
    induction e with
    | zero =>
      intro k hk
      simp at hk ⊢
      exact hm.2 k hk
    | succ e ih =>
      intro k hk
      set S := ∑ d ∈ m.divisors, d
      set G := ∑ i ∈ Finset.range (e + 1), p ^ i
      have hG_succ : ∑ i ∈ Finset.range (e + 2), p ^ i = 1 + p * G := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']
      rw [hG_succ] at hk
      have hp_pos : 0 < p := hp.pos
      have hex : ∃ q r : ℕ, q ≤ S * G ∧ r ≤ S ∧ k = r + p * q := by
        by_cases hsmall : k ≤ S
        · exact ⟨0, k, Nat.zero_le _, hsmall, by omega⟩
        · let q := min (S * G) ((k - S + p - 1) / p)
          have hq_le : q ≤ S * G := min_le_left _ _
          have hdiv_ge : k - S ≤ p * ((k - S + p - 1) / p) := by
            have h1 := Nat.div_add_mod (k - S + p - 1) p
            have h2 := Nat.mod_lt (k - S + p - 1) hp_pos
            omega
          have hdiv_le : p * ((k - S + p - 1) / p) ≤ k := by
            have h1 := Nat.div_add_mod (k - S + p - 1) p
            omega
          have hpq_le : p * q ≤ k := by
            by_cases hmin : S * G ≤ (k - S + p - 1) / p
            · have : q = S * G := min_eq_left hmin
              rw [this]
              have : p * (S * G) ≤ p * ((k - S + p - 1) / p) := Nat.mul_le_mul_left p hmin
              omega
            · have : q = (k - S + p - 1) / p := min_eq_right (by omega)
              rw [this]; exact hdiv_le
          have hr_le : k - p * q ≤ S := by
            by_cases hmin : S * G ≤ (k - S + p - 1) / p
            · have : q = S * G := min_eq_left hmin
              rw [this]
              have : S * (1 + p * G) = S + p * (S * G) := by ring
              omega
            · have : q = (k - S + p - 1) / p := min_eq_right (by omega)
              rw [this]; omega
          exact ⟨q, k - p * q, hq_le, hr_le, by omega⟩
      obtain ⟨q, r, hq_le, hr_le, rfl⟩ := hex
      obtain ⟨sr, hsr_sub, hsr_sum⟩ := hm.2 r hr_le
      obtain ⟨sq, hsq_sub, hsq_sum⟩ := ih q hq_le
      let sq' := sq.image (· * p)
      have hdisj : Disjoint sr sq' := by
        rw [Finset.disjoint_left]
        intro x hxr hxq
        rw [Finset.mem_image] at hxq
        obtain ⟨y, _, rfl⟩ := hxq
        have hx_dvd : y * p ∣ m := Nat.dvd_of_mem_divisors (hsr_sub hxr)
        exact hndvd (dvd_trans (dvd_mul_left p y) hx_dvd)
      refine ⟨sr ∪ sq', ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_union] at hx
        rcases hx with hxr | hxq
        · have hd := Nat.dvd_of_mem_divisors (hsr_sub hxr)
          exact Nat.mem_divisors.mpr ⟨dvd_trans hd (dvd_mul_right m _),
            mul_ne_zero (by have := hm.1; omega) (pow_ne_zero _ hp.ne_zero)⟩
        · rw [Finset.mem_image] at hxq
          obtain ⟨y, hy, rfl⟩ := hxq
          have hd := Nat.dvd_of_mem_divisors (hsq_sub hy)
          have hmul : y * p ∣ m * p ^ (e + 1) := by
            rw [pow_succ, ← mul_assoc]
            exact mul_dvd_mul_right hd p
          exact Nat.mem_divisors.mpr ⟨hmul,
            mul_ne_zero (by have := hm.1; omega) (pow_ne_zero _ hp.ne_zero)⟩
      · rw [Finset.sum_union hdisj, hsr_sum]
        have hinj : Set.InjOn (· * p) (sq : Set ℕ) := fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hp_pos h
        rw [Finset.sum_image hinj, ← Finset.sum_mul, hsq_sum, mul_comm]
  intro e
  refine ⟨Nat.mul_pos hm.1 (pow_pos hp.pos e), fun k hk => ?_⟩
  rw [hsig e] at hk
  exact hstep e k hk

/-- If `m` is practical and `r` is coprime to `m` with `r ≤ σ(m) + 1`, then `m * r` is practical. -/
private lemma practical_mul_coprime {m : ℕ} (hm : Practical m) :
    ∀ r : ℕ, 0 < r → Nat.Coprime m r → r ≤ (∑ d ∈ m.divisors, d) + 1 → Practical (m * r) := by
  intro r
  induction r using Nat.strong_induction_on generalizing m with
  | h r ih =>
    intro hr hcop hle
    by_cases h1 : r = 1
    · subst h1; simpa using hm
    · set p := r.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hp_dvd : p ∣ r := Nat.minFac_dvd r
      set b := r.factorization p
      have hb_pos : 0 < b := Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_dvd
      have hpb_dvd : p ^ b ∣ r := Nat.ordProj_dvd r p
      set r0 := r / p ^ b
      have hr_eq : r = p ^ b * r0 := by rw [mul_comm]; exact (Nat.div_mul_cancel hpb_dvd).symm
      have hr0_pos : 0 < r0 := Nat.div_pos (Nat.le_of_dvd hr hpb_dvd) (pow_pos hp.pos b)
      have hr0_lt : r0 < r := by
        have hp2 : 2 ≤ p := hp.two_le
        have hpb2 : 2 ≤ p ^ b := le_trans hp2 (Nat.le_self_pow (by omega) p)
        have : 2 * r0 ≤ p ^ b * r0 := Nat.mul_le_mul_right r0 hpb2
        omega
      have hndvd_m : ¬ p ∣ m := fun hpm => by
        have h1' := Nat.dvd_gcd hpm hp_dvd
        rw [hcop.gcd_eq_one] at h1'
        have := hp.two_le; have := Nat.le_of_dvd (by omega) h1'; omega
      have hp_le : p ≤ (∑ d ∈ m.divisors, d) + 1 := le_trans (Nat.le_of_dvd hr hp_dvd) hle
      have hm' : Practical (m * p ^ b) := practical_mul_prime_pow hm hp hndvd_m hp_le b
      have hndvd_r0 : ¬ p ∣ r0 := Nat.not_dvd_ordCompl hp (by omega)
      have hcop' : Nat.Coprime (m * p ^ b) r0 := by
        refine Nat.Coprime.mul_left ?_ ?_
        · exact hcop.coprime_dvd_right (by rw [hr_eq]; exact dvd_mul_left r0 _)
        · exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd_r0).pow_left b
      have hsig_le : ∑ d ∈ m.divisors, d ≤ ∑ d ∈ (m * p ^ b).divisors, d :=
        sigma_dvd_le (by have := hm'.1; omega) (dvd_mul_right m _)
      have hr0_le : r0 ≤ (∑ d ∈ (m * p ^ b).divisors, d) + 1 :=
        le_trans (le_of_lt hr0_lt) (le_trans hle (by omega))
      rw [hr_eq, ← mul_assoc]
      exact ih r0 hr0_lt hm' hr0_pos hcop' hr0_le

private lemma practical_pow2 (a : ℕ) : Practical (2 ^ a) := by
  simpa using practical_mul_prime_pow practical_one Nat.prime_two (by decide) (by decide) a

private lemma practical_2_3 {a b : ℕ} (ha : 1 ≤ a) : Practical (2 ^ a * 3 ^ b) := by
  have hsig : 2 ≤ ∑ d ∈ (2 ^ a).divisors, d := by
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have h1 : (∑ d ∈ (2 : ℕ).divisors, d) ≤ ∑ d ∈ (2 ^ a).divisors, d :=
      sigma_dvd_le (pow_ne_zero a (by omega)) h2
    have : (∑ d ∈ (2 : ℕ).divisors, d) = 3 := by decide
    omega
  have hndvd : ¬ 3 ∣ 2 ^ a := fun h => by
    have := Nat.prime_three.dvd_of_dvd_pow h; omega
  exact practical_mul_prime_pow (practical_pow2 a) Nat.prime_three hndvd (by omega) b

private lemma practical_2_3_5 {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Practical (2 ^ a * 3 ^ b * 5 ^ c) := by
  have h6 : 6 ∣ 2 ^ a * 3 ^ b := mul_dvd_mul (dvd_pow_self 2 (by omega)) (dvd_pow_self 3 (by omega))
  have hsig : 12 ≤ ∑ d ∈ (2 ^ a * 3 ^ b).divisors, d := by
    have h1 := sigma_dvd_le (mul_ne_zero (pow_ne_zero a (by omega)) (pow_ne_zero b (by omega))) h6
    have : (∑ d ∈ (6 : ℕ).divisors, d) = 12 := by decide
    omega
  have hndvd : ¬ 5 ∣ 2 ^ a * 3 ^ b := fun h => by
    rcases (by decide : Nat.Prime 5).dvd_mul.mp h with h2 | h3
    · have := (by decide : Nat.Prime 5).dvd_of_dvd_pow h2; omega
    · have := (by decide : Nat.Prime 5).dvd_of_dvd_pow h3; omega
  exact practical_mul_prime_pow (practical_2_3 ha) (by decide) hndvd (by omega) c

private lemma practical_2_3_5_7 {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Practical (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) := by
  have h30 : 30 ∣ 2 ^ a * 3 ^ b * 5 ^ c := by
    have h1 : 6 ∣ 2 ^ a * 3 ^ b := mul_dvd_mul (dvd_pow_self 2 (by omega)) (dvd_pow_self 3 (by omega))
    exact mul_dvd_mul h1 (dvd_pow_self 5 (by omega))
  have hsig : 72 ≤ ∑ x ∈ (2 ^ a * 3 ^ b * 5 ^ c).divisors, x := by
    have h1 := sigma_dvd_le (mul_ne_zero (mul_ne_zero (pow_ne_zero a (by omega)) (pow_ne_zero b (by omega))) (pow_ne_zero c (by omega))) h30
    have : (∑ x ∈ (30 : ℕ).divisors, x) = 72 := by decide
    omega
  have hndvd : ¬ 7 ∣ 2 ^ a * 3 ^ b * 5 ^ c := fun h => by
    rcases (by decide : Nat.Prime 7).dvd_mul.mp h with h23 | h5
    · rcases (by decide : Nat.Prime 7).dvd_mul.mp h23 with h2 | h3
      · have := (by decide : Nat.Prime 7).dvd_of_dvd_pow h2; omega
      · have := (by decide : Nat.Prime 7).dvd_of_dvd_pow h3; omega
    · have := (by decide : Nat.Prime 7).dvd_of_dvd_pow h5; omega
  exact practical_mul_prime_pow (practical_2_3_5 ha hb) (by decide) hndvd (by omega) d

private lemma split_2357 (n : ℕ) (hn : 0 < n) :
    ∃ a b c d r : ℕ, n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * r ∧ 0 < r ∧ r ≤ n ∧
      ¬ 2 ∣ r ∧ ¬ 3 ∣ r ∧ ¬ 5 ∣ r ∧ ¬ 7 ∣ r := by
  set a := n.factorization 2
  set n1 := n / 2 ^ a
  have h1 : n = 2 ^ a * n1 := by rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.ordProj_dvd n 2)).symm
  have hn1 : 0 < n1 := Nat.div_pos (Nat.le_of_dvd hn (Nat.ordProj_dvd n 2)) (pow_pos (by omega) a)
  have hnd2 : ¬ 2 ∣ n1 := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  set b := n1.factorization 3
  set n2 := n1 / 3 ^ b
  have h2 : n1 = 3 ^ b * n2 := by rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.ordProj_dvd n1 3)).symm
  have hn2 : 0 < n2 := Nat.div_pos (Nat.le_of_dvd hn1 (Nat.ordProj_dvd n1 3)) (pow_pos (by omega) b)
  have hnd3 : ¬ 3 ∣ n2 := Nat.not_dvd_ordCompl Nat.prime_three (by omega)
  set c := n2.factorization 5
  set n3 := n2 / 5 ^ c
  have h3 : n2 = 5 ^ c * n3 := by rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.ordProj_dvd n2 5)).symm
  have hn3 : 0 < n3 := Nat.div_pos (Nat.le_of_dvd hn2 (Nat.ordProj_dvd n2 5)) (pow_pos (by omega) c)
  have hnd5 : ¬ 5 ∣ n3 := Nat.not_dvd_ordCompl (by decide) (by omega)
  set d := n3.factorization 7
  set r := n3 / 7 ^ d
  have h4 : n3 = 7 ^ d * r := by rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.ordProj_dvd n3 7)).symm
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hn3 (Nat.ordProj_dvd n3 7)) (pow_pos (by omega) d)
  have hnd7 : ¬ 7 ∣ r := Nat.not_dvd_ordCompl (by decide) (by omega)
  have heq : n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * r := by
    rw [h1, h2, h3, h4]; ring
  have hr_le : r ≤ n := Nat.le_of_dvd hn (by rw [heq]; exact dvd_mul_left r _)
  refine ⟨a, b, c, d, r, heq, hr, hr_le, ?_, ?_, ?_, hnd7⟩
  · exact fun hd => hnd2 (dvd_trans hd (by rw [h2, h3, h4]; exact ⟨3 ^ b * 5 ^ c * 7 ^ d, by ring⟩))
  · exact fun hd => hnd3 (dvd_trans hd (by rw [h3, h4]; exact ⟨5 ^ c * 7 ^ d, by ring⟩))
  · exact fun hd => hnd5 (dvd_trans hd (by rw [h4]; exact dvd_mul_left r _))

private lemma coprime_2357 {a b c d r : ℕ} (h2 : ¬ 2 ∣ r) (h3 : ¬ 3 ∣ r) (h5 : ¬ 5 ∣ r) (h7 : ¬ 7 ∣ r) :
    Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) r := by
  refine Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ?_ ?_) ?_) ?_
  · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).pow_left a
  · exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).pow_left b
  · exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5).pow_left c
  · exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h7).pow_left d

private lemma witness_pos {n k : ℕ} (h : P n k) : 0 < a n := by
  unfold a
  have hfin : {t : ℕ | P n t}.Finite :=
    Set.Finite.subset (Set.finite_lt_nat n) (fun t ht => ht.1)
  exact Set.ncard_pos hfin |>.mpr ⟨k, h⟩

private lemma make_witness {n k a0 b0 c0 d0 sigK : ℕ}
    (hk_lt : k < n) (hk_eq : k = 2 ^ a0 * 3 ^ b0 * 5 ^ c0 * 7 ^ d0)
    (ha0 : 1 ≤ a0) (hb0 : 1 ≤ b0) (hc0 : 1 ≤ c0)
    (hp1 : (k - 1).Prime) (hp2 : (k + 1).Prime)
    (hsig : sigK ≤ ∑ x ∈ k.divisors, x) (hn_le : n ≤ sigK + 1) :
    0 < a n := by
  have hk_prac : Practical k := by
    rw [hk_eq]; exact practical_2_3_5_7 ha0 hb0 hc0
  obtain ⟨a, b, c, d, r, hn_eq, hr_pos, hr_le, h2, h3, h5, h7⟩ := split_2357 n (by omega)
  have hkn_eq : k * n = (2 ^ (a0 + a) * 3 ^ (b0 + b) * 5 ^ (c0 + c) * 7 ^ (d0 + d)) * r := by
    rw [hk_eq, hn_eq, pow_add, pow_add, pow_add, pow_add]; ring
  have hm_prac : Practical (2 ^ (a0 + a) * 3 ^ (b0 + b) * 5 ^ (c0 + c) * 7 ^ (d0 + d)) :=
    practical_2_3_5_7 (by omega) (by omega) (by omega)
  have hkdvd : k ∣ 2 ^ (a0 + a) * 3 ^ (b0 + b) * 5 ^ (c0 + c) * 7 ^ (d0 + d) := by
    rw [hk_eq, pow_add, pow_add, pow_add, pow_add]
    exact ⟨2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d, by ring⟩
  have hsig_m : sigK ≤ ∑ x ∈ (2 ^ (a0 + a) * 3 ^ (b0 + b) * 5 ^ (c0 + c) * 7 ^ (d0 + d)).divisors, x :=
    le_trans hsig (sigma_dvd_le (by have := hm_prac.1; omega) hkdvd)
  have hkn_prac : Practical (k * n) := by
    rw [hkn_eq]
    exact practical_mul_coprime hm_prac r hr_pos (coprime_2357 h2 h3 h5 h7) (by omega)
  exact witness_pos ⟨hk_lt, hp1, hp2, hk_prac, hkn_prac⟩

private lemma make_witness_23 {n k a0 b0 sigK : ℕ}
    (hk_lt : k < n) (hk_eq : k = 2 ^ a0 * 3 ^ b0)
    (ha0 : 1 ≤ a0)
    (hp1 : (k - 1).Prime) (hp2 : (k + 1).Prime)
    (hsig : sigK ≤ ∑ x ∈ k.divisors, x) (hn_le : n ≤ sigK + 1) :
    0 < a n := by
  have hk_prac : Practical k := by
    rw [hk_eq]; exact practical_2_3 ha0
  set a := n.factorization 2
  set n1 := n / 2 ^ a
  have h1 : n = 2 ^ a * n1 := by rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.ordProj_dvd n 2)).symm
  have hn1 : 0 < n1 := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)) (pow_pos (by omega) a)
  have hnd2 : ¬ 2 ∣ n1 := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  set b := n1.factorization 3
  set r := n1 / 3 ^ b
  have h2 : n1 = 3 ^ b * r := by rw [mul_comm]; exact (Nat.div_mul_cancel (Nat.ordProj_dvd n1 3)).symm
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hn1 (Nat.ordProj_dvd n1 3)) (pow_pos (by omega) b)
  have hnd3 : ¬ 3 ∣ r := Nat.not_dvd_ordCompl Nat.prime_three (by omega)
  have hnd2r : ¬ 2 ∣ r := fun hd => hnd2 (dvd_trans hd (by rw [h2]; exact dvd_mul_left r _))
  have hn_eq : n = 2 ^ a * 3 ^ b * r := by rw [h1, h2]; ring
  have hr_le : r ≤ n := Nat.le_of_dvd (by omega) (by rw [hn_eq]; exact dvd_mul_left r _)
  have hkn_eq : k * n = (2 ^ (a0 + a) * 3 ^ (b0 + b)) * r := by
    rw [hk_eq, hn_eq, pow_add, pow_add]; ring
  have hm_prac : Practical (2 ^ (a0 + a) * 3 ^ (b0 + b)) := practical_2_3 (by omega)
  have hkdvd : k ∣ 2 ^ (a0 + a) * 3 ^ (b0 + b) := by
    rw [hk_eq, pow_add, pow_add]; exact ⟨2 ^ a * 3 ^ b, by ring⟩
  have hsig_m : sigK ≤ ∑ x ∈ (2 ^ (a0 + a) * 3 ^ (b0 + b)).divisors, x :=
    le_trans hsig (sigma_dvd_le (by have := hm_prac.1; omega) hkdvd)
  have hcop : Nat.Coprime (2 ^ (a0 + a) * 3 ^ (b0 + b)) r :=
    Nat.Coprime.mul_left (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd2r).pow_left _)
      (((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd3).pow_left _)
  have hkn_prac : Practical (k * n) := by
    rw [hkn_eq]
    exact practical_mul_coprime hm_prac r hr hcop (by omega)
  exact witness_pos ⟨hk_lt, hp1, hp2, hk_prac, hkn_prac⟩

end OMA.P_oeis_a210452_R1_H1

theorem OMA.solution : OMA.R_oeis_a210452_R1.H1 := by
  intro n h4 hle
  by_cases c1 : n ≤ 8
  · exact OMA.P_oeis_a210452_R1_H1.make_witness_23 (k := 4) (a0 := 2) (b0 := 0) (sigK := 7)
      (by omega) rfl (by omega) (by norm_num) (by norm_num) (by decide) (by omega)
  · by_cases c2 : n ≤ 13
    · exact OMA.P_oeis_a210452_R1_H1.make_witness_23 (k := 6) (a0 := 1) (b0 := 1) (sigK := 12)
        (by omega) rfl (by omega) (by norm_num) (by norm_num) (by decide) (by omega)
    · by_cases c3 : n ≤ 29
      · exact OMA.P_oeis_a210452_R1_H1.make_witness_23 (k := 12) (a0 := 2) (b0 := 1) (sigK := 28)
          (by omega) rfl (by omega) (by norm_num) (by norm_num) (by decide) (by omega)
      · by_cases c4 : n ≤ 40
        · exact OMA.P_oeis_a210452_R1_H1.make_witness_23 (k := 18) (a0 := 1) (b0 := 2) (sigK := 39)
            (by omega) rfl (by omega) (by norm_num) (by norm_num) (by decide) (by omega)
        · by_cases c5 : n ≤ 73
          · exact OMA.P_oeis_a210452_R1_H1.make_witness (k := 30) (a0 := 1) (b0 := 1) (c0 := 1) (d0 := 0) (sigK := 72)
              (by omega) rfl (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by omega)
          · by_cases c6 : n ≤ 169
            · exact OMA.P_oeis_a210452_R1_H1.make_witness (k := 60) (a0 := 2) (b0 := 1) (c0 := 1) (d0 := 0) (sigK := 168)
                (by omega) rfl (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by omega)
            · by_cases c7 : n ≤ 281
              · exact OMA.P_oeis_a210452_R1_H1.make_witness_23 (k := 108) (a0 := 2) (b0 := 3) (sigK := 280)
                  (by omega) rfl (by omega) (by norm_num) (by norm_num) (by decide) (by omega)
              · by_cases c8 : n ≤ 547
                · exact OMA.P_oeis_a210452_R1_H1.make_witness (k := 180) (a0 := 2) (b0 := 2) (c0 := 1) (d0 := 0) (sigK := 546)
                    (by omega) rfl (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by omega)
                · exact OMA.P_oeis_a210452_R1_H1.make_witness (k := 420) (a0 := 2) (b0 := 1) (c0 := 1) (d0 := 1) (sigK := 1344)
                    (by omega) rfl (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by omega)
