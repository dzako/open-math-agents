import OMAReductions.R_mse_3587363_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Wilson

/-!
# Proof of `OMA.R_mse_3587363_R2.H1`

Given `8 ≤ n`, `3 < k < n`, and `n! + k = m^2`:
1. Every prime `p` dividing `k` has even `p`-adic valuation in `k`: otherwise either
   `p ^ (v_p(k) + 1) ∣ n!` (impossible via `v_p(k) < v_p(n!)`), or `k = p > n / 2` is prime,
   which gives `p % 8 = 1` and `n! / p + 1 = p * r^2`; taking the least quadratic nonresidue
   `q < p` (which is an odd prime since `(2/p) = 1`) and applying quadratic reciprocity yields
   `(p/q) = -1` while `q ∣ n! / p` implies `(p/q) = 1`, a contradiction.
2. Hence `k = c^2` with `2 ≤ c`, `c^2 ∣ n!`, and `m = c * d` gives `n! = c^2 * (d^2 - 1)` with
   `Odd d`, `Nat.Coprime d n!`, and some prime `q ∣ d` with `n + 2 < q` (Wilson's theorem rules
   out `q = n + 1` and `q = n + 2`).
-/

namespace OMA.P_mse_3587363_R2_H1

private lemma pow_div_dvd_factorial (p n : ℕ) (hp : 0 < p) : p ^ (n / p) ∣ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : p ∣ n + 1
    · obtain ⟨t, ht⟩ := h
      have ht0 : 0 < t := by
        by_contra ht0'
        have : t = 0 := by omega
        rw [this, mul_zero] at ht
        omega
      obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0.ne'
      have hnp1 : (n + 1) / p = t' + 1 := by
        rw [ht]
        exact Nat.mul_div_right (t' + 1) hp
      have hn : n / p = t' := by
        have h1 : n = (p - 1) + p * t' := by
          rw [Nat.mul_succ] at ht
          omega
        rw [h1, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hn] at ih
      rw [hnp1, pow_succ', Nat.factorial_succ]
      exact Nat.mul_dvd_mul ⟨t' + 1, by rw [ht, Nat.succ_eq_add_one, mul_comm]⟩ ih
    · have hlt : n % p + 1 < p := by
        have hmod := Nat.mod_lt n hp
        by_contra hge
        have hpeq : n % p + 1 = p := by omega
        have hdvd : p ∣ n + 1 := by
          refine ⟨n / p + 1, ?_⟩
          have hda := Nat.div_add_mod n p
          linarith
        exact h hdvd
      have hnp1 : (n + 1) / p = n / p := by
        have h1 : n + 1 = p * (n / p) + (n % p + 1) := by
          have hda := Nat.div_add_mod n p
          linarith
        rw [h1, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt, add_zero]
      rw [hnp1, Nat.factorial_succ]
      exact dvd_mul_of_dvd_right ih (n + 1)

private lemma dvd_factorial_of_le {a n : ℕ} (ha0 : 0 < a) (han : a ≤ n) : a ∣ n.factorial := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.factorial_succ]
    rcases Nat.lt_or_eq_of_le han with hlt | rfl
    · exact dvd_mul_of_dvd_right (ih (by omega)) (n + 1)
    · exact dvd_mul_right (n + 1) n.factorial

private lemma eight_dvd_factorial {n : ℕ} (hn : 8 ≤ n) : 8 ∣ n.factorial :=
  dvd_factorial_of_le (by norm_num) hn

private lemma exists_nonresidue_prime (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hp8 : p % 8 = 1) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q < p ∧ ¬ IsSquare (q : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnot_inj : ¬ Function.Injective (fun x : ZMod p => x ^ 2) := by
    intro hinj
    have heq : ((1 : ZMod p) ^ 2) = ((-1 : ZMod p) ^ 2) := by ring
    have h1 : (1 : ZMod p) = -1 := hinj heq
    have h2 : (2 : ZMod p) = 0 := by linear_combination h1
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle := Nat.le_of_dvd (by norm_num) hd
    omega
  have hnot_surj : ¬ Function.Surjective (fun x : ZMod p => x ^ 2) :=
    mt Finite.injective_iff_surjective.mpr hnot_inj
  simp only [Function.Surjective, not_forall] at hnot_surj
  obtain ⟨y, hy⟩ := hnot_surj
  have hy_nsq : ¬ IsSquare y := by
    rintro ⟨r, rfl⟩
    exact hy ⟨r, by ring⟩
  have hyval : y.val < p := ZMod.val_lt y
  have hycast : ((y.val : ℕ) : ZMod p) = y := ZMod.natCast_zmod_val y
  have hy1 : 1 < y.val := by
    by_contra hle
    rcases Nat.lt_trichotomy y.val 1 with hy0 | hy1eq | hygt
    · have hyz : y.val = 0 := by omega
      rw [← hycast, hyz, Nat.cast_zero] at hy_nsq
      exact hy_nsq ⟨0, by ring⟩
    · rw [← hycast, hy1eq, Nat.cast_one] at hy_nsq
      exact hy_nsq ⟨1, by ring⟩
    · omega
  let S : Finset ℕ := (Finset.Ioo 1 p).filter fun a => ¬ IsSquare (a : ZMod p)
  have hSne : S.Nonempty := ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hy1, hyval⟩, by rwa [hycast]⟩⟩
  let q : ℕ := S.min' hSne
  have hqS : q ∈ S := Finset.min'_mem S hSne
  rcases Finset.mem_filter.mp hqS with ⟨hq_ioo, hq_nsq⟩
  rcases Finset.mem_Ioo.mp hq_ioo with ⟨hq1, hqp⟩
  have hq_prime : q.Prime := by
    by_contra hnp
    let d := q.minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ q := Nat.minFac_dvd q
    have hd_lt : d < q := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hnp (h ▸ hd_prime))
    have hd1 : 1 < d := hd_prime.one_lt
    let e := q / d
    have hqe : q = d * e := (Nat.mul_div_cancel' hd_dvd).symm
    have he1 : 1 < e := by
      by_contra hle
      have he_le : e ≤ 1 := Nat.le_of_not_lt hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he_le with he0 | he1'
      · have hq0 : q = 0 := by simpa [he0] using hqe
        exact absurd hq0 (by omega)
      · have hqd : q = d := by simpa [he1'] using hqe
        exact absurd hqd hd_lt.ne'
    have he_lt : e < q := Nat.div_lt_self (by omega) hd1
    have hd_sq : IsSquare (d : ZMod p) := by
      by_contra hns
      have hm : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hd1, hd_lt.trans hqp⟩, hns⟩
      have := Finset.min'_le S d hm
      omega
    have he_sq : IsSquare (e : ZMod p) := by
      by_contra hns
      have hm : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨he1, he_lt.trans hqp⟩, hns⟩
      have := Finset.min'_le S e hm
      omega
    have hq_sq : IsSquare (q : ZMod p) := by
      rw [hqe, Nat.cast_mul]
      exact hd_sq.mul he_sq
    exact hq_nsq hq_sq
  have h2_sq : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr (Or.inl hp8)
  have hq2 : q ≠ 2 := by
    intro hq2eq
    rw [hq2eq] at hq_nsq
    exact hq_nsq h2_sq
  have hq2_gt : 2 < q := by omega
  exact ⟨q, hq_prime, hq2_gt, hqp, hq_nsq⟩

private lemma prime_dvd_k_impossible {n p r : ℕ} (hn : 8 ≤ n) (hp : p.Prime)
    (hnp : n < 2 * p) (hpn : p < n) (heq : n.factorial + p = r ^ 2) : False := by
  have hp5 : 5 ≤ p := by
    have : 4 ≤ n / 2 := by omega
    have : p ≥ 5 := by omega
    exact this
  have h8 := eight_dvd_factorial hn
  have hp8 : p % 8 = 1 := by
    have hr8 : (n.factorial + p) % 8 = r ^ 2 % 8 := congrArg (· % 8) heq
    have hfn : n.factorial % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h8
    rw [Nat.add_mod, hfn, zero_add, Nat.mod_mod] at hr8
    have hr_mod : (r % 8) ^ 2 % 8 = p % 8 := by
      rw [← Nat.pow_mod, ← hr8]
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hmod_cases : r % 8 < 8 := Nat.mod_lt r (by norm_num)
    interval_cases h : r % 8 <;> omega
  have h4 : p % 4 = 1 := by omega
  have hp_dvd_fac : p ∣ n.factorial := dvd_factorial_of_le hp.pos hpn.le
  have hp_dvd_r2 : p ∣ r ^ 2 := by
    rw [← heq]
    exact dvd_add hp_dvd_fac dvd_rfl
  have hp_dvd_r : p ∣ r := hp.dvd_of_dvd_pow hp_dvd_r2
  obtain ⟨m, rfl⟩ := hp_dvd_r
  have hdiv : n.factorial / p + 1 = p * m ^ 2 := by
    have hmul : p * (n.factorial / p + 1) = p * (p * m ^ 2) := by
      calc p * (n.factorial / p + 1)
          = p * (n.factorial / p) + p := by ring
        _ = n.factorial + p := by rw [Nat.mul_div_cancel' hp_dvd_fac]
        _ = (p * m) ^ 2 := heq
        _ = p * (p * m ^ 2) := by ring
    exact mul_left_cancel₀ hp.ne_zero hmul
  obtain ⟨q, hq_prime, hq2, hqp, hq_nsq_p⟩ := exists_nonresidue_prime p hp hp5 hp8
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_dvd_fac : q ∣ n.factorial := dvd_factorial_of_le hq_prime.pos (hqp.trans hpn).le
  have hq_dvd_div : q ∣ n.factorial / p := by
    have hmul : q ∣ p * (n.factorial / p) := by
      rw [Nat.mul_div_cancel' hp_dvd_fac]
      exact hq_dvd_fac
    rcases hq_prime.dvd_mul.mp hmul with hd | hd
    · have := Nat.le_of_dvd hp.pos hd
      have hq_eq_p : q = p := by
        rcases hp.eq_one_or_self_of_dvd q hd with h | h
        · omega
        · exact h
      omega
    · exact hd
  have hp_sq_q : IsSquare (p : ZMod q) := by
    have hz : ((n.factorial / p + 1 : ℕ) : ZMod q) = ((p * m ^ 2 : ℕ) : ZMod q) :=
      congrArg (Nat.cast : ℕ → ZMod q) hdiv
    have hzero : ((n.factorial / p : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (n.factorial / p) q).mpr hq_dvd_div
    simp only [Nat.cast_add, hzero, zero_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow] at hz
    have hm_ne : (m : ZMod q) ≠ 0 := by
      intro hm0
      rw [hm0, zero_pow (by norm_num), mul_zero] at hz
      exact zero_ne_one hz.symm
    refine ⟨(m : ZMod q)⁻¹, ?_⟩
    have hinv : ((p : ZMod q) * (m : ZMod q) ^ 2) * (m : ZMod q)⁻¹ ^ 2 = (p : ZMod q) := by
      calc (p : ZMod q) * (m : ZMod q) ^ 2 * (m : ZMod q)⁻¹ ^ 2
          = (p : ZMod q) * ((m : ZMod q) * (m : ZMod q)⁻¹) ^ 2 := by ring
        _ = (p : ZMod q) * 1 ^ 2 := by rw [mul_inv_cancel₀ hm_ne]
        _ = (p : ZMod q) := by ring
    calc (p : ZMod q) = ((p : ZMod q) * (m : ZMod q) ^ 2) * (m : ZMod q)⁻¹ ^ 2 := hinv.symm
      _ = 1 * (m : ZMod q)⁻¹ ^ 2 := by rw [← hz]
      _ = (m : ZMod q)⁻¹ * (m : ZMod q)⁻¹ := by ring
  have hleg_q : legendreSym q (p : ℤ) = 1 := by
    rw [legendreSym.eq_one_iff]
    · exact_mod_cast hp_sq_q
    · have hnd : ¬ q ∣ p := by
        intro hd
        rcases hp.eq_one_or_self_of_dvd q hd with h | h
        · omega
        · omega
      exact_mod_cast mt (ZMod.intCast_zmod_eq_zero_iff_dvd p q).mp (by exact_mod_cast hnd)
  have hleg_p : legendreSym p (q : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    exact_mod_cast hq_nsq_p
  have hqr := legendreSym.quadratic_reciprocity (p := p) (q := q) (by omega) (by omega) (by omega)
  have hdiv_even : (p / 2) % 2 = 0 := by omega
  have hpow1 : (-1 : ℤ) ^ (p / 2 * (q / 2)) = 1 := by
    have : 2 ∣ p / 2 * (q / 2) := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hdiv_even) _
    rcases this with ⟨t, ht⟩
    rw [ht, pow_mul]
    norm_num
  rw [hpow1, hleg_p, hleg_q] at hqr
  norm_num at hqr

private lemma pow_val_lt_factorial {p e n : ℕ} (hp : p.Prime) (hn : 8 ≤ n)
    (hpe : p ^ e < n) (he : 1 ≤ e) (hnot : ¬ (n < 2 * p ∧ e = 1)) :
    e + 1 ≤ n / p := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases lt_or_ge e 3 with hlt | hge
    · have : 4 ≤ n / 2 := by omega
      omega
    · have hpow : e + 1 ≤ 2 ^ (e - 1) := by
        clear hpe hn hnot
        induction e with
        | zero => omega
        | succ e ih =>
          rcases eq_or_lt_of_le (show 3 ≤ e + 1 by omega) with he3 | he_gt
          · rw [← he3]
            norm_num
          · have h2 : 3 ≤ e := by omega
            have ih' := ih (by omega) h2
            have : 2 ^ e = 2 * 2 ^ (e - 1) := by
              rw [← pow_succ']
              congr 1
              omega
            rw [show e + 1 - 1 = e by omega, this]
            omega
      have hdiv : 2 ^ (e - 1) ≤ n / 2 := by
        have hmul : 2 * 2 ^ (e - 1) ≤ n := by
          rw [← pow_succ']
          have : e - 1 + 1 = e := by omega
          rw [this]
          exact hpe.le
        exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by linarith)
      exact hpow.trans hdiv
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    rcases eq_or_lt_of_le he with rfl | he2
    · have : 2 * p ≤ n := by
        by_contra hlt
        exact hnot ⟨by omega, rfl⟩
      exact Nat.le_div_iff_mul_le hp.pos |>.mpr (by linarith)
    · have hpow : e + 1 ≤ 3 ^ (e - 1) := by
        clear hpe hnot hn hp hp2 hp3
        induction e with
        | zero => omega
        | succ e ih =>
          rcases eq_or_lt_of_le (show 2 ≤ e + 1 by omega) with he2 | he_gt
          · rw [← he2]
            norm_num
          · rcases eq_or_lt_of_le (show 2 ≤ e by omega) with he2' | he3
            · rw [← he2']
              norm_num
            · have ih' := ih (by omega) (by omega)
              have h3 : 3 ^ e = 3 * 3 ^ (e - 1) := by
                rw [← pow_succ']
                congr 1; omega
              rw [show e + 1 - 1 = e by omega, h3]
              omega
      have h3p : 3 ^ (e - 1) ≤ p ^ (e - 1) := Nat.pow_le_pow_left hp3 (e - 1)
      have hdiv : p ^ (e - 1) ≤ n / p := by
        have hmul : p * p ^ (e - 1) ≤ n := by
          rw [← pow_succ']
          have : e - 1 + 1 = e := by omega
          rw [this]
          exact hpe.le
        exact Nat.le_div_iff_mul_le hp.pos |>.mpr (by linarith)
      exact hpow.trans (h3p.trans hdiv)

private lemma k_is_square {n k m : ℕ} (hn : 8 ≤ n) (hk : 3 < k) (hkn : k < n)
    (heq : n.factorial + k = m ^ 2) : ∃ c : ℕ, k = c ^ 2 := by
  have hk0 : k ≠ 0 := by omega
  have heven : ∀ p ∈ k.primeFactors, Even (k.factorization p) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    let e := k.factorization p
    have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hk0 (Nat.dvd_of_mem_primeFactors hp_mem)
    have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
    have hpe_le : p ^ e ≤ k := Nat.le_of_dvd (by omega) hpe_dvd
    have hpe_lt : p ^ e < n := hpe_le.trans_lt hkn
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hnot_big : ¬ (n < 2 * p ∧ e = 1) := by
      rintro ⟨h2p, he1⟩
      have hk_eq_p : k = p := by
        obtain ⟨t, ht⟩ := Nat.dvd_of_mem_primeFactors hp_mem
        have ht0 : 0 < t := by
          by_contra ht0'
          have : t = 0 := by omega
          rw [this, mul_zero] at ht
          omega
        have ht1 : t = 1 := by
          by_contra ht1'
          have : 2 ≤ t := by omega
          have : 2 * p ≤ p * t := by nlinarith
          omega
        rw [ht, ht1, mul_one]
      subst hk_eq_p
      exact prime_dvd_k_impossible hn hp h2p hkn heq
    have hval := pow_val_lt_factorial hp hn hpe_lt he_pos hnot_big
    have hfac_dvd : p ^ (e + 1) ∣ n.factorial :=
      (pow_dvd_pow p hval).trans (pow_div_dvd_factorial p n hp.pos)
    have hm_dvd : p ^ (e + 1) ∣ m ^ 2 := by
      have hm_pe : p ^ e ∣ m ^ 2 := by
        rw [← heq]
        exact dvd_add ((pow_dvd_pow p (by omega : e ≤ e + 1)).trans hfac_dvd) hpe_dvd
      have hm0 : m ≠ 0 := by
        intro hm0'
        rw [hm0', zero_pow (by norm_num)] at heq
        omega
      have he_le_m : e ≤ (m ^ 2).factorization p :=
        (hp.pow_dvd_iff_le_factorization (by positivity)).mp hm_pe
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at he_le_m
      have he1_le_m : e + 1 ≤ 2 * m.factorization p := by
        rcases hodd with ⟨t, ht⟩
        have h_eq : e = 2 * t + 1 := ht
        omega
      have he1_le_m2 : e + 1 ≤ (m ^ 2).factorization p := by
        rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact he1_le_m
      exact (hp.pow_dvd_iff_le_factorization (by positivity)).mpr he1_le_m2
    have hpe1_k : p ^ (e + 1) ∣ k := by
      have hk_eq : k = m ^ 2 - n.factorial := by omega
      have hsub : p ^ (e + 1) ∣ (m ^ 2 - n.factorial) := Nat.dvd_sub hm_dvd hfac_dvd
      rwa [← hk_eq] at hsub
    have hle_e := (hp.pow_dvd_iff_le_factorization hk0).mp hpe1_k
    change e + 1 ≤ e at hle_e
    omega
  refine ⟨∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  calc k = ∏ p ∈ k.primeFactors, p ^ k.factorization p := (Nat.prod_factorization_pow_eq_self hk0).symm
    _ = ∏ p ∈ k.primeFactors, (p ^ (k.factorization p / 2)) ^ 2 := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp (heven p hp))]

theorem main_proof : OMA.R_mse_3587363_R2.H1 := by
  intro n k m hn hk hkn heq
  obtain ⟨c, rfl⟩ := k_is_square hn hk hkn heq
  have hc2 : 2 ≤ c := by
    by_contra hlt
    have : c ≤ 1 := by omega
    have : c ^ 2 ≤ 1 := by nlinarith
    omega
  have hc_pos : 0 < c := by omega
  have h2c : 2 * c ≤ n := by nlinarith
  have hc2_dvd_fac : 2 * c ^ 2 ∣ n.factorial := by
    have h1 : (2 * c).factorial ∣ n.factorial := Nat.factorial_dvd_factorial h2c
    have h2 : 2 * c ^ 2 ∣ (2 * c).factorial := by
      have hc_mem : c ∈ Finset.Icc 1 (2 * c) := Finset.mem_Icc.mpr ⟨hc_pos, by omega⟩
      have h2c_mem : 2 * c ∈ (Finset.Icc 1 (2 * c)).erase c :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
      have hprod : (2 * c).factorial = ∏ i ∈ Finset.Icc 1 (2 * c), i := by
        clear hc_mem h2c_mem h1
        induction 2 * c with
        | zero => simp
        | succ k ihk =>
          rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega), ihk, mul_comm]
      rw [hprod, ← Finset.mul_prod_erase _ _ hc_mem, ← Finset.mul_prod_erase _ _ h2c_mem]
      refine ⟨((Finset.Icc 1 (2 * c)).erase c).erase (2 * c) |>.prod (fun x => x), ?_⟩
      ring
    exact h2.trans h1
  have hc_dvd_fac : c ^ 2 ∣ n.factorial := dvd_trans ⟨2, by ring⟩ hc2_dvd_fac
  have hc_dvd_m2 : c ^ 2 ∣ m ^ 2 := by
    rw [← heq]
    exact dvd_add hc_dvd_fac dvd_rfl
  have hc_dvd_m : c ∣ m := by
    by_contra hnot
    let g := Nat.gcd c m
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hc_pos
    let c1 := c / g
    let m1 := m / g
    have hcop_cm : c1.Coprime m1 := Nat.coprime_div_gcd_div_gcd hg_pos
    have hc_eq : c = g * c1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c m)).symm
    have hm_eq : m = g * m1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_right c m)).symm
    have hc1_gt1 : 1 < c1 := by
      rcases eq_or_ne c1 0 with h0 | h0
      · simp [h0] at hc_eq; omega
      · rcases eq_or_ne c1 1 with h1 | h1
        · apply False.elim (hnot _)
          rw [hc_eq, h1, mul_one]
          exact Nat.gcd_dvd_right c m
        · exact lt_of_le_of_ne (Nat.pos_of_ne_zero h0) h1.symm
    have hpow_dvd : c1 ^ 2 ∣ m1 ^ 2 := by
      rcases hc_dvd_m2 with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 hg_pos.ne')
      calc g ^ 2 * m1 ^ 2 = (g * m1) ^ 2 := by ring
        _ = m ^ 2 := by rw [← hm_eq]
        _ = c ^ 2 * t := ht
        _ = (g * c1) ^ 2 * t := by rw [hc_eq]
        _ = g ^ 2 * (c1 ^ 2 * t) := by ring
    have hcop_sq : (c1 ^ 2).Coprime (m1 ^ 2) := (hcop_cm.pow_left 2).pow_right 2
    have h1 := Nat.dvd_one.mp (hcop_sq.dvd_of_dvd_mul_left (by rw [← mul_one (m1 ^ 2)] at hpow_dvd; exact hpow_dvd))
    have h2 : c1 ^ 2 > 1 := by nlinarith
    omega
  obtain ⟨d, rfl⟩ := hc_dvd_m
  have hfac_eq : n.factorial = c ^ 2 * (d ^ 2 - 1) := by
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have : d = 0 := by omega
      rw [this, mul_zero, zero_pow (by norm_num)] at heq
      have : 0 < n.factorial := Nat.factorial_pos n
      omega
    have hmul : c ^ 2 * d ^ 2 = n.factorial + c ^ 2 := by
      rw [← mul_pow, ← heq]
    calc n.factorial = c ^ 2 * d ^ 2 - c ^ 2 := by omega
      _ = c ^ 2 * (d ^ 2 - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
  have hd_odd : Odd d := by
    have h2 : 2 ∣ d ^ 2 - 1 := by
      rcases hc2_dvd_fac with ⟨t, ht⟩
      rw [hfac_eq] at ht
      have : c ^ 2 * (d ^ 2 - 1) = c ^ 2 * (2 * t) := by linarith
      have : d ^ 2 - 1 = 2 * t := mul_left_cancel₀ (by positivity : c ^ 2 ≠ 0) this
      exact ⟨t, this⟩
    rw [Nat.odd_iff]
    by_contra hmod
    have hd_mod : d % 2 = 0 := by omega
    have hdz : d ≠ 0 := by
      rintro rfl
      have hfp := Nat.factorial_pos n
      simp at hfac_eq
      omega
    have hd1 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d (Nat.pos_of_ne_zero hdz)
    have hd2m : d ^ 2 % 2 = 0 := by rw [Nat.pow_mod, hd_mod]
    omega
  have hcop : Nat.Coprime d n.factorial := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let p := (Nat.gcd d n.factorial).minFac
    have hp : p.Prime := Nat.minFac_prime hne
    have hp_dvd : p ∣ Nat.gcd d n.factorial := Nat.minFac_dvd _
    have hp_d : p ∣ d := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
    have hp_fac : p ∣ n.factorial := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
    let a := c.factorization p
    have hpa_dvd : p ^ a ∣ c := Nat.ordProj_dvd c p
    have hpa_not : ¬ p ^ (a + 1) ∣ c := by
      intro h
      have := (hp.pow_dvd_iff_le_factorization hc_pos.ne').mp h
      change a + 1 ≤ a at this
      omega
    have hp2a1_fac : p ^ (2 * a + 1) ∣ n.factorial := by
      by_cases ha0 : a = 0
      · rw [ha0, mul_zero, zero_add, pow_one]
        exact hp_fac
      · have hpa_le : p ^ (2 * a) ≤ c ^ 2 := by
          have := Nat.pow_le_pow_left (Nat.le_of_dvd hc_pos hpa_dvd) 2
          rw [← pow_mul, mul_comm a 2] at this
          exact this
        have hpe_lt : p ^ (2 * a) < n := lt_of_le_of_lt hpa_le hkn
        have hnot : ¬ (n < 2 * p ∧ 2 * a = 1) := by omega
        have hval := pow_val_lt_factorial hp hn hpe_lt (by omega) hnot
        exact (pow_dvd_pow p hval).trans (pow_div_dvd_factorial p n hp.pos)
    have hcc : p ^ (2 * a + 1) ∣ c ^ 2 * (d ^ 2 - 1) := hfac_eq ▸ hp2a1_fac
    obtain ⟨c', hc'⟩ := hpa_dvd
    have hp_ndvd_c' : ¬ p ∣ c' := by
      intro h
      apply hpa_not
      rcases h with ⟨u, hu⟩
      exact ⟨u, by rw [hc', hu]; ring⟩
    have hc2_eq : c ^ 2 = p ^ (2 * a) * c' ^ 2 := by
      rw [hc', mul_pow, ← pow_mul, mul_comm a 2]
    rw [hc2_eq, mul_assoc, pow_succ] at hcc
    have hp_dvd_rem : p ∣ c' ^ 2 * (d ^ 2 - 1) :=
      (mul_dvd_mul_iff_left (pow_ne_zero (2 * a) hp.ne_zero)).mp hcc
    have hp_dvd_d2 : p ∣ d ^ 2 - 1 := by
      rcases hp.dvd_mul.mp hp_dvd_rem with h | h
      · exact False.elim (hp_ndvd_c' (hp.dvd_of_dvd_pow h))
      · exact h
    have hdz : d ≠ 0 := by
      rintro rfl
      have hfp := Nat.factorial_pos n
      simp at hfac_eq
      omega
    have hd1 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d (Nat.pos_of_ne_zero hdz)
    have hp_dvd_1 : p ∣ 1 := by
      have : p ∣ d ^ 2 - (d ^ 2 - 1) := Nat.dvd_sub (dvd_pow hp_d (by norm_num)) hp_dvd_d2
      rwa [Nat.sub_sub_self hd1] at this
    exact hp.not_dvd_one hp_dvd_1
  have hd_gt1 : 1 < d := by
    by_contra hle
    have : d = 0 ∨ d = 1 := by omega
    have hfp := Nat.factorial_pos n
    rcases this with h | h <;> simp [h] at hfac_eq <;> omega
  let q := d.minFac
  have hq_prime : q.Prime := Nat.minFac_prime hd_gt1.ne'
  have hq_dvd : q ∣ d := Nat.minFac_dvd d
  have hq_gt_n : n < q := by
    by_contra hle
    have hq_fac : q ∣ n.factorial := dvd_factorial_of_le hq_prime.pos (by omega)
    have hq_gcd : q ∣ Nat.gcd d n.factorial := Nat.dvd_gcd hq_dvd hq_fac
    rw [hcop.gcd_eq_one] at hq_gcd
    exact hq_prime.not_dvd_one hq_gcd
  have hq_ne_n1 : q ≠ n + 1 := by
    rintro hqn1
    have : Fact q.Prime := ⟨hq_prime⟩
    have hn_eq : n = q - 1 := by omega
    have hfac_cast : (n.factorial : ZMod q) = -1 := by
      rw [hn_eq]
      exact ZMod.wilsons_lemma q
    have hz : ((n.factorial + c ^ 2 : ℕ) : ZMod q) = (((c * d) ^ 2 : ℕ) : ZMod q) :=
      congrArg (Nat.cast : ℕ → ZMod q) heq
    have hqd : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).mpr hq_dvd
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hfac_cast, hqd, mul_zero,
      zero_pow (by norm_num : 2 ≠ 0)] at hz
    have hc2_1 : ((c ^ 2 - 1 : ℕ) : ZMod q) = 0 := by
      have hc1 : 1 ≤ c ^ 2 := by nlinarith
      rw [Nat.cast_sub hc1, Nat.cast_pow, Nat.cast_one]
      linear_combination hz
    have hdvd : q ∣ c ^ 2 - 1 := (ZMod.natCast_eq_zero_iff (c ^ 2 - 1) q).mp hc2_1
    have hpos : 0 < c ^ 2 - 1 := by
      have : 4 ≤ c ^ 2 := by nlinarith
      omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  have hq_ne_n2 : q ≠ n + 2 := by
    rintro hqn2
    have : Fact q.Prime := ⟨hq_prime⟩
    have hn1_eq : n + 1 = q - 1 := by omega
    have hwilson : ((n + 1).factorial : ZMod q) = -1 := by
      rw [hn1_eq]
      exact ZMod.wilsons_lemma q
    have hn1_cast : ((n + 1 : ℕ) : ZMod q) = -1 := by
      have h0 : ((n + 1 + 1 : ℕ) : ZMod q) = 0 := by
        rw [show n + 1 + 1 = q by omega, ZMod.natCast_self]
      push_cast at h0 ⊢
      linear_combination h0
    have hfac_cast : (n.factorial : ZMod q) = 1 := by
      rw [Nat.factorial_succ, Nat.cast_mul, hn1_cast] at hwilson
      linear_combination -hwilson
    have hz : ((n.factorial + c ^ 2 : ℕ) : ZMod q) = (((c * d) ^ 2 : ℕ) : ZMod q) :=
      congrArg (Nat.cast : ℕ → ZMod q) heq
    have hqd : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).mpr hq_dvd
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hfac_cast, hqd, mul_zero,
      zero_pow (by norm_num : 2 ≠ 0)] at hz
    have hc2_1 : ((c ^ 2 + 1 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination hz
    have hdvd : q ∣ c ^ 2 + 1 := (ZMod.natCast_eq_zero_iff (c ^ 2 + 1) q).mp hc2_1
    have hle := Nat.le_of_dvd (by positivity) hdvd
    omega
  refine ⟨c, d, hc2, rfl, hd_odd, hcop, ⟨q, hq_prime, by omega, hq_dvd⟩, hfac_eq⟩

end OMA.P_mse_3587363_R2_H1

theorem OMA.solution : OMA.R_mse_3587363_R2.H1 :=
  OMA.P_mse_3587363_R2_H1.main_proof
