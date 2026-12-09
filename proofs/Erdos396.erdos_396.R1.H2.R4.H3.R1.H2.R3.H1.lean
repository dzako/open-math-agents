-- Credit: @longvvy
import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R3

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R4.H3.R1.H2.R3.H1`

For `0 < r ≤ K`, `p` prime with `p ≤ K`, and `(2 * K)! ^ 2 ∣ n + r`, Legendre's formula shows that
`e = v_p((2 * K)!)` satisfies `r < p ^ e` and every carry index `j ∈ [e + 1, 2 * e]` contributes `1`
to `v_p(centralBinom n)`, yielding `v_p(n) < e ≤ v_p(centralBinom n)`.
-/

open Finset

private lemma lt_two_pow_of_ge_two : ∀ q : ℕ, 2 ≤ q → q + 1 < 2 ^ q := by
  intro q hq
  induction q with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 2
    · have : m = 1 := by omega
      subst this; norm_num
    · have h1 := ih (by omega)
      rw [pow_succ]
      omega

private lemma lt_pow_self_of_two_le {p : ℕ} (hp : 2 ≤ p) (m : ℕ) : m < p ^ m :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp m)

private lemma two_mul_div_le_div_two_mul (n d : ℕ) : 2 * (n / d) ≤ (2 * n) / d := by
  by_cases hd : d = 0
  · subst hd; simp
  · rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)]
    calc
      2 * (n / d) * d = 2 * (n / d * d) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n d)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R3.H1 := by
  intro K n r p hr_pos hr_le hp hp_le hdvd_sq
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hK2 : 2 ≤ K := hp2.trans hp_le
  set e : ℕ := (2 * K).factorial.factorization p with he_def
  -- Step 1: Lower bound `e ≥ (2 * K) / p` using Legendre's formula (`padicValNat_factorial`).
  have hq_le_e : (2 * K) / p ≤ e := by
    have hlt_pow : 2 * K < p ^ (2 * K + 1) :=
      (Nat.lt_succ_self (2 * K)).trans (lt_pow_self_of_two_le hp2 (2 * K + 1))
    have hlt_log : Nat.log p (2 * K) < 2 * K + 1 :=
      Nat.log_lt_of_lt_pow (by omega) hlt_pow
    have hleg := padicValNat_factorial (p := p) (n := 2 * K) (b := 2 * K + 1) hlt_log
    rw [he_def, Nat.factorization_def _ hp, hleg]
    have h1mem : 1 ∈ Finset.Ico 1 (2 * K + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    calc
      (2 * K) / p = (2 * K) / p ^ 1 := by rw [pow_one]
      _ ≤ ∑ i ∈ Finset.Ico 1 (2 * K + 1), (2 * K) / p ^ i :=
        Finset.single_le_sum (f := fun i => (2 * K) / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
  -- Step 2: Deduce `r ≤ K < p ^ e`.
  have hr_lt_pe : r < p ^ e := by
    set q : ℕ := (2 * K) / p
    have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    have h2K_lt : 2 * K < (q + 1) * p := by
      have hrem : 2 * K % p < p := Nat.mod_lt _ hp.pos
      have hdiv := Nat.div_add_mod (2 * K) p
      have hmul : p * q + 2 * K % p = 2 * K := hdiv
      nlinarith
    have hqp : q + 1 < 2 * p ^ (q - 1) := by
      have h2q : q + 1 < 2 ^ q := lt_two_pow_of_ge_two q hq2
      have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
        ring
      have hmono : 2 ^ (q - 1) ≤ p ^ (q - 1) := Nat.pow_le_pow_left hp2 (q - 1)
      omega
    have hK_lt_pq : K < p ^ q := by
      have hpow_p : p ^ (q - 1) * p = p ^ q := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
      have h1 : (q + 1) * p ≤ 2 * p ^ q := by
        calc
          (q + 1) * p ≤ (2 * p ^ (q - 1)) * p := Nat.mul_le_mul_right p hqp.le
          _ = 2 * (p ^ (q - 1) * p) := by ring
          _ = 2 * p ^ q := by rw [hpow_p]
      omega
    have hpq_le : p ^ q ≤ p ^ e := Nat.pow_le_pow_right hp.pos hq_le_e
    omega
  -- Step 3: `p ^ (2 * e) ∣ n + r` and `r < p ^ e` force `n.factorization p < e`.
  have hp2e_dvd : p ^ (2 * e) ∣ n + r := by
    have hpe_fac : p ^ e ∣ (2 * K).factorial := Nat.ordProj_dvd _ p
    have hsq : p ^ (2 * e) ∣ (2 * K).factorial ^ 2 := by
      rw [show 2 * e = e * 2 by ring, pow_mul]
      exact pow_dvd_pow_of_dvd hpe_fac 2
    exact hsq.trans hdvd_sq
  have hn_lt_e : n.factorization p < e := by
    by_contra hge
    push Not at hge
    have hpe_n : p ^ e ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr hge
    have hpe_nr : p ^ e ∣ n + r := (pow_dvd_pow p (by omega : e ≤ 2 * e)).trans hp2e_dvd
    have hpe_r : p ^ e ∣ r := (Nat.dvd_add_right hpe_n).mp hpe_nr
    have := Nat.le_of_dvd hr_pos hpe_r
    omega
  -- Step 4: Every carry index `j ∈ [e + 1, 2 * e]` contributes `1` to `v_p(centralBinom n)`.
  have he_le_cb : e ≤ n.centralBinom.factorization p := by
    let b : ℕ := 2 * n + 2 * e + 1
    have h2n_lt : 2 * n < p ^ b :=
      (by omega : 2 * n < b).trans (lt_pow_self_of_two_le hp2 b)
    have hn_lt : n < p ^ b := (by omega : n < 2 * n).trans h2n_lt
    have hleg2n : (2 * n).factorial.factorization p = ∑ j ∈ Finset.Ico 1 b, (2 * n) / p ^ j := by
      rw [Nat.factorization_def _ hp]
      exact padicValNat_factorial (Nat.log_lt_of_lt_pow (by omega) h2n_lt)
    have hlegn : n.factorial.factorization p = ∑ j ∈ Finset.Ico 1 b, n / p ^ j := by
      rw [Nat.factorization_def _ hp]
      exact padicValNat_factorial (Nat.log_lt_of_lt_pow hn0 hn_lt)
    have hident : n.centralBinom * (n.factorial * n.factorial) = (2 * n).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
      linarith
    have hval_add : n.centralBinom.factorization p + 2 * n.factorial.factorization p =
        (2 * n).factorial.factorization p := by
      have hcb0 : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
      have hfac0 : n.factorial ≠ 0 := Nat.factorial_ne_zero n
      have h1 := congrArg (fun m : ℕ => m.factorization p) hident
      rw [Nat.factorization_mul hcb0 (mul_ne_zero hfac0 hfac0),
        Nat.factorization_mul hfac0 hfac0] at h1
      simp only [Finsupp.add_apply] at h1
      omega
    have hcb_sum : n.centralBinom.factorization p =
        ∑ j ∈ Finset.Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
      have hadd : (∑ j ∈ Finset.Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j))) +
          2 * ∑ j ∈ Finset.Ico 1 b, n / p ^ j =
          ∑ j ∈ Finset.Ico 1 b, (2 * n) / p ^ j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        exact Nat.sub_add_cancel (two_mul_div_le_div_two_mul n (p ^ j))
      rw [hleg2n, hlegn] at hval_add
      omega
    have hsub : Finset.Ico (e + 1) (2 * e + 1) ⊆ Finset.Ico 1 b := by
      intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    have hterm : ∀ j ∈ Finset.Ico (e + 1) (2 * e + 1),
        1 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
      have hpj_dvd : p ^ j ∣ n + r := (pow_dvd_pow p (by omega : j ≤ 2 * e)).trans hp2e_dvd
      obtain ⟨t, ht⟩ := hpj_dvd
      have h2r_lt : 2 * r < p ^ j := by
        calc
          2 * r < 2 * p ^ e := Nat.mul_lt_mul_of_pos_left hr_lt_pe (by norm_num)
          _ ≤ p * p ^ e := Nat.mul_le_mul_right (p ^ e) hp2
          _ = p ^ (e + 1) := by rw [pow_succ, mul_comm]
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
      have ht_pos : 1 ≤ t := by
        by_contra ht0
        have : t = 0 := by omega
        rw [this, mul_zero] at ht
        omega
      have hdiv_n : n / p ^ j = t - 1 := by
        have hdecomp : n = (p ^ j - r) + p ^ j * (t - 1) := by
          have : p ^ j * t = p ^ j * (t - 1) + p ^ j := by
            rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ht_pos]
          omega
        rw [hdecomp, Nat.add_mul_div_left _ _ hpj_pos,
          Nat.div_eq_of_lt (by omega : p ^ j - r < p ^ j), zero_add]
      have hdiv_2n : (2 * n) / p ^ j = 2 * t - 1 := by
        have hdecomp : 2 * n = (p ^ j - 2 * r) + p ^ j * (2 * t - 1) := by
          have h1 : p ^ j * (2 * t) = p ^ j * (2 * t - 1) + p ^ j := by
            rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2 * t)]
          have h2 : p ^ j * (2 * t) = 2 * (p ^ j * t) := by ring
          omega
        rw [hdecomp, Nat.add_mul_div_left _ _ hpj_pos,
          Nat.div_eq_of_lt (by omega : p ^ j - 2 * r < p ^ j), zero_add]
      rw [hdiv_n, hdiv_2n]
      omega
    calc
      e = (Finset.Ico (e + 1) (2 * e + 1)).card := by rw [Nat.card_Ico]; omega
      _ = ∑ _j ∈ Finset.Ico (e + 1) (2 * e + 1), 1 := by simp
      _ ≤ ∑ j ∈ Finset.Ico (e + 1) (2 * e + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
        Finset.sum_le_sum hterm
      _ ≤ ∑ j ∈ Finset.Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
        Finset.sum_le_sum_of_subset hsub
      _ = n.centralBinom.factorization p := hcb_sum.symm
  omega

