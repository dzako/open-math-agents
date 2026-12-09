import OMAReductions.R_Erdos396_erdos_396_R9_H2_R3
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R9.H2.R3.H3`

For `2 ≤ B`, `k < B`, and `M = (k + 1)! * ∏_{q ≤ B, q prime} q`, we prove:
1. `k + 1 < M`, since `2 ≤ ∏_{q ≤ B, q prime} q` and `k + 1 ≤ (k + 1)!`.
2. Every prime divisor of `M` is at most `B`.
3. For every `t : ℕ` and `n = M * (t + 1) - 1`, `p ^ (v_p((k + 1)!) + 1) ∣ n + 1` for every prime
   `p ≤ B`. Consequently:
   - `padicValNat p (n - i) = padicValNat p (i + 1)` for every `i ≤ k`, so
     `∑ i ∈ range (k + 1), padicValNat 2 (n - i) = padicValNat 2 (k + 1)!` and
     `(n.descFactorial (k + 1)).factorization p = padicValNat p (k + 1)!`.
   - For `p = 2`, `2 ^ (a + 1) ∣ n + 1` forces `a + 1 ≤ (Nat.digits 2 n).sum`.
   - For odd primes `p ≤ B`, `p ^ (a + 1) ∣ n + 1` forces `n % p ^ j = p ^ j - 1` for all
     `1 ≤ j ≤ a + 1`, giving `a + 1` Kummer carries in `padicValNat_choose'`, hence
     `a ≤ (Nat.centralBinom n).factorization p`.
-/

open Finset
open scoped BigOperators

private lemma digits_two_sum_ge_of_pow_dvd :
    ∀ m n : ℕ, 2 ^ m ∣ n + 1 → m ≤ (Nat.digits 2 n).sum := by
  intro m
  induction m with
  | zero =>
    intro _ _
    exact Nat.zero_le _
  | succ m ih =>
    intro n h
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    have h2 : 2 ∣ n + 1 := dvd_trans (dvd_mul_right 2 (2 ^ m)) (hpow ▸ h)
    have h2le : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos m)
    have hge : 2 ^ (m + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) h
    have hn_pos : 0 < n := by omega
    have hmod : n % 2 = 1 := by omega
    have hhalf : 2 ^ m ∣ n / 2 + 1 := by
      have hEq : n + 1 = 2 * (n / 2 + 1) := by omega
      rw [hpow, hEq] at h
      exact (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp h
    have hrec := ih (n / 2) hhalf
    rw [Nat.digits_def' (by decide : 1 < 2) hn_pos, List.sum_cons, hmod]
    omega

private lemma padicValNat_sub_eq_of_pow_succ_dvd {p A b : ℕ} [Fact p.Prime]
    (hb0 : b ≠ 0) (hbA : b < A) (hdvd : p ^ (padicValNat p b + 1) ∣ A) :
    padicValNat p (A - b) = padicValNat p b := by
  set v := padicValNat p b
  have hsub0 : A - b ≠ 0 := by omega
  have hadd : (A - b) + b = A := Nat.sub_add_cancel hbA.le
  have hpv_b : p ^ v ∣ b := pow_padicValNat_dvd
  have hpv_A : p ^ v ∣ A := dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ v)) hdvd
  have hpv_sub : p ^ v ∣ A - b := (Nat.dvd_add_iff_left hpv_b).mpr (hadd.symm ▸ hpv_A)
  have hge : v ≤ padicValNat p (A - b) := (padicValNat_dvd_iff_le hsub0).mp hpv_sub
  have hnot : ¬ p ^ (v + 1) ∣ A - b := by
    intro hsub
    have hpb1 : p ^ (v + 1) ∣ b := (Nat.dvd_add_iff_right hsub).mpr (hadd.symm ▸ hdvd)
    have hle := (padicValNat_dvd_iff_le hb0).mp hpb1
    omega
  have hlt : padicValNat p (A - b) < v + 1 := by
    by_contra hle
    push Not at hle
    exact hnot ((padicValNat_dvd_iff_le hsub0).mpr hle)
  omega

private lemma sum_padicValNat_range_add_one (p m : ℕ) [Fact p.Prime] :
    ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), add_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9_H2_R3.H3 := by
  intro k B hB2 hkB
  set P := ∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q
  set M := (k + 1).factorial * P
  have hP_pos : 0 < P :=
    Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  have h2_mem : 2 ∈ (Finset.range (B + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have h2_dvd_P : 2 ∣ P := Finset.dvd_prod_of_mem _ h2_mem
  have h2_le_P : 2 ≤ P := Nat.le_of_dvd hP_pos h2_dvd_P
  have hk_le_fact : k + 1 ≤ (k + 1).factorial := Nat.self_le_factorial (k + 1)
  have hMlt : k + 1 < M := by
    have h1 : 2 * (k + 1) ≤ (k + 1).factorial * P := by nlinarith
    omega
  refine ⟨hMlt, ?_, ?_⟩
  · intro p hp hdiv
    rcases hp.dvd_mul.mp hdiv with hfac | hP
    · have hle := hp.dvd_factorial.mp hfac
      omega
    · obtain ⟨q, hq_mem, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hP
      have hqP : q.Prime := (Finset.mem_filter.mp hq_mem).2
      have hqlt : q < B + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hq_mem).1
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqP).mp hpq
      omega
  · intro t
    set n := M * (t + 1) - 1
    have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hn_succ : n + 1 = M * (t + 1) := by omega
    have hkn : k < n := by omega
    have hn_pos : 1 ≤ n := by omega
    have hpow_dvd_succ : ∀ p : ℕ, p.Prime → p ≤ B →
        p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 := by
      intro p hp hpB
      have : Fact p.Prime := ⟨hp⟩
      have hp_mem : p ∈ (Finset.range (B + 1)).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
      have hp_dvd_P : p ∣ P := Finset.dvd_prod_of_mem _ hp_mem
      have hmul_dvd : p ^ padicValNat p (k + 1).factorial * p ∣ (k + 1).factorial * P :=
        mul_dvd_mul pow_padicValNat_dvd hp_dvd_P
      rw [← pow_succ] at hmul_dvd
      exact dvd_trans hmul_dvd (hn_succ.symm ▸ dvd_mul_right M (t + 1))
    constructor
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h2_succ : 2 ^ (padicValNat 2 (k + 1).factorial + 1) ∣ n + 1 :=
        hpow_dvd_succ 2 Nat.prime_two hB2
      have hsum_eq : ∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) =
          padicValNat 2 (k + 1).factorial := by
        calc
          ∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i)
              = ∑ i ∈ Finset.range (k + 1), padicValNat 2 (i + 1) := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hik : i < k + 1 := Finset.mem_range.mp hi
                have hdvd_fac : i + 1 ∣ (k + 1).factorial :=
                  Nat.dvd_factorial (Nat.succ_pos i) (by omega)
                have hv_le : padicValNat 2 (i + 1) ≤ padicValNat 2 (k + 1).factorial :=
                  (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (k + 1))).mp
                    (dvd_trans pow_padicValNat_dvd hdvd_fac)
                have hpow_i : 2 ^ (padicValNat 2 (i + 1) + 1) ∣ n + 1 :=
                  dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h2_succ
                have hsub : n - i = (n + 1) - (i + 1) := by omega
                rw [hsub]
                exact padicValNat_sub_eq_of_pow_succ_dvd (Nat.succ_ne_zero i) (by omega) hpow_i
          _ = padicValNat 2 (k + 1).factorial := sum_padicValNat_range_add_one 2 (k + 1)
      have hdig := digits_two_sum_ge_of_pow_dvd (padicValNat 2 (k + 1).factorial + 1) n h2_succ
      omega
    · intro p hp hp2 hpB
      have : Fact p.Prime := ⟨hp⟩
      set a := padicValNat p (k + 1).factorial
      have hp_succ : p ^ (a + 1) ∣ n + 1 := hpow_dvd_succ p hp hpB
      have hlhs : (n.descFactorial (k + 1)).factorization p = a := by
        rw [Nat.descFactorial_eq_prod_range,
          Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega),
          Finsupp.finsetSum_apply]
        calc
          ∑ i ∈ Finset.range (k + 1), (n - i).factorization p
              = ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) :=
                Finset.sum_congr rfl fun i _ => Nat.factorization_def (n - i) hp
          _ = ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hik : i < k + 1 := Finset.mem_range.mp hi
                have hdvd_fac : i + 1 ∣ (k + 1).factorial :=
                  Nat.dvd_factorial (Nat.succ_pos i) (by omega)
                have hv_le : padicValNat p (i + 1) ≤ a :=
                  (padicValNat_dvd_iff_le (Nat.factorial_ne_zero (k + 1))).mp
                    (dvd_trans pow_padicValNat_dvd hdvd_fac)
                have hpow_i : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 :=
                  dvd_trans (Nat.pow_dvd_pow p (by omega)) hp_succ
                have hsub : n - i = (n + 1) - (i + 1) := by omega
                rw [hsub]
                exact padicValNat_sub_eq_of_pow_succ_dvd (Nat.succ_ne_zero i) (by omega) hpow_i
          _ = a := sum_padicValNat_range_add_one p (k + 1)
      have hrhs : a + 1 ≤ (Nat.centralBinom n).factorization p := by
        rw [Nat.factorization_def _ hp]
        have hval : padicValNat p n.centralBinom =
            ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
          simpa only [Nat.centralBinom, two_mul] using
            (padicValNat_choose' (p := p) (n := n) (k := n) (Nat.lt_succ_self (Nat.log p (n + n))))
        rw [hval]
        have hsub : Finset.Ico 1 (a + 2) ⊆
            (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
          intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
          have hpj_dvd : p ^ j ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow p (by omega)) hp_succ
          have hpj_le : p ^ j ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hpj_dvd
          have hj_log : j ≤ Nat.log p (2 * n) :=
            Nat.le_log_of_pow_le hp.one_lt (by omega)
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, ?_⟩
          obtain ⟨q, hq⟩ := hpj_dvd
          have hp3 : 3 ≤ p := by have := hp.two_le; omega
          have hge3 : 3 ≤ p ^ j := by
            calc 3 ≤ p := hp3
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
          have hq_pos : 1 ≤ q := by
            by_contra hq0
            have : q = 0 := by omega
            subst this
            omega
          have hmod_eq : n % p ^ j = p ^ j - 1 := by
            have hq1 : p ^ j * (q - 1) + p ^ j = p ^ j * q := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel hq_pos]
            have hn_eq : n = (p ^ j - 1) + p ^ j * (q - 1) := by omega
            rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod_eq]
          omega
        calc
          a + 1 = (Finset.Ico 1 (a + 2)).card := by simp
          _ ≤ ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
                (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := Finset.card_le_card hsub
      omega
