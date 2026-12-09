import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1

open Asymptotics Finset Filter Real
open scoped ArithmeticFunction.sigma Classical

theorem OMA.solution :
    OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1.H1 := by
  intro hcore m hm
  obtain ⟨N, hN⟩ := hcore (2 * m) (by omega)
  refine ⟨max N 16, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 := Real.log_lt_log (by norm_num) h1
    rwa [Real.log_exp] at h2
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h1 : Real.exp 1 < (n : ℝ) := by
      have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  have hlog2n_ge4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hM_ge2 : 2 ≤ Nat.log 2 (Nat.log 2 n) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlogn_lt : Real.log (n : ℝ) < (Nat.log 2 n : ℝ) + 1 := by
    have h1 : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have h2 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ 2 * (Nat.log 2 (Nat.log 2 n) : ℝ) := by
    have h1 : (Nat.log 2 n : ℝ) + 1 < (2 : ℝ) ^ (Nat.log 2 (Nat.log 2 n) + 2) := by
      have hlt : Nat.log 2 n < 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) :=
        Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.log 2 n)
      have h2 : Nat.log 2 n + 1 < 2 ^ (Nat.log 2 (Nat.log 2 n) + 2) := by
        rw [pow_succ]; omega
      exact_mod_cast h2
    have h2 := Real.log_lt_log (by linarith) (lt_trans hlogn_lt h1)
    rw [Real.log_pow] at h2
    push_cast at h2
    have hM2R : (2 : ℝ) ≤ (Nat.log 2 (Nat.log 2 n) : ℝ) := by exact_mod_cast hM_ge2
    nlinarith
  have hfilter : (n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n) =
      (n.divisors.filter fun k => 2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * ∑ d ∈ k.divisors, d = n) := by
    ext k
    simp only [Finset.mem_filter, ArithmeticFunction.sigma_apply, pow_one]
    constructor
    · rintro ⟨hkd, hsq, heq⟩
      refine ⟨hkd, ?_, hsq, heq⟩
      by_contra hlt2
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · simp at heq; omega
      · simp at heq; omega
    · rintro ⟨hkd, _, hsq, heq⟩
      exact ⟨hkd, hsq, heq⟩
  rw [hfilter]
  set E : ℕ := 2 * m * Nat.log 2 (Nat.log 2 n)
  have hE_pos : (0 : ℝ) < (E : ℝ) := by
    have : 0 < E := by dsimp only [E]; nlinarith
    exact_mod_cast this
  have hreal : ((n.divisors.filter fun k => 2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * ∑ d ∈ k.divisors, d = n).card : ℝ) ^ (E : ℝ) ≤
      (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hN n hnN
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hreal
    (by positivity : (0 : ℝ) ≤ 1 / (E : ℝ))
  rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hE_pos.ne', Real.rpow_one] at hroot
  have hexp : 1 / (E : ℝ) ≤ 1 / ((m : ℝ) * Real.log (Real.log (n : ℝ))) := by
    apply one_div_le_one_div_of_le (mul_pos (by exact_mod_cast (by omega : 0 < m)) hll_pos)
    dsimp only [E]
    push_cast
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  exact le_trans hroot (Real.rpow_le_rpow_of_exponent_le hn1R hexp)
