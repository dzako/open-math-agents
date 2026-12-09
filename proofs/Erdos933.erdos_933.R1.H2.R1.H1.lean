import OMAReductions.R_Erdos933_erdos_933_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos933_erdos_933_R1_H2_R1.H1 := by
  intro hcore C hC hinf
  set M : ℕ := ⌊C⌋₊
  have hM_le : (M : ℝ) ≤ C := Nat.floor_le hC.le
  have hC_lt : C < (M : ℝ) + 1 := Nat.lt_floor_add_one C
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 := Real.log_lt_log (by norm_num) h1
    rwa [Real.log_exp] at h2
  have hhyp : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n * Nat.log 3 n < 2 ^ Erdos933.k n * 3 ^ Erdos933.l n := by
    intro N
    obtain ⟨n, hn_mem, hn_gt⟩ := hinf.exists_gt (max N 2)
    refine ⟨n, le_trans (le_max_left _ _) hn_gt.le, ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn_gt.le
    have hlog3_le : (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) := by
      have hpow : (3 : ℝ) ^ Nat.log 3 n ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 3 (by omega)
      have h := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at h
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 3 n)]
    have hltR : (M : ℝ) * (n : ℝ) * (Nat.log 3 n : ℝ) < ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := by
      have h1 : (M : ℝ) * (n : ℝ) * (Nat.log 3 n : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ) := by
        have hMn : (M : ℝ) * (n : ℝ) ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_right hM_le (Nat.cast_nonneg n)
        exact mul_le_mul hMn hlog3_le (Nat.cast_nonneg _) (by positivity)
      exact lt_of_le_of_lt h1 hn_mem
    exact_mod_cast hltR
  have hres := hcore M hhyp
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hn, hlt⟩ := hres (max (N + 1) 2)
  have hn_gt : N < n := by have := le_max_left (N + 1) 2; omega
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  refine ⟨n, ?_, hn_gt⟩
  have hlogn_lt : Real.log (n : ℝ) < (Nat.log 2 n : ℝ) + 1 := by
    have hpow : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have h := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hpow
    rw [Real.log_pow] at h
    push_cast at h
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hltR : (((M + 2) * n * (Nat.log 2 n + 1) : ℕ) : ℝ) <
      ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) := by exact_mod_cast hlt
  push_cast at hltR
  have hcmp : (C + 1) * (n : ℝ) * Real.log (n : ℝ) ≤ ((M : ℝ) + 2) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 1) := by
    have h1 : (C + 1) * (n : ℝ) ≤ ((M : ℝ) + 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    exact mul_le_mul h1 hlogn_lt.le hlogn_nn (by positivity)
  push_cast
  exact lt_of_le_of_lt hcmp hltR
