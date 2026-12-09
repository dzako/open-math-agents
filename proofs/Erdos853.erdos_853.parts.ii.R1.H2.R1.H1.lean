import OMAReductions.R_Erdos853_erdos_853_parts_ii_R1_H2_R1

open Filter Erdos853

theorem OMA.solution :
    OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1.H1 := by
  intro hcore C
  obtain ⟨N, hN⟩ := hcore ⌈max (0 : ℝ) C⌉₊
  refine eventually_atTop.mpr ⟨max N 2, fun n hn => ?_⟩
  dsimp only
  intro hpos heven hfirst hprev
  have hnat : ⌈max (0 : ℝ) C⌉₊ * (Nat.log 2 n + 1) ≤ primeGap (n + 1) :=
    hN n (le_trans (le_max_left _ _) hn) hpos heven hfirst hprev
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := le_max_right N 2; omega)
  have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have hlogn_le : Real.log (n : ℝ) ≤ (Nat.log 2 n + 1 : ℕ) := by
    have h1 := Real.log_le_log hn_pos hlt.le
    rw [Real.log_pow] at h1
    have hnn : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by have := le_max_right N 2; omega))
  have hC_le : C ≤ (⌈max (0 : ℝ) C⌉₊ : ℝ) :=
    le_trans (le_max_right 0 C) (Nat.le_ceil _)
  calc C * Real.log (n : ℝ)
      ≤ (⌈max (0 : ℝ) C⌉₊ : ℝ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hC_le hlogn_nn
    _ ≤ (⌈max (0 : ℝ) C⌉₊ : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlogn_le (Nat.cast_nonneg _)
    _ = ((⌈max (0 : ℝ) C⌉₊ * (Nat.log 2 n + 1) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (primeGap (n + 1) : ℝ) := by exact_mod_cast hnat
