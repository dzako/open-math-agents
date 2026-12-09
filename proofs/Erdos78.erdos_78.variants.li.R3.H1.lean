import OMAReductions.R_Erdos78_erdos_78_variants_li_R3

open Filter Real

lemma OMA.e78_natlog_le (n : ℕ) (hn : 1 ≤ n) : ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log n := by
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hp : (3 : ℝ) ^ (Nat.log 3 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 (by omega)
  have hl : Real.log ((3 : ℝ) ^ (Nat.log 3 n)) ≤ Real.log n :=
    Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have h0 : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := by positivity
  nlinarith

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R3.H1 := by
  unfold OMA.R_Erdos78_erdos_78_variants_li_R3.H1
  rintro ⟨C, hC, adj, hadj, hev⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, adj, hadj, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n h hn
  have hle : Nat.log 3 n ^ C ≤ ⌈(Real.log n) ^ (C : ℝ)⌉₊ := by
    have h1 := OMA.e78_natlog_le n hn
    have h2 : ((Nat.log 3 n ^ C : ℕ) : ℝ) ≤ (Real.log n) ^ (C : ℝ) := by
      rw [Real.rpow_natCast]
      push_cast
      exact pow_le_pow_left₀ (by positivity) h1 C
    exact_mod_cast h2.trans (Nat.le_ceil _)
  exact ⟨h.1.mono hle, h.2.mono hle⟩
