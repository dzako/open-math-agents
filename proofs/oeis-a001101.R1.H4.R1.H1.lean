import OMAReductions.R_oeis_a001101_R1_H4_R1

/-! Bridge from natural-number `Nat.log 2` lower bound to real `Real.log` lower bound for Moran numbers. -/

open Filter OMA.S_oeis_a001101
open scoped Classical

theorem OMA.solution : OMA.R_oeis_a001101_R1_H4_R1.H1 := by
  rintro ⟨k, N, hk1, hbound⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Real.log 2) ^ 2 / (k : ℝ), by positivity, ?_⟩
  rw [eventually_atTop]
  refine ⟨max N 2, fun x hx => ?_⟩
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hnat : (x : ℝ) ≤ (k : ℝ) * (Nat.count IsMoran x : ℝ) * ((Nat.log 2 x : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hbound x hxN
  have hpow2 : ((2 : ℕ) ^ Nat.log 2 x : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0)
  have hlog_le : ((Nat.log 2 x : ℕ) : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 x) (by simpa using hpow2)
    simpa [Real.log_pow] using h
  have hlog_div : ((Nat.log 2 x : ℕ) : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_le
  have hsq : ((Nat.log 2 x : ℕ) : ℝ) ^ 2 ≤ (Real.log (x : ℝ) / Real.log 2) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_div 2
  have hmul : (x : ℝ) ≤ (k : ℝ) * (Nat.count IsMoran x : ℝ) * (Real.log (x : ℝ) / Real.log 2) ^ 2 :=
    le_trans hnat (mul_le_mul_of_nonneg_left hsq (by positivity))
  rw [div_pow] at hmul
  rw [div_le_div_iff₀ hk_pos hx_pos]
  have hmul' : (x : ℝ) * (Real.log 2) ^ 2 ≤ (k : ℝ) * (Nat.count IsMoran x : ℝ) * Real.log (x : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hmul (sq_nonneg (Real.log 2))
    have hne : (Real.log 2) ^ 2 ≠ 0 := pow_ne_zero 2 hlog2_pos.ne'
    have hrhs : (k : ℝ) * (Nat.count IsMoran x : ℝ) * (Real.log (x : ℝ) ^ 2 / (Real.log 2) ^ 2) *
        (Real.log 2) ^ 2 = (k : ℝ) * (Nat.count IsMoran x : ℝ) * Real.log (x : ℝ) ^ 2 := by
      field_simp [hne]
    linarith
  linarith
