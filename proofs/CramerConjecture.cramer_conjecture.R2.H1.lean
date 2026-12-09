import OMAReductions.R_CramerConjecture_cramer_conjecture_R2
import Mathlib

-- Step CramerConjecture.cramer_conjecture.R2.H1: the binary-logarithm to real-logarithm bridge.

open Filter Asymptotics

lemma natLog2_le_two_log (x : ℕ) : ((Nat.log 2 x : ℕ) : ℝ) ≤ 2 * Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hpow : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hpowR : ((2 : ℝ) ^ Nat.log 2 x) ≤ (x : ℝ) := by exact_mod_cast hpow
  have hl := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hl
  have := Real.log_two_gt_d9
  have h0 : (0 : ℝ) ≤ (Nat.log 2 x : ℝ) := by positivity
  nlinarith

theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R2.H1 := by
  unfold OMA.R_CramerConjecture_cramer_conjecture_R2.H1
  rintro ⟨C, N, h⟩
  refine IsBigO.of_bound (4 * C) ?_
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have h1 := h n hn
  have hL := natLog2_le_two_log (Nat.nth Nat.Prime n)
  have h0 : (0 : ℝ) ≤ ((Nat.log 2 (Nat.nth Nat.Prime n) : ℕ) : ℝ) := by positivity
  have hR : ((primeGap n : ℕ) : ℝ) ≤ (C : ℝ) * ((Nat.log 2 (Nat.nth Nat.Prime n) : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast h1
  have hsq : ((Nat.log 2 (Nat.nth Nat.Prime n) : ℕ) : ℝ) ^ 2
      ≤ 4 * (Real.log (Nat.nth Nat.Prime n)) ^ 2 := by nlinarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hC : (0 : ℝ) ≤ C := by positivity
  calc ((primeGap n : ℕ) : ℝ) ≤ (C : ℝ) * ((Nat.log 2 (Nat.nth Nat.Prime n) : ℕ) : ℝ) ^ 2 := hR
    _ ≤ (C : ℝ) * (4 * (Real.log (Nat.nth Nat.Prime n)) ^ 2) := mul_le_mul_of_nonneg_left hsq hC
    _ = (4 * C : ℝ) * (Real.log (Nat.nth Nat.Prime n)) ^ 2 := by ring
