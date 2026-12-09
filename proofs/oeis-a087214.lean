import OMAStatements.S_oeis_a087214
import Mathlib

open OMA.S_oeis_a087214

theorem OMA.solution : type_of% @OMA.S_oeis_a087214.main := by
  have key (m : ℕ) : 2 * a (m + 2) - ((m : ℚ) + 2) * (m + 1) * a m = 2 := by
    have h := congrArg (PowerSeries.coeff (m + 2)) (show (1 - (1 / 2 : ℚ) • PowerSeries.X ^ 2) * E = PowerSeries.exp ℚ by rw [E, mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp), mul_one])
    rw [sub_mul, one_mul, map_sub, smul_mul_assoc, LinearMap.map_smul, PowerSeries.coeff_X_pow_mul', if_pos (by omega), PowerSeries.coeff_exp, Nat.factorial_succ, Nat.factorial_succ] at h
    rw [a, a, Nat.factorial_succ, Nat.factorial_succ]
    push_cast [smul_eq_mul] at h ⊢
    linear_combination (2 * ((m + 2 : ℚ) * (m + 1) * m.factorial)) * h + 2 * mul_inv_cancel₀ (by positivity : ((m + 2 : ℚ) * (m + 1) * m.factorial) ≠ 0)
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have := key (k + 1)
  simp only [Nat.reduceSubDiff]
  push_cast at this ⊢
  linear_combination this - key k
