import OMAStatements.S_mo_70345
import Mathlib

/-!
Expanding the square gives `S x k = Q_k - 2 μ_k A_k + k μ_k ^ 2` with `A_k = Σ x_i` and
`Q_k = Σ x_i ^ 2`. With `A_n = n μ_n` and `μ_{n+1} = (A_n + x_{n+1}) / (n + 1)`, Welford's
identity becomes a polynomial identity, checked by `linear_combination`.
-/

open OMA.S_mo_70345 in
theorem OMA.solution : type_of% @OMA.S_mo_70345.main := by
  intro x n
  have hexp : ∀ k : ℕ, S x k = (∑ i ∈ Finset.Icc 1 k, x i ^ 2)
      - 2 * mean x k * (∑ i ∈ Finset.Icc 1 k, x i) + (k : ℝ) * mean x k ^ 2 := by
    intro k
    have h : ∀ i, (x i - mean x k) ^ 2 = x i ^ 2 - 2 * mean x k * x i + mean x k ^ 2 :=
      fun i => by ring
    rw [S, Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hA : (∑ i ∈ Finset.Icc 1 n, x i) = (n : ℝ) * mean x n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · rw [mean, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 h.ne')]
  have hm : mean x (n + 1) = ((∑ i ∈ Finset.Icc 1 n, x i) + x (n + 1)) * ((n : ℝ) + 1)⁻¹ := by
    rw [mean, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), div_eq_mul_inv, Nat.cast_add_one]
  have ht : ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
  rw [hexp (n + 1), hexp n, hm, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), div_eq_mul_inv, Nat.cast_add_one]
  linear_combination ((-2 * ((n : ℝ) + 1)⁻¹ + ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ ^ 2) *
      ((∑ i ∈ Finset.Icc 1 n, x i) + (n : ℝ) * mean x n + 2 * x (n + 1)) + 2 * mean x n) * hA +
    (((n : ℝ) + 1)⁻¹ * ((n : ℝ) * mean x n + x (n + 1)) ^ 2 - x (n + 1) ^ 2
      - (n : ℝ) * mean x n ^ 2) * ht
