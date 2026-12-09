import OMAStatements.S_mo_225548
import Mathlib

/-! The equation reads `(1 + k ^ 2) * z ^ 2 = 1`. With the real number `r = sqrt (1 / (1 + k ^ 2))` it
becomes `(z - r) * (z + r) * (1 + k ^ 2) = 0`, so `z = r` or `z = -r`, both real. -/

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have hk : (0 : ℝ) < 1 + k ^ 2 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (1 / (1 + k ^ 2)) := ⟨_, rfl⟩
  have hr2 : r ^ 2 * (1 + k ^ 2) = 1 := by
    rw [hr, Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ 1 hk.ne'
  have hc : (r : ℂ) ^ 2 * (1 + (k : ℂ) ^ 2) = 1 := by exact_mod_cast hr2
  have hne : (1 + (k : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hk.ne'
  have hz : (z - r) * (z + r) * (1 + (k : ℂ) ^ 2) = 0 := by linear_combination h - hc
  rcases mul_eq_zero.1 hz with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · rw [sub_eq_zero.1 h2]
      exact Complex.ofReal_im r
    · rw [eq_neg_of_add_eq_zero_left h2, Complex.neg_im, Complex.ofReal_im, neg_zero]
  · exact absurd h1 hne
