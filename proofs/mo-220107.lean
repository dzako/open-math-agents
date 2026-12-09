import OMAStatements.S_mo_220107
import Mathlib

/-!
Subtracting the two equations gives (B - D) * (e - 1) = 0 with e = exp(i log 2).
If e = 1 then log 2 = 2 π n for an integer n, impossible since 0 < log 2 < 1 < 2 π.
Hence B = D, and then A = C from the first equation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220107.main := by
  intro A B C D h1 h2
  have he : Complex.exp ((Real.log 2 : ℂ) * Complex.I) ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have h3 : ((Real.log 2 : ℝ) : ℂ) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      push_cast
      rw [hn]
      ring
    have h4 : Real.log 2 = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast h3
    have hl0 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hl1 := Real.log_two_lt_d9
    have hpi := Real.pi_gt_three
    rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
    · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      nlinarith [mul_le_mul_of_nonneg_right hn1 Real.pi_pos.le]
    · rw [hn0, Int.cast_zero, zero_mul] at h4
      linarith
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith [mul_le_mul_of_nonneg_right hn1 Real.pi_pos.le]
  have hm : (B - D) * (Complex.exp ((Real.log 2 : ℂ) * Complex.I) - 1) = 0 := by
    linear_combination h2 - h1
  have hBD : B = D := by
    rcases mul_eq_zero.1 hm with h | h
    · exact sub_eq_zero.1 h
    · exact absurd (sub_eq_zero.1 h) he
  exact ⟨by linear_combination h1 - hBD, hBD⟩
