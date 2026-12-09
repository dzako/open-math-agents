import OMAStatements.S_mo_314180
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314180.main := by
  rintro ⟨f, hf, hfab⟩
  have h0 : f 0 = 1 := by
    have := hfab 1 0 one_ne_zero isCoprime_one_left
    simpa using this
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hf 0 1 one_pos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 / δ + 2 < n := exists_nat_gt _
  have hnpos : (0 : ℝ) < n := by
    have : 0 < 2 / δ := by positivity
    linarith
  have hn2 : (2 : ℝ) < n := by
    have : 0 < 2 / δ := by positivity
    linarith
  have hval := hfab (n : ℤ) 1 (by exact_mod_cast hnpos.ne') isCoprime_one_right
  push_cast at hval
  have hdist : dist (1 / (n : ℝ)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    rw [div_lt_iff₀ hnpos]
    have h1 : 2 / δ * δ = 2 := div_mul_cancel₀ 2 hδ.ne'
    nlinarith
  have hb := hball (1 / (n : ℝ)) hdist
  rw [hval, h0, Real.dist_eq] at hb
  have hs : (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2 + 1 ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have := (abs_lt.1 hb).2
  linarith
