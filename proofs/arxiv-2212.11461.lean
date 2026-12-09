import OMAStatements.S_arxiv_2212_11461
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_11461.main := by
  intro d _
  set n := d - 3
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ ^ n) = 0 := by
    have := integral_sin_pow_mul_cos_pow_odd (a := 0) (b := Real.pi) n 0
    simp only [mul_zero, zero_add, pow_one, pow_zero, mul_one, Real.sin_zero, Real.sin_pi,
      intervalIntegral.integral_same] at this
    rw [← this]
    congr 1
    ext θ
    ring
  refine ⟨h1, ?_⟩
  have hc1 : IntervalIntegrable (fun θ : ℝ => Real.cos θ * Real.sin θ ^ n) MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ => Real.cos θ * Real.sin θ ^ n).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun θ : ℝ => Real.sin θ ^ n) MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ => Real.sin θ ^ n).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun θ : ℝ => Real.sin θ ^ (n + 2)) MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous fun θ : ℝ => Real.sin θ ^ (n + 2)).intervalIntegrable _ _
  have e : (fun θ : ℝ => Real.cos θ * Real.sin θ ^ n * (1 - Real.cos θ)) =
      fun θ => Real.cos θ * Real.sin θ ^ n - (Real.sin θ ^ n - Real.sin θ ^ (n + 2)) := by
    ext θ
    have := Real.sin_sq_add_cos_sq θ
    have h : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
    calc Real.cos θ * Real.sin θ ^ n * (1 - Real.cos θ)
        = Real.cos θ * Real.sin θ ^ n - Real.cos θ ^ 2 * Real.sin θ ^ n := by ring
      _ = _ := by rw [h]; ring
  rw [e, intervalIntegral.integral_sub hc1 (hc2.sub hc3), h1,
    intervalIntegral.integral_sub hc2 hc3, integral_sin_pow]
  simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_zero,
    zero_div, zero_add]
  have hp := integral_sin_pow_pos (n := n)
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have : (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ n) -
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ n =
      (∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ n) / ((n : ℝ) + 2) := by
    field_simp; ring
  rw [this]
  have := div_pos hp hn
  linarith
