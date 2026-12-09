import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1
import Mathlib

/-! Writing `exp(iθ) = cos θ + i sin θ`, the exponential sum is `C + S i` with `C`, `S` the cosine
and sine sums, so its norm is at most `|C| + |S| ≤ 2N/k` for `N ≥ N₀(k)`. Choosing `k > 2/ε` makes
the normalized sum smaller than `ε`. -/

open Filter in
open scoped Topology in
theorem OMA.solution :
    OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1.H1 := by
  intro hyp h hh h2 h3
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hkε : 2 < (k : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hk
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this] at hkε
    simp at hkε
    linarith
  obtain ⟨N₀, hN₀⟩ := hyp h k hh h2 h3 hk1
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  obtain ⟨hc, hs⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hsum : (∑ m ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))) =
      ((∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) +
        ((∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) *
          Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← Complex.exp_mul_I]
    congr 1
    ring
  rw [dist_zero_right, norm_div, Complex.norm_natCast, hsum, div_lt_iff₀ hNpos]
  set C := ∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)
  set S := ∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)
  have hnorm : ‖(C : ℂ) + (S : ℂ) * Complex.I‖ ≤ |C| + |S| := by
    calc ‖(C : ℂ) + (S : ℂ) * Complex.I‖ ≤ ‖(C : ℂ)‖ + ‖(S : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |C| + |S| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have h4 : (k : ℝ) * (|C| + |S|) < (k : ℝ) * (ε * N) := by
    nlinarith [mul_lt_mul_of_pos_right hkε hNpos]
  have h5 : |C| + |S| < ε * N := lt_of_mul_lt_mul_left h4 hkpos.le
  linarith
