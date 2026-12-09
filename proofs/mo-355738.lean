import OMAStatements.S_mo_355738
import Mathlib

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355738.main) := by
  intro h
  have hconv : ConvexOn ℝ Set.univ (fun p : ℝ × ℝ => p.1 + |p.2|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have h1 : |a * x.2 + b * y.2| ≤ a * |x.2| + b * |y.2| := by
      calc |a * x.2 + b * y.2| ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
        _ = a * |x.2| + b * |y.2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith
  have hsub : ∀ p : ℝ × ℝ, ∃ a b : ℝ, ∀ q : ℝ × ℝ,
      (p.1 + |p.2|) + a * (q.1 - p.1) + b * (q.2 - p.2) ≤ q.1 + |q.2| := by
    intro p
    rcases le_or_gt 0 p.2 with hp | hp
    · refine ⟨1, 1, fun q => ?_⟩
      rw [abs_of_nonneg hp]
      have := le_abs_self q.2
      linarith
    · refine ⟨1, -1, fun q => ?_⟩
      rw [abs_of_neg hp]
      have := neg_le_abs q.2
      linarith
  have hder : HasDerivAt (fun x : ℝ => (fun p : ℝ × ℝ => p.1 + |p.2|) (x, 0)) 1 0 := by
    simp only [abs_zero, add_zero]
    exact hasDerivAt_id 0
  have huniq : ∀ y : ℝ, ∃! x : ℝ, (fun p : ℝ × ℝ => p.1 + |p.2|) (x, y) = 0 := by
    intro y
    refine ⟨-|y|, by simp, fun x hx => ?_⟩
    simp only at hx
    linarith
  obtain ⟨g, hg, hor⟩ := h (fun p => p.1 + |p.2|) hconv hsub (by simp) hder huniq
  have hg' : ∀ᶠ y in nhds (0:ℝ), g y = -|y| := by
    filter_upwards [hg] with y hy
    linarith
  have hg0 : g 0 = 0 := by simpa using hg'.self_of_nhds
  rcases hor with hd | ⟨s, hs⟩
  · have h2 : DifferentiableAt ℝ (fun y : ℝ => -|y|) 0 := hd.congr_of_eventuallyEq
      (by filter_upwards [hg'] with y hy; exact hy.symm)
    apply not_differentiableAt_abs_zero
    have := h2.neg
    simpa using this
  · have h3 : ∀ᶠ y in nhds (0:ℝ), s * y ≤ -|y| := by
      filter_upwards [hs, hg'] with y hy1 hy2
      rw [hg0, hy2] at hy1
      linarith
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h3
    have e1 := hball (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    have e2 := hball (y := -(ε / 2)) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith)
    rw [abs_of_pos (by linarith)] at e1
    rw [abs_neg, abs_of_pos (by linarith)] at e2
    nlinarith
