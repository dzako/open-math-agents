import OMAStatements.S_mo_455380
import Mathlib

open scoped ContDiff in
open Filter Topology OMA.S_mo_455380 in
theorem OMA.solution : type_of% @OMA.S_mo_455380.main := by
  let φ := expNegInvGlue
  have hφ : ContDiff ℝ ∞ φ := expNegInvGlue.contDiff
  let f : ℝ → ℂ := fun x => ((φ x + φ (-x) : ℝ) : ℂ)
  let g : ℝ → ℂ := fun x => ((φ x - φ (-x) : ℝ) : ℂ)
  have hcd : ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ (fun x => ((u x : ℝ) : ℂ)) :=
    fun u hu => Complex.ofRealCLM.contDiff.comp hu
  refine ⟨f, g, hcd _ (hφ.add (hφ.comp contDiff_neg)), hcd _ (hφ.sub (hφ.comp contDiff_neg)),
    by simp [f, φ, expNegInvGlue.zero], by simp [g, φ, expNegInvGlue.zero], ?_, ?_⟩
  · funext x
    simp only [Function.comp_apply]
    apply Quotient.sound
    rcases le_total 0 x with hx | hx
    · left
      have : φ (-x) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      simp [f, g, this]
    · right
      have : φ x = 0 := expNegInvGlue.zero_of_nonpos hx
      simp [f, g, this]
  · rintro (h | h)
    · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
      have hx := hball (y := -(ε/2)) (by rw [Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith)
      have h0 : φ (-(ε/2)) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      have hp : 0 < φ (ε/2) := expNegInvGlue.pos_of_pos (by linarith)
      simp only [f, g, h0, neg_neg] at hx
      have := congrArg Complex.re hx
      simp at this
      linarith
    · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
      have hx := hball (y := ε/2) (by rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
      have h0 : φ (-(ε/2)) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      have hp : 0 < φ (ε/2) := expNegInvGlue.pos_of_pos (by linarith)
      simp only [f, g, h0] at hx
      have := congrArg Complex.re hx
      simp at this
      linarith
