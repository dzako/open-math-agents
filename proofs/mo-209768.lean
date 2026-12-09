import OMAStatements.S_mo_209768
import Mathlib

/-!
The derivative of t ↦ a t + b is the constant a, so the second derivative is 0 and the
curvature vanishes. The arc-length integrand is the constant √(1 + a²) > 0, so the integral
from 0 to x equals x √(1 + a²), which hits each s at exactly one x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hd : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
    funext t
    have h1 := ((hasDerivAt_id t).const_mul a).add_const b
    rw [mul_one] at h1
    exact h1.deriv
  refine ⟨fun x => ?_, fun s => ?_⟩
  · simp [hd]
  · simp only [hd, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hp : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
    refine ⟨s / Real.sqrt (1 + a ^ 2), div_mul_cancel₀ s hp.ne', fun y hy => ?_⟩
    rw [eq_div_iff hp.ne']
    exact hy
