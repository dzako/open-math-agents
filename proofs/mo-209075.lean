import OMAStatements.S_mo_209075
import Mathlib

/-!
Differentiate m term by term; its derivative (cos t + sin t - exp (-t)) / 2 equals
sin t - m t. The function q is 2π-periodic, q 0 = -1/2 and q π = 1/2, and
m t - q t = exp (-t) / 2 tends to 0.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_209075.main := by
  intro m q
  refine ⟨fun t => ?_, ?_, ?_, ?_, ?_⟩
  · have h := (((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).add
      ((hasDerivAt_id' t).neg.exp)).div_const 2
    exact h.congr_deriv (by simp only [m, Pi.neg_apply]; ring)
  · show (Real.sin 0 - Real.cos 0 + Real.exp (-0)) / 2 = 0
    simp
  · intro t
    show (Real.sin (t + 2 * Real.pi) - Real.cos (t + 2 * Real.pi)) / 2 =
      (Real.sin t - Real.cos t) / 2
    rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
  · show (Real.sin 0 - Real.cos 0) / 2 ≠ (Real.sin Real.pi - Real.cos Real.pi) / 2
    rw [Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi]
    norm_num
  · have e : (fun t => m t - q t) = fun t => Real.exp (-t) / 2 := by
      funext t
      simp only [m, q]
      ring
    rw [e]
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.div_const 2
    rw [zero_div] at h
    exact h
