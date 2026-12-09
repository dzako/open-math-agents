import OMAStatements.S_mo_371999
import Mathlib

/-!
The first derivative of a cos t + b sin t is -a sin t + b cos t and the second one is
-a cos t - b sin t, so the sum vanishes. The initial values follow from cos 0 = 1, sin 0 = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371999.main := by
  intro a b
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a * Real.cos t + b * Real.sin t)
      (a * -Real.sin t + b * Real.cos t) t := fun t =>
    ((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)
  have hd : deriv (fun t : ℝ => a * Real.cos t + b * Real.sin t) =
      fun t => a * -Real.sin t + b * Real.cos t := funext fun t => (h1 t).deriv
  have h2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a * -Real.sin t + b * Real.cos t)
      (a * -Real.cos t + b * -Real.sin t) t := fun t =>
    (((Real.hasDerivAt_sin t).neg).const_mul a).add ((Real.hasDerivAt_cos t).const_mul b)
  refine ⟨fun t => ?_, by simp, ?_⟩
  · rw [hd, (h2 t).deriv]
    ring
  · rw [hd]
    simp
