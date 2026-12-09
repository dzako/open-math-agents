import OMAStatements.S_mo_303926
import Mathlib

open OMA.S_mo_303926


theorem OMA.solution : type_of% @OMA.S_mo_303926.main := by
  intro a b t
  have h1 : HasDerivAt (f a b) (fp a b t) t := by
    have := ((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)
    have e : fp a b t = a * -Real.sin t + b * Real.cos t := by simp only [fp]; ring
    rw [e]; exact this
  have h2 : HasDerivAt (fp a b) (-f a b t) t := by
    have := ((Real.hasDerivAt_sin t).const_mul (-a)).add ((Real.hasDerivAt_cos t).const_mul b)
    have e : -f a b t = -a * Real.cos t + b * -Real.sin t := by simp only [f]; ring
    rw [e]; exact this
  refine ⟨h1, h2, ?_⟩
  simp only [f, fp]
  linear_combination (-(a ^ 2 + b ^ 2)) * Real.sin_sq_add_cos_sq t
