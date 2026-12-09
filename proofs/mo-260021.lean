import OMAStatements.S_mo_260021
import Mathlib

open OMA.S_mo_260021


theorem OMA.solution : type_of% @OMA.S_mo_260021.main := by
  intro g a r hg
  have h : ∀ x : ℝ, Real.exp (-g*x^2 + 2*a*x) = Real.exp (a^2/g) * Real.exp (-g*(x-a/g)^2) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul]
