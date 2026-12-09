import OMAStatements.S_mo_475124
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475124.main := by
  intro μ v
  exact ⟨ProbabilityTheory.integral_id_gaussianReal, ProbabilityTheory.variance_id_gaussianReal⟩
