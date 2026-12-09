import OMAStatements.S_mo_76136
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_76136.main := by
  intro ω
  exact fourierIntegral_gaussian (b := (1 : ℂ)) (by simp) (ω : ℂ)
