import OMAStatements.S_mo_134131
import Mathlib

open OMA.S_mo_134131

theorem OMA.solution : type_of% @OMA.S_mo_134131.main := by
  intro x y hxy hx
  refine ⟨y / (1 + x), ?_, ?_⟩
  · have h1x : 1 + x ≠ 0 := fun h => hx (by linarith)
    have hden : 1 + (y / (1 + x)) ^ 2 ≠ 0 := by positivity
    field_simp [h1x, hden]
    linear_combination (x + 1) * hxy
  · have h1x : 1 + x ≠ 0 := fun h => hx (by linarith)
    have hden : 1 + (y / (1 + x)) ^ 2 ≠ 0 := by positivity
    field_simp [h1x, hden]
    linear_combination y * hxy
