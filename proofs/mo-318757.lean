import OMAStatements.S_mo_318757
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q h0 hL hJ v hv
  by_contra h
  have a := h0 v
  have b := h0 (J v)
  exact hv (hJ v ((hL v).1 (by linarith)) ((hL _).1 (by linarith)))
