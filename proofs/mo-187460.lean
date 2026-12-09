import OMAStatements.S_mo_187460
import Mathlib

open OMA.S_mo_187460


theorem OMA.solution : type_of% @OMA.S_mo_187460.main := by
  intro L C hL
  refine ⟨by ring, fun h => ?_⟩
  rw [show (∫ x in (0:ℝ)..L, (1:ℝ)^2) = L by simp] at h
  by_contra hc
  push_neg at hc
  nlinarith [mul_lt_mul_of_pos_right hc hL]
