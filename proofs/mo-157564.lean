import OMAStatements.S_mo_157564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_157564.main := by
  intro a σ h
  have ha : Summable a := h.of_norm
  exact ⟨(σ.summable_iff (f := a)).mpr ha, σ.tsum_eq a⟩
