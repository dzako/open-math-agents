import OMAStatements.S_mo_324961
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324961.main) := by
  intro h
  obtain ⟨s, rfl, hs⟩ := h 0 1 1 (fun a => by
    simp [OMA.S_mo_324961.comp, OMA.S_mo_324961.scale, OMA.S_mo_324961.scalar, mul_comm])
  have := hs (0, 1)
  simp [OMA.S_mo_324961.comp, OMA.S_mo_324961.scale, OMA.S_mo_324961.scalar] at this
