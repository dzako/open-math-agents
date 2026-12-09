import OMAStatements.S_mo_207060
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q _ h1 h2
  have h : crossProduct ω (p - q) = 0 := by
    rw [map_sub]; have := congrArg₂ (· - ·) h1 h2; simpa using this
  exact ⟨h, fun hl => (crossProduct_ne_zero_iff_linearIndependent.mpr hl) h⟩
