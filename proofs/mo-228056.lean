import OMAStatements.S_mo_228056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228056.main := by
  intro I a b c
  constructor
  · rintro ⟨x, hx | hx, h⟩
    · left
      intro i
      have := h i
      subst hx
      simpa using this
    · right
      intro i
      have := h i
      subst hx
      simpa using this
  · rintro (h | h)
    · exact ⟨0, Or.inl rfl, fun i => by simp [h i]⟩
    · exact ⟨1, Or.inr rfl, fun i => by simpa using h i⟩
