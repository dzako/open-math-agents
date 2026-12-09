import OMAStatements.S_mo_316415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316415.main := by
  intro a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ x₂ x₃ y₂ y₃ hdet h1 h2 h3 h4 h5
  have h : (a₁₂ * a₂₃ * a₃₁ - a₁₃ * a₂₁ * a₃₂) * x₂ = 0 := by
    linear_combination (a₂₃ * a₃₁) * h1 - (a₁₃ * a₃₂) * h2 - (a₁₃ * a₂₃) * h3
  have hx : x₂ = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' hdet
    · exact h'
  exact ⟨hx, fun hh => hh.1 hx⟩
