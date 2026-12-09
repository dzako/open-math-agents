import OMAStatements.S_mo_3699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hθ
  constructor
  · rw [le_div_iff₀ hθ]
    have h := Real.cos_le_one (θ - φ)
    rw [Real.cos_sub] at h
    have : (Real.cos φ + Real.sin φ * (Real.sin θ / Real.cos θ)) * Real.cos θ = Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ := by field_simp
    linarith
  · intro hφ
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq φ]
