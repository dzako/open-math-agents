import OMAStatements.S_mo_121440
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_121440.main := by
  have h1 : Module.finrank ℂ ((Fin 2 → ℂ) × (Fin 3 → ℂ)) = 5 := by
    rw [Module.finrank_prod]; simp
  have h2 : Module.finrank ℂ ((Fin 2 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) = 6 := by
    rw [Module.finrank_tensorProduct]; simp
  refine ⟨h1, h2, ?_⟩
  rintro ⟨e⟩
  have := e.finrank_eq
  rw [h1, h2] at this
  omega
