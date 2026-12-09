import OMAStatements.S_mo_328600
import Mathlib

/-!
The determinant of the diagonal matrix diag(x, x) is x * x = x ^ 2, which is
nonzero when x is. The equivalence follows from mul_eq_zero in the field ℂ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    ring
  · intro hx
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
    exact mul_ne_zero hx hx
  · constructor
    · rintro ⟨h1, h2⟩
      rcases mul_eq_zero.1 h1 with h | h
      · exact Or.inl h
      rcases mul_eq_zero.1 h2 with h' | h'
      · exact Or.inl h'
      exact Or.inr ⟨h, h'⟩
    · rintro (rfl | ⟨rfl, rfl⟩) <;> simp
