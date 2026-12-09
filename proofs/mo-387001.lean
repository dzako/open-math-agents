import OMAStatements.S_mo_387001
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_387001.main := by
  have h1 : ∀ a b c : Fin 3 → ℝ,
      (OMA.S_mo_387001.columns a b c).det = -(OMA.S_mo_387001.columns b a c).det := by
    intro a b c
    simp [OMA.S_mo_387001.columns, Matrix.det_fin_three]
    ring
  have h2 : ∀ a c : Fin 3 → ℝ, (OMA.S_mo_387001.columns a a c).det = 0 := by
    intro a c
    simp [OMA.S_mo_387001.columns, Matrix.det_fin_three]
  intro X Y Z
  constructor
  · unfold OMA.S_mo_387001.F
    rw [← MeasureTheory.integral_neg]
    congr 1
    funext p
    exact h1 _ _ _
  · unfold OMA.S_mo_387001.F
    simp only [h2]
    simp
