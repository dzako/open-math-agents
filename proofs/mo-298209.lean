import OMAStatements.S_mo_298209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab F
  have e : F (w*a+(1-w)*b) - (w*F a + (1-w)*F b) = w*(1-w)*(a-b)^2/2 := by
    simp only [F]; ring
  refine ⟨e, ?_⟩
  rw [e]
  have h1 : 0 < (a-b)^2 := by
    have : a - b ≠ 0 := sub_ne_zero.mpr hab
    positivity
  have h2 : 0 < 1 - w := by linarith
  positivity
