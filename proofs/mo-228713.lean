import OMAStatements.S_mo_228713
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228713.main := by
  intro f h x hx
  have h1 : f 2 = f 1 := h 1
  have h2 : f 4 = f 2 := h 2
  have h4 : f 3 = f 4 := h 4
  fin_cases x
  · exact absurd rfl hx
  · rfl
  · exact h1
  · exact h4.trans (h2.trans h1)
  · exact h2.trans h1
