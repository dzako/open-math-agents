import OMAStatements.S_mo_239233
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_239233.main := by
  refine ⟨fun r h => ⟨by linear_combination h/4, by ring⟩, by decide, by decide, by decide⟩
