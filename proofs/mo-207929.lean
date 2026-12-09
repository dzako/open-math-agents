import OMAStatements.S_mo_207929
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_207929.main := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [abs_of_neg (by norm_num)]
  norm_num
