import OMAStatements.S_mo_437164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437164.main := by
  intro n f
  exact Module.End.exists_isNilpotent_isSemisimple (f := f)
