import OMAStatements.S_mo_262642
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262642.main := by
  intro Obj Arr dom cod identity hdom hcod A B
  constructor
  · rintro rfl
    rfl
  · intro h
    have h2 := congrArg dom h
    rwa [hdom, hdom] at h2
