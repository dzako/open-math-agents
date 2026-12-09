import OMAStatements.S_mo_300704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, by simp, fun a b h => ?_⟩
  · have h2 := congrArg Prod.snd h
    simp only at h2
    exact h2.symm
  · subst h
    simp
  · exact congrArg Prod.fst h
