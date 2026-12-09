import OMAStatements.S_mo_19719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_19719.main := by
  intro C _ _ _
  exact ⟨(CategoryTheory.coyoneda (C := CategoryTheory.CommMon C)).toEssImage.asEquivalence⟩
