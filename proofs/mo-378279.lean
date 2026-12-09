import OMAStatements.S_mo_378279
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_378279.main := by
  intro x hx
  refine ⟨by simp [OMA.S_mo_378279.E], Nat.le_sqrt.mpr (by simpa using hx), fun q => ?_⟩
  unfold OMA.S_mo_378279.E
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro a _
  split_ifs
  · apply Finset.sum_nonneg
    intro b _
    split_ifs
    · positivity
    · exact le_rfl
  · exact le_rfl
