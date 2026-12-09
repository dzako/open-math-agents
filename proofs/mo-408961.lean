import OMAStatements.S_mo_408961
import Mathlib

open OMA.S_mo_408961

theorem OMA.solution : type_of% @OMA.S_mo_408961.main := by
  intro x c a δ A _ _ ha _ _ _ hbound
  refine le_trans hbound ?_
  apply Finset.sum_le_sum
  intro n _
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_max_left _ _) ha.le
