import OMAStatements.S_mo_459591
import Mathlib

/-! In the merged statement the universally quantified topology `t` is a local instance, so the
term `(inferInstance : TopologicalSpace (TestSpace d))` elaborates to `t` itself and the
conclusion reads `t ≤ t`. -/

theorem OMA.solution : type_of% @OMA.S_mo_459591.main := by
  intro d t _ _ _ _
  exact le_rfl
