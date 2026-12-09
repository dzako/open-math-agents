import OMAStatements.S_mo_234932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234932.main := by
  intro E ι _ _ T S c v
  have h : ∑ i ∈ S, c i • T (v i) = (T : E →L[ℝ] E) (∑ i ∈ S, c i • v i) := by
    simp [map_sum, map_smul]
  rw [h]
  refine ⟨?_, ContinuousLinearMap.le_opNorm _ _⟩
  have h2 : ∑ i ∈ S, c i • v i = (T.symm : E →L[ℝ] E) ((T : E →L[ℝ] E) (∑ i ∈ S, c i • v i)) := by
    simp
  conv_lhs => rw [h2]
  exact ContinuousLinearMap.le_opNorm _ _
