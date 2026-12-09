import OMAStatements.S_mo_284505
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MeasureTheory.Measure.dirac_apply' _ measurableSet_Icc]
    simp
  · rw [MeasureTheory.Measure.dirac_apply' _ measurableSet_Ioo]
    simp
  · rw [MeasureTheory.integral_dirac]
    simp
  · rw [MeasureTheory.integral_dirac]
    simp
