import OMAStatements.S_mo_162254
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162254.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two, OMA.S_mo_162254.jumpX]
  · intro i
    fin_cases i <;>
      simp [OMA.S_mo_162254.jumpX, OMA.S_mo_162254.jumpK₁, OMA.S_mo_162254.jumpK₂,
        OMA.S_mo_162254.terminalV₁, OMA.S_mo_162254.terminalV₂] <;> norm_num
  · simp [Fin.sum_univ_two, OMA.S_mo_162254.jumpX, OMA.S_mo_162254.jumpK₁,
      OMA.S_mo_162254.terminalV₁] <;> norm_num
  · simp [Fin.sum_univ_two, OMA.S_mo_162254.jumpX, OMA.S_mo_162254.jumpK₂,
      OMA.S_mo_162254.terminalV₂] <;> norm_num
  · intro i
    fin_cases i <;>
      simp [OMA.S_mo_162254.jumpX, OMA.S_mo_162254.jumpK₁, OMA.S_mo_162254.jumpK₂,
        OMA.S_mo_162254.terminalV₁, OMA.S_mo_162254.terminalV₂] <;> norm_num
