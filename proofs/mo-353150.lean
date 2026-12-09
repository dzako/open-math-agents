import OMAStatements.S_mo_353150
import Mathlib

theorem OMA.mo_353150_r1 : OMA.S_mo_353150.tableaux [3] OMA.S_mo_353150.row = 1 := by decide +kernel
theorem OMA.mo_353150_r2 : OMA.S_mo_353150.tableaux [1, 2] OMA.S_mo_353150.row = 1 := by decide +kernel
theorem OMA.mo_353150_r3 : OMA.S_mo_353150.tableaux [1, 1, 1] OMA.S_mo_353150.row = 1 := by
  decide +kernel
theorem OMA.mo_353150_h1 : OMA.S_mo_353150.tableaux [3] OMA.S_mo_353150.hook = 1 := by decide +kernel
theorem OMA.mo_353150_h2 : OMA.S_mo_353150.tableaux [1, 2] OMA.S_mo_353150.hook = 2 := by
  decide +kernel
theorem OMA.mo_353150_h3 : OMA.S_mo_353150.tableaux [1, 1, 1] OMA.S_mo_353150.hook = 2 := by
  decide +kernel
theorem OMA.mo_353150_c1 : OMA.S_mo_353150.tableaux [3] OMA.S_mo_353150.column = 1 := by
  decide +kernel
theorem OMA.mo_353150_c2 : OMA.S_mo_353150.tableaux [1, 2] OMA.S_mo_353150.column = 1 := by
  decide +kernel
theorem OMA.mo_353150_c3 : OMA.S_mo_353150.tableaux [1, 1, 1] OMA.S_mo_353150.column = 1 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_353150.main := by
  intro x y z
  simp only [OMA.S_mo_353150.expand, OMA.S_mo_353150.schur3, OMA.S_mo_353150.schur21,
    OMA.mo_353150_r1, OMA.mo_353150_r2, OMA.mo_353150_r3, OMA.mo_353150_h1, OMA.mo_353150_h2,
    OMA.mo_353150_h3, OMA.mo_353150_c1, OMA.mo_353150_c2, OMA.mo_353150_c3]
  push_cast
  refine ⟨by ring, by ring, by ring⟩
