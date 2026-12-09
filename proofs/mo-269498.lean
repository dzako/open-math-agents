import OMAStatements.S_mo_269498
import Mathlib

/-!
The identity matrix has determinant 1 and trace equal to the size 2, and the identity
element of any monoid has order 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_269498.main := by
  refine ⟨Matrix.det_one, by simp, fun _ => orderOf_one⟩
