import OMAStatements.S_mo_89101
import Mathlib
open OMA.S_mo_89101
theorem OMA.solution : type_of% @OMA.S_mo_89101.main := by
  intro R _ I
  have br (T : Term R) : (boundary T).range = T.cycles := by simp [boundary, Finsupp.range_linearCombination]
  refine ⟨fun n => ?_, Submodule.mkQ_surjective I, by rw [Submodule.ker_mkQ]; exact br (start I), fun n => br _⟩
  cases n with
  | zero => exact inferInstanceAs (Module.Free R R)
  | succ n => exact inferInstanceAs (Module.Free R (_ →₀ R))
