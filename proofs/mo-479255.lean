import OMAStatements.S_mo_479255
import Mathlib

open OMA.S_mo_479255 in
theorem OMA.solution : type_of% @OMA.S_mo_479255.main := by
  refine ⟨1, fun _ => 1, ∅, one_pos, fun _ => one_pos, ⟨⟨0, 0⟩, by simp⟩, ?_⟩
  rintro ⟨E, h1, -, -, -, h5⟩
  rw [Finset.eq_empty_of_forall_notMem fun e he => (h1 e he).ne (Subsingleton.elim _ _)] at h5
  simpa using congrArg (⟨0, 0⟩ ∈ ·) h5
