import OMAStatements.S_mo_407264
import Mathlib
open OMA.S_mo_407264 in
theorem OMA.solution : type_of% @OMA.S_mo_407264.main := by
  intro h l
  have key : ∀ (l : ℝ) (z : ℂ), objective h (-l) z = objective h l (-z) := by
    intro l z
    unfold objective
    push_cast
    ring_nf
  ext y
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨-z, (key l z).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨-z, ?_⟩
    rw [key, neg_neg]
