import OMAStatements.S_mo_406386
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_406386.main := by
  intro R _ n m f
  constructor
  · intro h i
    have := h ∅ {i}
    simpa [OMA.S_mo_406386.koszulEntry, Ideal.Quotient.eq_zero_iff_mem] using this
  · intro h t s
    rw [Ideal.Quotient.eq_zero_iff_mem]
    unfold OMA.S_mo_406386.koszulEntry
    apply Ideal.sum_mem
    intro i _
    split_ifs
    · exact Ideal.mul_mem_left _ _ (h i)
    · exact m.zero_mem
