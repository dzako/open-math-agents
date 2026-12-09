import OMAStatements.S_mo_212623
import Mathlib

/-!
# Proof for MO 212623: Verification of the urn cutting example

Verifies the sums, multiset permutation, urn maximum bounds, memberships, and total cost.
-/

/-- Proof of `OMA.S_mo_212623.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_212623.main := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide, by decide, by decide⟩
  exact Multiset.coe_eq_coe.mpr (by decide)
