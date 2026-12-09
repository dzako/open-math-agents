import OMAStatements.S_mo_202096
import Mathlib

-- Problem: Smallest Singular Value of a Random Matrix with Dependent Entries
-- Upstream: formal-conjectures statements/mo-202096.lean:0 (declaration OMA.S_mo_202096.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨?_, fun i => by simp [OMA.S_mo_202096.matrix]⟩
    rw [Matrix.det_fin_three]
    simp only [OMA.S_mo_202096.matrix]
    revert s
    decide +kernel
  · unfold OMA.S_mo_202096.matrix
    decide +kernel
  · unfold OMA.S_mo_202096.matrix
    decide +kernel
  · decide +kernel

