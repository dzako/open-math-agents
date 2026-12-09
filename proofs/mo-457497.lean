import OMAStatements.S_mo_457497
import Mathlib

-- Problem: Binary codes with upper and lower bound on pairwise distance
-- Upstream: formal-conjectures statements/mo-457497.lean:0 (declaration OMA.S_mo_457497.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  unfold OMA.S_mo_457497.valid OMA.S_mo_457497.distance
  refine ⟨by decide +kernel, ⟨{![false, false], ![true, false]}, by decide +kernel, by decide +kernel⟩⟩

