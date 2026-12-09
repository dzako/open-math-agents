import OMAStatements.S_mo_405249
import Mathlib


-- Problem: Method of characteristics and explicit formula for an IBVP for the transport equation
-- Upstream: formal-conjectures statements/mo-405249.lean:0 (declaration OMA.S_mo_405249.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_405249.main := by
  intro c t x
  refine ⟨?_, ?_, by ring, by ring⟩
  · have h : HasDerivAt (fun s : ℝ => x - c * s) (-c) t := by
      simpa using ((hasDerivAt_id' t).const_mul c).const_sub x
    exact (h.pow 2).congr_deriv (by norm_num <;> ring)
  · have h : HasDerivAt (fun y : ℝ => y - c * t) 1 x := (hasDerivAt_id' x).sub_const _
    exact (h.pow 2).congr_deriv (by norm_num <;> ring)

