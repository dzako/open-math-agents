import OMAStatements.S_mo_190770
import Mathlib

-- Problem: The cohomology of an $S_{3}$ cover of an elliptic curve ramified in one point
-- Upstream: formal-conjectures statements/mo-190770.lean:0 (declaration OMA.S_mo_190770.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  have h3 : ∀ g h : Equiv.Perm (Fin 3), (g * h * g⁻¹ * h⁻¹) ^ 3 = 1 := by decide +kernel
  refine ⟨fun g h hc => ?_, ?_⟩
  · have := orderOf_dvd_of_pow_eq_one (h3 g h)
    rw [hc] at this
    omega
  · decide +kernel

