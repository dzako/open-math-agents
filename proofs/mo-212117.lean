import OMAStatements.S_mo_212117
import Mathlib

-- Problem: Writing the quotient of solutions of linear ODEs as the solution of a nonlinear ODE
-- Upstream: formal-conjectures statements/mo-212117.lean:0 (declaration OMA.S_mo_212117.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY hu
  obtain ⟨u, hu⟩ := hu
  have hinv : HasFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ R ↑u⁻¹ ↑u⁻¹) (Y t) :=
    hu ▸ hasFDerivAt_ringInverse u
  have hcomp : HasDerivAt (fun s => Ring.inverse (Y s))
      ((-ContinuousLinearMap.mulLeftRight ℝ R ↑u⁻¹ ↑u⁻¹) (B t * Y t)) t :=
    hinv.comp_hasDerivAt t hY
  have hprod := hX.mul hcomp
  refine hprod.congr_deriv ?_
  rw [← hu, Ring.inverse_unit]
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, mul_neg,
    mul_assoc, Units.mul_inv, mul_one]
  noncomm_ring

