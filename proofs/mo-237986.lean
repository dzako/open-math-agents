import OMAStatements.S_mo_237986
import Mathlib

/-!
Direct computation: L' = exp(2x), L'' = 2 exp(2x), R' = exp(-2x), R'' = -2 exp(-2x),
obtained from the chain rule for exp; the claims then follow by evaluation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_237986.main := by
  have dL : ∀ x : ℝ, deriv OMA.S_mo_237986.L x = Real.exp (2 * x) := fun x => by
    have h : deriv OMA.S_mo_237986.L x = Real.exp (2 * x) * (2 * 1) / 2 :=
      ((((hasDerivAt_id' x).const_mul 2).exp).div_const 2).deriv
    rw [h]
    ring
  have dR : ∀ x : ℝ, deriv OMA.S_mo_237986.R x = Real.exp (-2 * x) := fun x => by
    have h : deriv OMA.S_mo_237986.R x = 0 - Real.exp (-2 * x) * (-2 * 1) / 2 :=
      ((hasDerivAt_const x (1 : ℝ)).sub
        ((((hasDerivAt_id' x).const_mul (-2)).exp).div_const 2)).deriv
    rw [h]
    ring
  have ddL : ∀ x : ℝ, deriv (deriv OMA.S_mo_237986.L) x = 2 * Real.exp (2 * x) := fun x => by
    rw [funext dL]
    have h : deriv (fun y : ℝ => Real.exp (2 * y)) x = Real.exp (2 * x) * (2 * 1) :=
      (((hasDerivAt_id' x).const_mul 2).exp).deriv
    rw [h]
    ring
  have ddR : ∀ x : ℝ, deriv (deriv OMA.S_mo_237986.R) x = -2 * Real.exp (-2 * x) := fun x => by
    rw [funext dR]
    have h : deriv (fun y : ℝ => Real.exp (-2 * y)) x = Real.exp (-2 * x) * (-2 * 1) :=
      (((hasDerivAt_id' x).const_mul (-2)).exp).deriv
    rw [h]
    ring
  intro x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ddL x]
    unfold OMA.S_mo_237986.L
    ring
  · rw [ddR x]
    unfold OMA.S_mo_237986.R
    ring
  · unfold OMA.S_mo_237986.L OMA.S_mo_237986.R
    norm_num
  · rw [dL, dR]
    norm_num
  · rw [ddL]
    norm_num
  · rw [ddR]
    norm_num
