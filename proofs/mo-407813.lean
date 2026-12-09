import OMAStatements.S_mo_407813
import Mathlib


-- Problem: Explicit solution for a simple SDE?
-- Upstream: formal-conjectures statements/mo-407813.lean:0 (declaration OMA.S_mo_407813.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  intro x
  have hc : ∀ y, Real.cosh y ≠ 0 := fun y => (Real.cosh_pos y).ne'
  have hT : Real.tanh = Real.sinh / Real.cosh := funext fun y => Real.tanh_eq_sinh_div_cosh y
  have hd : ∀ y, HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y := by
    intro y
    have h := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) (hc y)
    rw [← hT] at h
    refine h.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp <;> ring
  refine ⟨hd x, ?_⟩
  have h2 : HasDerivAt (fun y => 1 - Real.tanh y ^ 2)
      (-((2:ℕ) * Real.tanh x ^ (2 - 1) * (1 - Real.tanh x ^ 2))) x :=
    ((hd x).pow 2).const_sub 1
  refine h2.congr_deriv ?_
  norm_num <;> ring

