import OMAStatements.S_mo_413968
import Mathlib

/-!
ψ is a constant multiple of φ, hence differentiable. For the identity, the norm of the constant
is exp(-c/2), and exp c * exp(-c/2)^2 = exp 0 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ hφ ψ
  refine ⟨(differentiable_const _).mul hφ, fun z => ?_⟩
  show Real.exp c * ‖(Real.exp (-c / 2) : ℂ) * φ z‖ ^ 2 = ‖φ z‖ ^ 2
  have hk : Real.exp c * Real.exp (-c / 2) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show c + (-c / 2 + -c / 2) = 0 by ring, Real.exp_zero]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← mul_assoc, hk,
    one_mul]
