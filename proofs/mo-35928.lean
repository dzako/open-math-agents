import OMAStatements.S_mo_35928
import Mathlib

/-!
Positivity is clear. Cross-multiplying, the inequality is 4xy <= (x+y)^2, i.e. (x-y)^2 >= 0,
and equality holds exactly when (x-y)^2 = 0, i.e. x = y.
-/

theorem OMA.solution : type_of% @OMA.S_mo_35928.main := by
  intro x y hx hy
  have hxy : 0 < x + y := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hxy (by norm_num)]
    nlinarith [sq_nonneg (x - y)]
  · rw [div_eq_div_iff hxy.ne' (by norm_num)]
    constructor
    · intro h
      have h2 : (x - y) ^ 2 = 0 := by nlinarith
      exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
    · rintro rfl
      ring
