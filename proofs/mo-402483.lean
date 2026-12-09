import OMAStatements.S_mo_402483
import Mathlib

/-!
The first derivative comes from the rule for the inverse, the second from the quotient rule applied
to `-g / f^2`, and the equivalence holds because `f x ^ 3 > 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_402483.main := by
  intro f g x b hfx hf hg
  have hf0 : f x ≠ 0 := hfx.ne'
  refine ⟨hf.fun_inv hf0, ?_, ?_⟩
  · have h2 := hg.fun_neg.fun_div (hf.fun_pow 2) (pow_ne_zero 2 hf0)
    refine h2.congr_deriv ?_
    rw [show (2:ℕ) - 1 = 1 from rfl, pow_one,
      div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hf0)) (pow_ne_zero 3 hf0)]
    push_cast
    ring
  · rw [le_div_iff₀ (pow_pos hfx 3), zero_mul, sub_nonneg]
