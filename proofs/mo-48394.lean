import OMAStatements.S_mo_48394
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_48394.main := by
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have key (x y : ℝ) : (1 + √5) / 2 * ((3 + √5) / 2 * (x ^ 2 + y ^ 2) - ((x + y) ^ 2 + y ^ 2)) =
      ((1 + √5) / 2 * x - y) ^ 2 := by linear_combination y ^ 2 / 4 * hs
  refine ⟨fun x y => by nlinarith [key x y, sq_nonneg ((1 + √5) / 2 * x - y), Real.sqrt_nonneg 5],
    ⟨1, (1 + √5) / 2, by positivity, by linear_combination -(1 + √5) / 8 * hs⟩, fun a b h => ?_⟩
  have e := pow_eq_zero_iff two_ne_zero |>.1 ((key a b).symm.trans (by rw [h, sub_self, mul_zero]))
  rcases eq_or_ne a 0 with rfl | ha
  · simp at e; exact ⟨rfl, by exact_mod_cast e⟩
  · exact (Real.goldenRatio_irrational.mul_intCast ha |>.ne_int b (sub_eq_zero.1 e)).elim
