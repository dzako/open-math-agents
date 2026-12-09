import OMAStatements.S_mo_421938
import Mathlib

/-!
At a = 0 the two exponentials coincide since (0 - y)^2 = (0 + y)^2. For x, y > 0,
(x - y)^2 < (x + y)^2, so the first exponential is larger, and the denominator is positive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht k
  simp only [k]
  have h4t : 0 < 4 * t := by positivity
  refine ⟨?_, ?_⟩
  · have e : (0 - y) ^ 2 = (0 + y) ^ 2 := by ring
    simp only [e, sub_self, zero_div]
  · have hlt : -(x + y) ^ 2 / (4 * t) < -(x - y) ^ 2 / (4 * t) := by
      refine div_lt_div_of_pos_right ?_ h4t
      nlinarith [mul_pos hx hy]
    have hnum : 0 < Real.exp (-(x - y) ^ 2 / (4 * t)) - Real.exp (-(x + y) ^ 2 / (4 * t)) :=
      sub_pos.2 (Real.exp_lt_exp.2 hlt)
    have hden : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.2 (by positivity)
    exact div_pos hnum hden
