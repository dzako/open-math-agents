import OMAStatements.S_mo_204275
import Mathlib

/-!
With D = 1 + s^2 + t^2 > 0, the sum of squares is (4s^2+4t^2+(1-s^2-t^2)^2)/D^2 = 1,
and 1 + w = 2/D, so u/(1+w) = s and v/(1+w) = t.
-/

theorem OMA.solution : type_of% @OMA.S_mo_204275.main := by
  intro s t
  have hD : (1 + s ^ 2 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : 1 + OMA.S_mo_204275.w s t = 2 / (1 + s ^ 2 + t ^ 2) := by
    unfold OMA.S_mo_204275.w
    rw [eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD]
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_204275.u OMA.S_mo_204275.v OMA.S_mo_204275.w
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div,
      div_eq_one_iff_eq (pow_ne_zero 2 hD)]
    ring
  · rw [h1]
    unfold OMA.S_mo_204275.u
    rw [div_div_div_cancel_right₀ hD]
    ring
  · rw [h1]
    unfold OMA.S_mo_204275.v
    rw [div_div_div_cancel_right₀ hD]
    ring
