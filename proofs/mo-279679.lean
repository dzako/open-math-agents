import OMAStatements.S_mo_279679
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_279679.main := by
  intro E _ _ x c g r s hx hxc
  have h1 := real_inner_le_norm x g
  have h2 := real_inner_le_norm (x - c) g
  have h3 : ⟪x - c, g⟫_ℝ = ⟪x, g⟫_ℝ - ⟪c, g⟫_ℝ := inner_sub_left x c g
  have hg := norm_nonneg g
  apply le_min
  · nlinarith [mul_le_mul_of_nonneg_right hx hg]
  · nlinarith [mul_le_mul_of_nonneg_right hxc hg]
