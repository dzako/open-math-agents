import OMAStatements.S_mo_437250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437250.main := by
  intro K _ q n m b₁ b₂ w₁ w₂ hb h1 h2
  apply mul_left_cancel₀ hb
  linear_combination w₂ ^ (q ^ m) * h1 - w₂ ^ (q ^ n) * h2
