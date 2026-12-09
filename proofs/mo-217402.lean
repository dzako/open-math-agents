import OMAStatements.S_mo_217402
import Mathlib

/-!
`q * n` is coprime to `f`, and `q * n = m * f`, so `m * f` is coprime to `f`, hence `f` is coprime
to itself, which means `f` is a unit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hq hn hqn
  have h : IsCoprime (q * n) f := hq.mul_left hn
  rw [hqn] at h
  exact isCoprime_self.1 h.of_mul_left_right
