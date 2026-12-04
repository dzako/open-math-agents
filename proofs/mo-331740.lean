import OMAStatements.S_mo_331740
import Mathlib

open OMA.S_mo_331740

theorem OMA.solution : type_of% @OMA.S_mo_331740.main := by
  intro a b
  rw [← Int.isCoprime_iff_gcd_eq_one]
  constructor
  · rintro ⟨x, y, h⟩; exact ⟨x, y, by linarith [mul_comm a x, mul_comm b y]⟩
  · rintro ⟨x, y, h⟩; exact ⟨x, y, by linarith [mul_comm a x, mul_comm b y]⟩
