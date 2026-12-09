import OMAStatements.S_mo_1265
import Mathlib

/-!
For k ≥ 1, (2k+1)^2 < 2k(2k+3) < (2k+2)^2, so 2k(2k+3) lies strictly between two consecutive
squares and is not a square.
-/

theorem OMA.solution : type_of% @OMA.S_mo_1265.main := by
  intro k hk ⟨m, hm⟩
  have h1 : 2 * k + 1 < m := by
    by_contra h
    rw [not_lt] at h
    have := Nat.pow_le_pow_left h 2
    nlinarith
  have h2 : m < 2 * k + 2 := by
    by_contra h
    rw [not_lt] at h
    have := Nat.pow_le_pow_left h 2
    nlinarith
  omega
