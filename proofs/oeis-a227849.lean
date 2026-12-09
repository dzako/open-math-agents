import OMAStatements.S_oeis_a227849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a227849.main := by
  intro n
  unfold OMA.S_oeis_a227849.a
  generalize (((3 * n ^ 2) / 14 : ℕ) : ℤ) = x
  generalize (((3 * n ^ 2 + 7) / 14 : ℕ) : ℤ) = y
  split_ifs with h <;> omega
