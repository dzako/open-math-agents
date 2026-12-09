import OMAStatements.S_oeis_a178841
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a178841.main := by
  intro n h1 h2
  interval_cases n <;> decide
