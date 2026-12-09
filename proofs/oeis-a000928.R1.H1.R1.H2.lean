import OMAReductions.R_oeis_a000928_R1_H1_R1
import Mathlib

/-! `π(x) = count Prime (x + 1)`, which is the size of the prime filter of `range (x + 1)`. -/

theorem OMA.solution : OMA.R_oeis_a000928_R1_H1_R1.H2 := by
  intro x
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
