import OMAStatements.S_mo_254138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254138.main := by
  intro x n
  have hd : ∀ d : ℝ, 2 * max d 0 = |d| + d := by
    intro d
    rcases le_total 0 d with h | h
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, hd]
    ring
