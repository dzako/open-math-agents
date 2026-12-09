import OMAStatements.S_oeis_a203157
import Mathlib.Tactic.LinearCombination

-- Comparing adjacent elementary symmetric functions avoids factorials.
open OMA.S_oeis_a203157

private lemma twice_tri (k : ℕ) : 2 * tri k = (k : ℤ) * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tri]; push_cast; linear_combination ih

-- P is the full product, and a is the sum of the products omitting one term.
private lemma invariant (n : ℕ) : 2 * (n : ℤ) * (products n).1 = (n + 1 : ℤ) * a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2 * (↑(n + 1) : ℤ) * ((products n).1 * tri (n + 1)) =
      (↑(n + 1) + 1 : ℤ) * (a n * tri (n + 1) + (products n).1)
    have ht := twice_tri (n + 1)
    push_cast at ht ⊢
    apply mul_left_cancel₀ (two_ne_zero (α := ℤ))
    linear_combination ((n : ℤ) + 2)^2 * ih +
      (2 * ((n : ℤ) + 1) * (products n).1 - ((n : ℤ) + 2) * a n) * ht

theorem OMA.solution : type_of% @OMA.S_oeis_a203157.main := by
  rintro (_ | n) hn
  · omega
  rw [Nat.succ_sub_one, show a (n + 1) = a n * tri (n + 1) + (products n).1 from rfl]
  have ht := twice_tri (n + 1)
  push_cast at ht ⊢
  linear_combination -invariant n - (n : ℤ) * a n * ht
-- Shortened from Stefano299, #28304.
