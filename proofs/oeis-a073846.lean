import OMAStatements.S_oeis_a073846
import Mathlib

/-!
Both claims are obtained by unfolding the definition of `a`. The number `2 * n` is even, so the
second branch applies with `2 * n / 2 = n`. For `n > 0` the number `2 * n - 1` is odd, so the first
branch applies with `(2 * n - 1 + 1) / 2 = n`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a073846.main := by
  intro n hn
  constructor
  · unfold OMA.S_oeis_a073846.a
    rw [if_neg (by omega)]
    congr 1
    omega
  · unfold OMA.S_oeis_a073846.a
    rw [if_pos (by omega)]
    congr 1
    omega
