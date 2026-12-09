import OMAStatements.S_mo_348003
import Mathlib

/-!
The radicand at 0 is 1, so the expression is (-1 - 1)/8 = -1/4. Every term of
the series contains the factor 0^(n+1) = 0, so the series is the zero series.
-/

theorem OMA.solution : type_of% @OMA.S_mo_348003.main := by
  refine ⟨?_, fun m => ?_⟩
  · norm_num
  · simp
