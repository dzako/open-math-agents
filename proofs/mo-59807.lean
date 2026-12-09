import OMAStatements.S_mo_59807
import Mathlib

/-!
The vector x - (x 1, x 0, x 2) is (x 0 - x 1) times (1, -1, 0). Conversely (t, 0, -t) lies on the
sum-zero plane and is sent to t times (1, -1, 0). Finally (1, -1, 0) has first entry 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_59807.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    refine ⟨x 0 - x 1, ?_⟩
    funext i
    fin_cases i
    · show x 0 - x 1 = (x 0 - x 1) * 1
      ring
    · show x 1 - x 0 = (x 0 - x 1) * (-1)
      ring
    · show x 2 - x 2 = (x 0 - x 1) * 0
      ring
  · intro t
    refine ⟨![t, 0, -t], ?_, ?_⟩
    · show t + 0 + -t = 0
      ring
    · funext i
      fin_cases i
      · show t - 0 = t * 1
        ring
      · show 0 - t = t * (-1)
        ring
      · show -t - -t = t * 0
        ring
  · intro h
    have h0 := congrFun h 0
    exact one_ne_zero h0
