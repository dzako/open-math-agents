import OMAStatements.S_mo_336187
import Mathlib

/-!
Forward direction: symmetry on the basis pair (e0, e1) gives M 0 1 = M 1 0, invariance on
(e0, e1, e0) gives M 1 0 = - M 0 1, so both vanish, and invariance on (e0, e1, e1) gives
M 1 1 = 0. Backward direction: then B u v = u 0 * M 0 0 * v 0, which is symmetric, and both
sides of the invariance identity vanish since the bracket has first coordinate 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_336187.main := by
  intro M B bracket
  constructor
  · rintro ⟨hs, hi⟩
    have k1 : (1:ℂ) * M 0 0 * 0 + 1 * M 0 1 * 1 + 0 * M 1 0 * 0 + 0 * M 1 1 * 1
        = 0 * M 0 0 * 1 + 0 * M 0 1 * 0 + 1 * M 1 0 * 1 + 1 * M 1 1 * 0 := hs ![1, 0] ![0, 1]
    have k2 : (0:ℂ) * M 0 0 * 1 + 0 * M 0 1 * 0 + (1 * 1 - 0 * 0) * M 1 0 * 1
          + (1 * 1 - 0 * 0) * M 1 1 * 0
        = 1 * M 0 0 * 0 + 1 * M 0 1 * (0 * 0 - 1 * 1) + 0 * M 1 0 * 0
          + 0 * M 1 1 * (0 * 0 - 1 * 1) := hi ![1, 0] ![0, 1] ![1, 0]
    have k3 : (0:ℂ) * M 0 0 * 0 + 0 * M 0 1 * 1 + (1 * 1 - 0 * 0) * M 1 0 * 0
          + (1 * 1 - 0 * 0) * M 1 1 * 1
        = 1 * M 0 0 * 0 + 1 * M 0 1 * (0 * 1 - 1 * 0) + 0 * M 1 0 * 0
          + 0 * M 1 1 * (0 * 1 - 1 * 0) := hi ![1, 0] ![0, 1] ![0, 1]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (k1 + k2) / 2
    · linear_combination (k2 - k1) / 2
    · linear_combination k3
  · rintro ⟨h01, h10, h11⟩
    refine ⟨fun u v => ?_, fun u v w => ?_⟩
    · show u 0 * M 0 0 * v 0 + u 0 * M 0 1 * v 1 + u 1 * M 1 0 * v 0 + u 1 * M 1 1 * v 1
        = v 0 * M 0 0 * u 0 + v 0 * M 0 1 * u 1 + v 1 * M 1 0 * u 0 + v 1 * M 1 1 * u 1
      rw [h01, h10, h11]
      ring
    · show (0:ℂ) * M 0 0 * w 0 + 0 * M 0 1 * w 1 + (u 0 * v 1 - u 1 * v 0) * M 1 0 * w 0
          + (u 0 * v 1 - u 1 * v 0) * M 1 1 * w 1
        = u 0 * M 0 0 * 0 + u 0 * M 0 1 * (v 0 * w 1 - v 1 * w 0) + u 1 * M 1 0 * 0
          + u 1 * M 1 1 * (v 0 * w 1 - v 1 * w 0)
      rw [h01, h10, h11]
      ring
