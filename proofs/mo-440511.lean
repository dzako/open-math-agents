import OMAStatements.S_mo_440511
import Mathlib

/-!
Rewrite Lipschitz continuity with `lipschitzWith_iff_dist_le_mul` and `Real.dist_eq`;
the two pointwise forms correspond via `y = x + h`, i.e. `h = y - x`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := by
  intro K f
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro H x h
    have e := H (x + h) x
    rw [Real.dist_eq, Real.dist_eq] at e
    have e2 : x + h - x = h := by ring
    rw [e2] at e
    exact e
  · intro H x y
    have e := H y (x - y)
    have e2 : y + (x - y) = x := by ring
    rw [e2] at e
    rw [Real.dist_eq, Real.dist_eq]
    exact e
