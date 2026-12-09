import OMAStatements.S_mo_197878
import Mathlib

/-!
Part 1: the center y = max r (min x (L - r)) lies in [r, L - r], so its r-ball is inside
[0, L], and |x - y| <= r. Part 2: y - r lies in the ball, hence in [0, L], so r <= y = dist 0 y.
-/

theorem OMA.solution : type_of% @OMA.S_mo_197878.main := by
  intro L r hr hL
  constructor
  · intro x hx
    have hm1 : min x (L - r) ≤ x := min_le_left x (L - r)
    have hm2 : min x (L - r) ≤ L - r := min_le_right x (L - r)
    have hm3 : x - min x (L - r) ≤ r := by
      rcases min_cases x (L - r) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [hx.2]
    have hy1 : r ≤ max r (min x (L - r)) := le_max_left _ _
    have hy2 : min x (L - r) ≤ max r (min x (L - r)) := le_max_right _ _
    have hy3 : max r (min x (L - r)) ≤ L - r := max_le (by linarith) hm2
    have hy4 : max r (min x (L - r)) ≤ x + r := max_le (by linarith [hx.1]) (by linarith)
    refine ⟨max r (min x (L - r)), ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [Real.closedBall_eq_Icc]
      exact Set.Icc_subset_Icc (by linarith) (by linarith)
    · rw [Real.dist_eq, abs_le]
      constructor <;> linarith
  · intro y hy hsub
    have hmem : y - r ∈ Set.Icc (0 : ℝ) L := by
      apply hsub
      rw [Real.closedBall_eq_Icc]
      constructor <;> linarith
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hy.1]
    linarith [hmem.1]
