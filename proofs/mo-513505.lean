import OMAStatements.S_mo_513505
import Mathlib

/-!
Take x in the ball of parameter s, y in the ball of parameter t and weights u, v. With w = u s + v t
(in [a, b]), split u x + v y - C w as u (x - C s) + v (y - C t) plus u C s + v C t - C w; the
triangle inequality and the hypothesis bound its norm by u r s + v r t + (r w - u r s - v r t) = r w.
-/

theorem OMA.solution : type_of% @OMA.S_mo_513505.main := by
  intro a b C r h x hx y hy u v hu hv huv
  obtain ⟨s, hs, hxs⟩ := hx
  obtain ⟨t, ht, hyt⟩ := hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hxs hyt
  have hw : u * s + v * t ∈ Set.Icc a b := by
    constructor
    · linarith [mul_le_mul_of_nonneg_left hs.1 hu, mul_le_mul_of_nonneg_left ht.1 hv,
        show u * a + v * a = a by rw [← add_mul, huv, one_mul]]
    · linarith [mul_le_mul_of_nonneg_left hs.2 hu, mul_le_mul_of_nonneg_left ht.2 hv,
        show u * b + v * b = b by rw [← add_mul, huv, one_mul]]
  refine ⟨u * s + v * t, hw, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have key : u • x + v • y - C (u * s + v * t) =
      (u • (x - C s) + v • (y - C t)) + (u • C s + v • C t - C (u * s + v * t)) := by
    simp only [smul_sub]
    abel
  rw [key]
  calc ‖(u • (x - C s) + v • (y - C t)) + (u • C s + v • C t - C (u * s + v * t))‖
      ≤ ‖u • (x - C s) + v • (y - C t)‖ + ‖u • C s + v • C t - C (u * s + v * t)‖ :=
        norm_add_le _ _
    _ ≤ (‖u • (x - C s)‖ + ‖v • (y - C t)‖) + ‖u • C s + v • C t - C (u * s + v * t)‖ := by
        gcongr
        exact norm_add_le _ _
    _ = u * ‖x - C s‖ + v * ‖y - C t‖ + ‖u • C s + v • C t - C (u * s + v * t)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    _ ≤ r (u * s + v * t) := by
        linarith [h s hs t ht u v hu hv huv, mul_le_mul_of_nonneg_left hxs hu,
          mul_le_mul_of_nonneg_left hyt hv]
