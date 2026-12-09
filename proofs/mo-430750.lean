import OMAStatements.S_mo_430750
import Mathlib

/-!
Part 1: if `dist x y ≤ A * dist (h x) (h y) + B` and `dist (h (f w)) (h (g w)) ≤ C`, then
`dist (f w) (g w) ≤ A * C + B`. Part 2: `f = id` and `g = h = 0` on the reals: all are coarsely
Lipschitz, `h ∘ f = h ∘ g`, but `id` is not close to `0` (test at `|C| + 1`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  refine ⟨?_, ?_⟩
  · intro W X Y _ _ f g h hq hc
    obtain ⟨-, A, B, hA, -, hAB⟩ := hq
    obtain ⟨C, hC⟩ := hc
    refine ⟨A * C + B, fun w => ?_⟩
    have h1 : dist (h (f w)) (h (g w)) ≤ C := hC w
    have h2 := hAB (f w) (g w)
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ A)
    linarith
  · refine ⟨id, fun _ => 0, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨1, 0, le_rfl, le_rfl, fun x y => ?_⟩
      show dist x y ≤ 1 * dist x y + 0
      linarith
    · refine ⟨1, 0, le_rfl, le_rfl, fun x y => ?_⟩
      show dist (0:ℝ) 0 ≤ 1 * dist x y + 0
      rw [dist_self]
      positivity
    · refine ⟨1, 0, le_rfl, le_rfl, fun x y => ?_⟩
      show dist (0:ℝ) 0 ≤ 1 * dist x y + 0
      rw [dist_self]
      positivity
    · exact ⟨0, fun _ => (dist_self (0:ℝ)).le⟩
    · rintro ⟨C, hC⟩
      have h1 : dist (|C| + 1) (0:ℝ) ≤ C := hC (|C| + 1)
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
      linarith [le_abs_self C]
