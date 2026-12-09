import OMAStatements.S_mo_228478
import Mathlib

open OMA.S_mo_228478 in
theorem OMA.solution : type_of% @OMA.S_mo_228478.main := by
  have hf : ⌊(1 / 2 : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_iff]; norm_num
  have hr : round (1 / 2 : ℝ) = 1 := by
    rw [round_eq, Int.floor_eq_iff]; norm_num
  have hn1 : nrm ((1 : ℝ), (0 : ℝ)) = 1 := by
    simp [nrm, dot]
  have hn2 : nrm ((1 / 2 : ℝ), (3 / 4 : ℝ)) ≤ 1 := by
    unfold nrm dot
    rw [Real.sqrt_le_one]
    norm_num
  have hmax : max (nrm ((1 : ℝ), (0 : ℝ))) (nrm ((1 / 2 : ℝ), (3 / 4 : ℝ))) = 1 := by
    rw [hn1]; exact max_eq_left hn2
  have key : ∀ u : ℝ × ℝ, u = ((3 / 4 : ℝ), (3 / 8 : ℝ)) ∨ u = (-(3 / 4 : ℝ), -(3 / 8 : ℝ)) →
      1 / 2 * Real.sqrt 2 * 1 < nrm u := by
    intro u hu
    have hd : dot u u = 45 / 64 := by
      rcases hu with rfl | rfl <;> simp [dot] <;> norm_num
    unfold nrm
    rw [hd, mul_one]
    apply Real.lt_sqrt_of_sq_lt
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨((1 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (3 / 4 : ℝ)), ((3 / 4 : ℝ), (3 / 8 : ℝ)),
    1 / 2, 1 / 2, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · simp [dot] <;> norm_num [abs_of_pos]
    · simp [dot] <;> norm_num
  · ext <;> simp <;> norm_num
  · rw [hmax, hf]
    apply key
    right
    ext <;> simp <;> norm_num
  · rw [hmax, hr]
    apply key
    left
    ext <;> simp <;> norm_num
