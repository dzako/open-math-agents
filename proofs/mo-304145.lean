import OMAStatements.S_mo_304145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304145.main := by
  intro s _ _
  have h0 : ∀ c s x : ℝ, OMA.S_mo_304145.fracConst c s x = 0 := by
    intro c s x
    unfold OMA.S_mo_304145.fracConst
    have h : (fun y : ℝ => (2 * c - c - c) / |y| ^ (1 + 2 * s)) = fun _ => 0 := by
      funext y
      rw [show 2 * c - c - c = 0 by ring, zero_div]
    rw [h, MeasureTheory.integral_zero]
  have hne : ∀ c : ℝ, c ≠ 0 →
      ¬ MeasureTheory.MemLp (fun _ : ℝ => c) 2 MeasureTheory.volume := by
    intro c hc hmem
    rw [MeasureTheory.memLp_const_iff (by norm_num) (by norm_num)] at hmem
    rcases hmem with h | h
    · exact hc h
    · rw [Real.volume_univ] at h
      exact lt_irrefl _ h
  refine ⟨hne 1 one_ne_zero, hne 2 two_ne_zero, ?_, ?_, ?_⟩
  · simp [h0]
  · simp [h0]
  · simp [h0]
