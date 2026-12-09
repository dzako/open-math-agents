import OMAStatements.S_arxiv_2310_00209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_00209.main := by
  intro pP pM rP rM hd heq hr hf
  have hPM : pP = pM := funext heq
  subst hPM
  have h0 : ∀ x, fderiv ℝ pP x = 0 := by
    intro x
    refine ContinuousLinearMap.ext (fun v => ?_)
    have h := hf x v
    obtain ⟨h1, h2, h3⟩ := hr x
    rw [div_eq_div_iff h1.ne' h2.ne'] at h
    have : fderiv ℝ pP x v * (rM x - rP x) = 0 := by linarith
    rcases mul_eq_zero.mp this with h4 | h4
    · simpa using h4
    · exact absurd (by linarith : rP x = rM x) h3
  refine ⟨h0, pP 0, fun x => ?_⟩
  have := is_const_of_fderiv_eq_zero hd h0 x 0
  exact ⟨this, this⟩
