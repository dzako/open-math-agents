import OMAStatements.S_arxiv_2605_30499
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30499.main := by
  intro Ω _ μ _ V β hβ
  have h := (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hβ 1).abs
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [pow_one, Real.log_exp]
  rw [abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm (-V ω) β]
  ring
