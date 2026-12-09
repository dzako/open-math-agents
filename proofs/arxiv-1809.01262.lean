import OMAStatements.S_arxiv_1809_01262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01262.main := by
  intro P _ _ _ _ height K A h ν
  have := congrArg (fun f => f ν) h
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, OMA.S_arxiv_1809_01262.layer, Finset.sum_filter] at this
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  split_ifs with hνμ <;> simp [apply_ite (fun f : P →₀ Polynomial ℤ => f ν), Finsupp.single_apply, ← ite_and, and_comm, Finset.sum_ite_eq', hνμ, mul_comm]
  all_goals first | (left; rw [Finset.sum_eq_single ν] <;> simp_all) | (right; rw [Finset.sum_eq_zero]; intro x _; split_ifs with hx <;> [exact absurd (hx.1 ▸ hx.2) hνμ; rfl]) | skip
