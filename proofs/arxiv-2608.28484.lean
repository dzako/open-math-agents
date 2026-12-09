import OMAStatements.S_arxiv_2608_28484
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28484.main := by
  intro ι R _ _ _ E _ w
  classical
  simp only [Matrix.permanent]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact (Fintype.prod_sum (fun j e => w (σ j) j e)).symm
