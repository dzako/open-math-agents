import OMAStatements.S_arxiv_2406_18855
import Mathlib

namespace OMA.P_arxiv_2406_18855

open OMA.S_arxiv_2406_18855

theorem solution_main : type_of% @OMA.S_arxiv_2406_18855.main := by
  intro n c a ρ
  have key : ∀ σ : Equiv.Perm (Fin n), ∏ i : Fin n, ρ (grid i) (grid (σ i)) =
      Real.exp (-(∑ i : Fin n, c (grid i) (grid (σ i))) - 2 * ∑ i : Fin n, a (grid i)) := by
    intro σ
    simp only [ρ]
    rw [← Real.exp_sum]
    congr 1
    have h : ∑ i : Fin n, a (grid (σ i)) = ∑ i : Fin n, a (grid i) :=
      Equiv.sum_comp σ (fun i => a (grid i))
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h]
    ring
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl (fun σ _ => key σ)]
  · unfold partition
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Real.exp_add]
    congr 1
    ring

end OMA.P_arxiv_2406_18855

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_18855.main :=
  OMA.P_arxiv_2406_18855.solution_main
