import OMAStatements.S_arxiv_1903_03998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998.main := by
  intro n m R _ ordinary strict e he x q
  unfold OMA.S_arxiv_1903_03998.llt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.filter_insert]
  by_cases hs : ∀ e ∈ strict, c e.1 < c e.2
  · by_cases hc : c e.1 < c e.2
    · have hnot : e ∉ ordinary.filter (fun e => c e.1 < c e.2) :=
        fun h => he (Finset.mem_filter.1 h).1
      have h2 : ∀ e' ∈ insert e strict, c e'.1 < c e'.2 := by
        intro e' h'
        rcases Finset.mem_insert.1 h' with h' | h'
        · subst h'; exact hc
        · exact hs e' h'
      simp only [if_pos hs, if_pos hc, if_pos h2, Finset.card_insert_of_notMem hnot, pow_succ]
      ring
    · have h2 : ¬ ∀ e' ∈ insert e strict, c e'.1 < c e'.2 :=
        fun h => hc (h e (Finset.mem_insert_self _ _))
      simp only [if_pos hs, if_neg hc, if_neg h2, mul_zero, add_zero]
  · have h2 : ¬ ∀ e' ∈ insert e strict, c e'.1 < c e'.2 :=
      fun h => hs (fun e' h' => h e' (Finset.mem_insert_of_mem h'))
    simp only [if_neg hs, if_neg h2, mul_zero, add_zero]
