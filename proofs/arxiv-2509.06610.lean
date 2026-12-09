import OMAStatements.S_arxiv_2509_06610
import Mathlib

namespace OMA.P_arxiv_2509_06610

open scoped BigOperators

lemma term_eq (e : ℝ) (he : 0 < e) : (1 / e - 1) ^ 2 * e = (1 / e - 1) - 1 + e := by
  field_simp
  ring

lemma term_sq (e : ℝ) (he : 0 < e) : (1 / e - 1) + (e - 1) = (e - 1) ^ 2 / e := by
  field_simp
  ring

lemma sum_pos (ev : Fin 3 → ℝ) (hpos : ∀ i, 0 < ev i) (hs : (∑ i, ev i) = 3)
    (hne : ∃ i, ev i ≠ 1) : 0 < ∑ i, (1 / ev i - 1) := by
  have h1 : (∑ i, (1 / ev i - 1)) = ∑ i, (ev i - 1) ^ 2 / ev i := by
    have h2 : (∑ i, (ev i - 1)) = 0 := by
      rw [Finset.sum_sub_distrib, hs]
      simp
    have h3 : (∑ i, (ev i - 1) ^ 2 / ev i) = ∑ i, ((1 / ev i - 1) + (ev i - 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [term_sq (ev i) (hpos i)]
    rw [h3, Finset.sum_add_distrib, h2, add_zero]
  rw [h1]
  obtain ⟨j, hj⟩ := hne
  apply Finset.sum_pos'
  · intro i _
    exact div_nonneg (sq_nonneg _) (le_of_lt (hpos i))
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    apply div_pos _ (hpos j)
    have : ev j - 1 ≠ 0 := sub_ne_zero.mpr hj
    positivity

theorem solution_main : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ hpos hs hne hp hμ hτ
  have hS := sum_pos ev hpos hs hne
  have hT : (∑ i, (1 / ev i - 1) ^ 2 * ev i) = ∑ i, (1 / ev i - 1) := by
    have h4 : (∑ i, (1 / ev i - 1) ^ 2 * ev i) = ∑ i, ((1 / ev i - 1) + (ev i - 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [term_eq (ev i) (hpos i)]
      ring
    have h2 : (∑ i, (ev i - 1)) = 0 := by
      rw [Finset.sum_sub_distrib, hs]
      simp
    rw [h4, Finset.sum_add_distrib, h2, add_zero]
  rw [hT]
  set S := ∑ i, (1 / ev i - 1) with hSdef
  have hSne : S ≠ 0 := ne_of_gt hS
  constructor
  · intro h
    have h5 : p / (2 * μ) = 1 / τ := by
      have := mul_right_cancel₀ hSne (by linarith [h] : p / (2 * μ) * S = 1 / τ * S)
      exact this
    field_simp at h5
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp

end OMA.P_arxiv_2509_06610

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main :=
  OMA.P_arxiv_2509_06610.solution_main
