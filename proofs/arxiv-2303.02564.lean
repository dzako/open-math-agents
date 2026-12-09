import OMAStatements.S_arxiv_2303_02564
import Mathlib

namespace OMA.P_arxiv_2303_02564

open OMA.S_arxiv_2303_02564

theorem solution_main : type_of% @OMA.S_arxiv_2303_02564.main := by
  intro β α hβ hα
  obtain ⟨ha0, _⟩ := hα
  have hgpos : 0 < grading := by unfold grading; norm_num
  refine ⟨grading / β * (3 : ℝ) ^ α / α, by positivity, ?_⟩
  intro N ε hN _ hε hεN _ _
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNinv : (N : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN4
  have h1e : 0 < 1 - ε := by linarith
  have hapos : 0 < ε + 2 * (1 - ε) / N := add_pos hε (div_pos (by linarith) hNpos)
  have h1 : xLayer ε β (1 / 2) - xLayer ε β (1 / 2 - (N : ℝ)⁻¹)
      = grading * ε / β * Real.log ((ε + 2 * (1 - ε) / N) / ε) := by
    unfold xLayer
    have e1 : 1 - 2 * (1 - ε) * (1 / 2 : ℝ) = ε := by ring
    have e2 : 1 - 2 * (1 - ε) * (1 / 2 - (N : ℝ)⁻¹) = ε + 2 * (1 - ε) / N := by
      field_simp
      ring
    rw [e1, e2, Real.log_div hapos.ne' hε.ne']
    ring
  have h2 : ε + 2 * (1 - ε) / N ≤ 3 / N := by
    have : 2 * (1 - ε) / N ≤ 2 / N := div_le_div_of_nonneg_right (by linarith) hNpos.le
    have e : (3 : ℝ) / N = (N : ℝ)⁻¹ + 2 / N := by ring
    linarith
  have h3 : (ε + 2 * (1 - ε) / N) / ε ≤ (3 / N) / ε :=
    div_le_div_of_nonneg_right h2 hε.le
  have hX : 0 ≤ (3 / (N : ℝ)) / ε := by positivity
  have h4 : Real.log ((ε + 2 * (1 - ε) / N) / ε) ≤ ((3 / (N : ℝ)) / ε) ^ α / α :=
    (Real.log_le_log (div_pos hapos hε) h3).trans (Real.log_le_rpow_div hX ha0)
  have h5 : ((3 / (N : ℝ)) / ε) ^ α = (3 : ℝ) ^ α / ((N : ℝ) ^ α * ε ^ α) := by
    rw [Real.div_rpow (by positivity) hε.le, Real.div_rpow (by norm_num) hNpos.le]
    rw [div_div]
  have h6 : ε ^ (1 - α) = ε / ε ^ α := by
    rw [Real.rpow_sub hε, Real.rpow_one]
  have h7 : (N : ℝ) ^ (-α) = ((N : ℝ) ^ α)⁻¹ := Real.rpow_neg hNpos.le α
  have hNa : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos α
  have hea : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
  rw [h1]
  calc grading * ε / β * Real.log ((ε + 2 * (1 - ε) / N) / ε)
      ≤ grading * ε / β * (((3 / (N : ℝ)) / ε) ^ α / α) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = grading / β * (3 : ℝ) ^ α / α * ε ^ (1 - α) * (N : ℝ) ^ (-α) := by
        rw [h5, h6, h7]
        field_simp

end OMA.P_arxiv_2303_02564

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_02564.main :=
  OMA.P_arxiv_2303_02564.solution_main
