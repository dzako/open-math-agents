import OMAStatements.S_arxiv_2306_09230
import Mathlib

open OMA.S_arxiv_2306_09230 Finset

private lemma dimYstar_eq_zero_of_factor_zero (h : ℚ) (k i0 : ℕ)
    (hi0 : 1 ≤ i0) (hik : i0 ≤ k)
    (hz : ((((i0 : ℚ) - 1) * (1 - (-6 / h)) - 4) *
          (((i0 : ℚ) - 2) * (1 - (-6 / h)) - 5) *
          (((i0 : ℚ) - 2) * (1 - (-6 / h)) - 6)) /
          (((i0 : ℚ) * (1 - (-6 / h)) - 1) *
          (((i0 : ℚ) - 1) * (1 - (-6 / h)) - 2)) = 0) :
    dimYstar h k = 0 := by
  unfold dimYstar dimY
  rw [Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hi0, hik⟩) hz, mul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09230.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact dimYstar_eq_zero_of_factor_zero 9 5 5 (by omega) (by omega) (by norm_num)
  · norm_num [dimYstar, dimY, Finset.prod_Icc_succ_top]
  · exact dimYstar_eq_zero_of_factor_zero 18 5 4 (by omega) (by omega) (by norm_num)
  · norm_num [dimYstar, dimY, Finset.prod_Icc_succ_top]
  · norm_num [dimYstar, dimY, Finset.prod_Icc_succ_top]
  · exact dimYstar_eq_zero_of_factor_zero 9 6 5 (by omega) (by omega) (by norm_num)
  · exact dimYstar_eq_zero_of_factor_zero 12 6 6 (by omega) (by omega) (by norm_num)
  · exact dimYstar_eq_zero_of_factor_zero 18 6 4 (by omega) (by omega) (by norm_num)
  · exact dimYstar_eq_zero_of_factor_zero 24 6 6 (by omega) (by omega) (by norm_num)
  · norm_num [dimYstar, dimY, Finset.prod_Icc_succ_top]
  · intro k hk
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact dimYstar_eq_zero_of_factor_zero 9 k 5 (by omega) (by omega) (by norm_num)
    · exact dimYstar_eq_zero_of_factor_zero 12 k 6 (by omega) (by omega) (by norm_num)
    · exact dimYstar_eq_zero_of_factor_zero 18 k 4 (by omega) (by omega) (by norm_num)
    · exact dimYstar_eq_zero_of_factor_zero 24 k 6 (by omega) (by omega) (by norm_num)
    · exact dimYstar_eq_zero_of_factor_zero 30 k 7 (by omega) (by omega) (by norm_num)
  · norm_num [dimYstar, dimY, Finset.prod_Icc_succ_top]
  · norm_num [dimYstar, dimY, Finset.prod_Icc_succ_top]
