import OMAStatements.S_mo_370501
import Mathlib

open PowerSeries OMA.S_mo_370501

theorem OMA.solution : type_of% @OMA.S_mo_370501.main := by
  intro γ
  set f := reciprocalExpansion γ with hf
  have hg0 : constantCoeff (1 + (PowerSeries.X : PowerSeries ℝ) ^ 2 * tail γ) = 1 := by simp
  have hf0 : f.constantCoeff = 0 := by simp [hf, reciprocalExpansion]
  have hf1 : f.coeff 1 = 1 := by
    rw [hf, reciprocalExpansion, show (1:ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_inv, hg0, inv_one]
  have hf2 : f.coeff 2 = 0 := by
    rw [hf, reciprocalExpansion, show (2:ℕ) = 1 + 1 from rfl, coeff_succ_X_mul, coeff_inv]
    simp [hg0, coeff_X_pow_mul', Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  have : Invertible (f.coeff 1) := invertibleOfNonzero (by rw [hf1]; norm_num)
  have hinv : ⅟(f.coeff 1) = 1 := by rw [invOf_eq_inv, hf1, inv_one]
  have hrec : ∀ n : ℕ, (substInv f).coeff (n + 2) =
      -PowerSeries.coeff (n + 2) (f.subst
        (∑ i : Fin (n + 2), C ((substInv f).coeff i.val) * PowerSeries.X ^ i.val)) := by
    intro n
    simp only [substInv, coeff_mk]
    rw [show n + 2 = (n + 1) + 1 from rfl, substInvFun, hinv]
    · ring
    · omega
  refine ⟨substInv f, subst_substInv_right f hf0, subst_substInv_left f hf0, ?_, ?_, ?_, hrec⟩
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_substInv]
  · rw [coeff_one_substInv, hinv]
  · rw [hrec 0]
    have h1 : (substInv f).coeff 1 = 1 := by rw [coeff_one_substInv, hinv]
    have h0 : (substInv f).coeff 0 = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_substInv]
    have : (∑ i : Fin (0 + 2), C ((substInv f).coeff i.val) * (PowerSeries.X : PowerSeries ℝ) ^ i.val) = PowerSeries.X := by
      simp [Fin.sum_univ_two, h0, h1]
    rw [this, X_subst, hf2, neg_zero]
