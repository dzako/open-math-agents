import OMAStatements.S_mo_290828
import Mathlib

open MeasureTheory OMA.S_mo_290828
open scoped Pointwise

lemma lev_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hc : 0 < c) :
    largestEigenvalue (c • A) = c * largestEigenvalue A := by
  unfold largestEigenvalue
  have h : spectrum ℝ (c • A) = c • spectrum ℝ A := by
    have := spectrum.unit_smul_eq_smul (R := ℝ) A (Units.mk0 c hc.ne')
    simpa [Units.smul_def] using this
  rw [h, Real.sSup_smul_of_nonneg hc.le, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_290828.main := by
  intro n p hn μ _ _
  congr 1
  funext s
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [lev_smul _ _ (inv_pos.2 hs), div_eq_inv_mul]
