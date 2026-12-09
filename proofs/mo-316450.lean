import OMAStatements.S_mo_316450
import Mathlib

/-!
The count is a finite check over the four sign pairs. For the inequality, if c > log 2 then
exp(-c) < exp(-log 2) = 1/2, contradicting 1 ≤ 2 exp(-c).
-/

theorem OMA.solution : type_of% @OMA.S_mo_316450.main := by
  refine ⟨by decide, fun c h => ?_⟩
  by_contra hc
  have h1 : Real.exp (-c) < Real.exp (-Real.log 2) :=
    Real.exp_lt_exp.mpr (by linarith [not_le.1 hc])
  rw [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)] at h1
  linarith
