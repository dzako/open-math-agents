import OMAStatements.S_arxiv_2302_02839
import Mathlib

namespace OMA.P_arxiv_2302_02839

open OMA.S_arxiv_2302_02839

theorem solution_main : type_of% @OMA.S_arxiv_2302_02839.main := by
  intro σ α hσ hα hD y
  have hσp : 0 < σ := lt_of_lt_of_le one_pos hσ
  set D := α + (1 - α) * σ ^ 2 with hDdef
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  set s := adjustedSD σ α with hsdef
  have hs : s = σ / Real.sqrt D := rfl
  have hspos : 0 < s := by rw [hs]; positivity
  have hcoe : ((Real.toNNReal (s ^ 2) : NNReal) : ℝ) = s ^ 2 :=
    Real.coe_toNNReal _ (sq_nonneg s)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsqrt : Real.sqrt (2 * Real.pi * s ^ 2) = Real.sqrt (2 * Real.pi) * s := by
    rw [Real.sqrt_mul hpi.le, Real.sqrt_sq hspos.le]
  have hpow : σ ^ α * (1 / σ) ^ α = 1 := by
    rw [← Real.mul_rpow hσp.le (by positivity), mul_one_div_cancel hσp.ne', Real.one_rpow]
  have hratio : densityRatio σ y ^ α =
      (1 / σ) ^ α * Real.exp (α * ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2)) := by
    unfold densityRatio
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm _ α]
  have hexp : α * ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2) + (-(y - 0) ^ 2 / (2 * 1)) =
      -(y - 0) ^ 2 / (2 * s ^ 2) := by
    rw [hs, div_pow, hsq]
    have hDne : D ≠ 0 := hD.ne'
    have hσne : σ ≠ 0 := hσp.ne'
    rw [hDdef]
    field_simp
    ring
  simp only [ProbabilityTheory.gaussianPDFReal, hcoe, NNReal.coe_one, mul_one, hsqrt]
  rw [hratio]
  have hsp2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  calc σ ^ α / s * ((1 / σ) ^ α * Real.exp (α * ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2))) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - 0) ^ 2 / 2))
      = (σ ^ α * (1 / σ) ^ α) / s * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (α * ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2) + (-(y - 0) ^ 2 / (2 * 1))) := by
        rw [Real.exp_add, mul_one]; ring
    _ = (Real.sqrt (2 * Real.pi) * s)⁻¹ * Real.exp (-(y - 0) ^ 2 / (2 * s ^ 2)) := by
        rw [hpow, hexp, mul_inv]; field_simp

end OMA.P_arxiv_2302_02839

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_02839.main :=
  OMA.P_arxiv_2302_02839.solution_main
