import OMAStatements.S_mo_202001
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_202001.main := by
  intro M _ vol h f K p hh hf hp hK hint
  set ν := vol.withDensity h with hν
  have hac : ν ≪ vol := withDensity_absolutelyContinuous vol h
  have hfν : AEStronglyMeasurable f ν := hf.mono_ac hac
  have hp0 : (0 : ℝ) < p := by linarith
  have hle := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := ν) one_pos hp hfν
  have huniv : ν Set.univ ≤ 1 := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hint
  have hexp : (0 : ℝ) ≤ 1 / 1 - 1 / p := by
    rw [div_one, sub_nonneg, div_le_one hp0]; exact hp
  have hpow : ν Set.univ ^ (1 / 1 - 1 / p) ≤ 1 := ENNReal.rpow_le_one huniv hexp
  have h1 : eLpNorm' f 1 ν = ∫⁻ y, h y * ‖f y‖ₑ ∂vol := by
    simp only [eLpNorm', ENNReal.rpow_one, div_one]
    rw [hν, lintegral_withDensity_eq_lintegral_mul₀ hh.aemeasurable hf.enorm]
    rfl
  have h2 : eLpNorm' f p ν ≤ K ^ (1 / p) * eLpNorm' f p vol := by
    simp only [eLpNorm']
    rw [hν, lintegral_withDensity_eq_lintegral_mul₀ hh.aemeasurable (hf.enorm.pow_const p)]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    rw [← lintegral_const_mul'' _ (hf.enorm.pow_const p)]
    apply lintegral_mono
    intro y
    exact mul_le_mul_left (hK y) _
  calc (∫⁻ y, h y * ‖f y‖ₑ ∂vol) = eLpNorm' f 1 ν := h1.symm
    _ ≤ eLpNorm' f p ν * ν Set.univ ^ (1 / 1 - 1 / p) := hle
    _ ≤ eLpNorm' f p ν * 1 := by gcongr
    _ = eLpNorm' f p ν := mul_one _
    _ ≤ K ^ (1 / p) * eLpNorm' f p vol := h2
