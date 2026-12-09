import OMAStatements.S_mo_352708
import Mathlib

/-!
A Riesz measure is regular (RealRMK.regular_rieszMeasure). Conversely a regular μ is the Riesz
measure of its integral functional, and any Λ with rieszMeasure Λ = μ is the integral functional
of rieszMeasure Λ, which gives uniqueness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352708.main := by
  intro X _ _ _ _ _ μ
  constructor
  · intro h
    refine ⟨CompactlySupportedContinuousMap.integralPositiveLinearMap μ,
      RealRMK.rieszMeasure_integralPositiveLinearMap, ?_⟩
    intro Λ hΛ
    subst hΛ
    exact (RealRMK.integralPositiveLinearMap_rieszMeasure Λ).symm
  · rintro ⟨Λ, hΛ, _⟩
    rw [← hΛ]
    infer_instance
