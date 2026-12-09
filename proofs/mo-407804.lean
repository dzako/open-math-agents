import OMAStatements.S_mo_407804
import Mathlib

open MeasureTheory SchwartzMap

theorem OMA.solution : type_of% @OMA.S_mo_407804.main := by
  intro Ω H _ μ _ _ _ d j Φ f hf hΦ
  have key : ∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
      (j (∫ ω, f ω ∂μ)) φ = ∫ ω, Φ ω φ ∂μ := by
    intro φ
    let L : H →L[ℂ] ℂ := (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp j
    have h1 : L (∫ ω, f ω ∂μ) = ∫ ω, L (f ω) ∂μ := (L.integral_comp_comm hf).symm
    have h2 : ∫ ω, L (f ω) ∂μ = ∫ ω, Φ ω φ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hΦ] with ω hω
      simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply,
        PointwiseConvergenceCLM.evalCLM_apply, hω] <;> rfl
    have h3 : L (∫ ω, f ω ∂μ) = (j (∫ ω, f ω ∂μ)) φ := by
      simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply,
        PointwiseConvergenceCLM.evalCLM_apply] <;> rfl
    rw [← h3, h1, h2]
  refine ⟨j (∫ ω, f ω ∂μ), key, ?_⟩
  intro T hT
  refine DFunLike.ext _ _ (fun φ => ?_)
  rw [hT φ, key φ]
