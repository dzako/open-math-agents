import OMAStatements.S_arxiv_2109_03613
import Mathlib

open OMA.S_arxiv_2109_03613

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_03613.main := by
  intro A hA a b u z ha hb hA' hB'
  unfold materialDeriv at hA' hB' ⊢
  have ha1 := ha.hasFDerivAt.add_const (1 : ℝ)
  have hb1 := hb.hasFDerivAt.add_const (1 : ℝ)
  have H := ((((ha1.mul ha1).const_mul A).add ((hb1.mul hb1).const_mul (1 / 2 : ℝ))).sub_const
    (3 / 2 : ℝ)).sub (ha.hasFDerivAt.const_mul (3 : ℝ))
  have H' := H.congr_of_eventuallyEq (f₁ := densityCorrection A a b)
    (Filter.Eventually.of_forall fun y => by
      simp only [densityCorrection, effectivePressure, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
      ring)
  rw [H'.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp only [densityCorrection, effectivePressure]
  have hDa : (fderiv ℝ a z) (1, u z) = -(spatialDiv u z + a z * spatialDiv u z) := by linarith
  have hDb : (fderiv ℝ b z) (1, u z) = -(spatialDiv u z + b z * spatialDiv u z) := by linarith
  rw [hDa, hDb]
  ring
