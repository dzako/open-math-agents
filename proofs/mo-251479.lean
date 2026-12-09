import OMAStatements.S_mo_251479
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251479.main := by
  intro n E _ _ T p U V C K hU hV hC hK hTUV hp hT hTC hpd hpK x δ hx hxδ
  have hd : ∀ z ∈ U, DifferentiableAt ℝ (fun z => p (T z)) z :=
    fun z hz => (hpd (T z) (hTUV hz)).comp z (hT z hz)
  have hb : ∀ z ∈ U, ‖fderiv ℝ (fun z => p (T z)) z‖ ≤ K * C := by
    intro z hz
    have e : fderiv ℝ (fun z => p (T z)) z = (fderiv ℝ p (T z)).comp (fderiv ℝ T z) :=
      fderiv_comp z (hpd (T z) (hTUV hz)) (hT z hz)
    rw [e]
    calc ‖(fderiv ℝ p (T z)).comp (fderiv ℝ T z)‖ ≤ ‖fderiv ℝ p (T z)‖ * ‖fderiv ℝ T z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K * C := mul_le_mul (hpK _ (hTUV hz)) (hTC z hz) (norm_nonneg _) hK
  have := hU.norm_image_sub_le_of_norm_fderiv_le hd hb hx hxδ
  simpa using this
