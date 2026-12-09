import OMAStatements.S_mo_452689
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_452689.main := by
  intro H E _ _ _ _ _ _ J hJ
  refine ⟨(ContinuousLinearMap.adjoint J).comp J, -(ContinuousLinearMap.adjoint J),
    by rw [ContinuousLinearMap.coe_comp]; exact hJ.clm_comp _, ?_, ?_, ?_⟩
  · intro φ ψ
    simp only [ContinuousLinearMap.comp_apply]
    exact ContinuousLinearMap.adjoint_inner_left J ψ (J φ)
  · intro e ψ
    simp only [ContinuousLinearMap.neg_apply, inner_neg_left]
    rw [ContinuousLinearMap.adjoint_inner_left]
  · intro h φ hφ
    have : φ = ContinuousLinearMap.adjoint J (J φ - h) := by
      apply ext_inner_right ℝ
      intro ψ
      rw [hφ, ContinuousLinearMap.adjoint_inner_left]
    calc φ = ContinuousLinearMap.adjoint J (J φ - h) := this
      _ = _ := by simp [map_sub, sub_eq_add_neg]
