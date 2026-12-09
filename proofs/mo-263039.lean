import OMAStatements.S_mo_263039
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263039.main := by
  intro R M _ _ _
  rw [Module.Flat.iff_forall_isTrivialRelation]
  constructor
  · intro H n r T hT
    have h0 : ∑ i, r i • T i = 0 := by
      ext x
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
      exact hT x
    obtain ⟨k, a, U, h1, h2⟩ := H h0
    refine ⟨k, a, U, h2, fun i x => ?_⟩
    rw [h1 i]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  · intro H l f x hx
    have h0 : ∀ y : M, ∑ i, f i • x i y = 0 := by
      intro y
      have := congrArg (fun φ : M →ₗ[R] M => φ y) hx
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply,
        LinearMap.zero_apply] using this
    obtain ⟨k, a, U, h1, h2⟩ := H l f x h0
    refine ⟨k, a, U, fun i => ?_, h1⟩
    ext y
    rw [h2 i y]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
