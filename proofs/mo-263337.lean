import OMAStatements.S_mo_263337
import Mathlib

open scoped ComplexOrder InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_263337.main := by
  intro X _ _ _ H K _ _ _ _ _ _ _ _ _ _ T _ _ _ _ _
  let e : (H ⧸ LinearMap.ker T) ≃ₗ[C(X, ℂ)] LinearMap.range T := LinearMap.quotKerEquivRange T
  let n : NormedAddCommGroup (H ⧸ LinearMap.ker T) :=
    NormedAddCommGroup.induced (H ⧸ LinearMap.ker T) (LinearMap.range T)
      e.toLinearMap.toAddMonoidHom e.injective
  refine ⟨e, n, ?_⟩
  let := n
  let : Module ℂ (H ⧸ LinearMap.ker T) := Module.compHom _ (algebraMap ℂ C(X, ℂ))
  have hnorm : ∀ q : H ⧸ LinearMap.ker T, ‖q‖ = ‖e q‖ := fun q => rfl
  have hsmulc : ∀ (z : ℂ) (q : H ⧸ LinearMap.ker T), e (z • q) = z • e q := by
    intro z q
    show e ((algebraMap ℂ C(X, ℂ) z) • q) = z • e q
    rw [map_smul, algebraMap_smul]
  let I : CStarModule C(X, ℂ) (H ⧸ LinearMap.ker T) :=
    { inner := fun q q' => ⟪e q, e q'⟫_C(X, ℂ)
      inner_add_right := by
        intro x y z
        simp only [map_add, CStarModule.inner_add_right]
      inner_self_nonneg := by
        intro x
        exact CStarModule.inner_self_nonneg
      inner_self := by
        intro x
        rw [CStarModule.inner_self]
        exact e.map_eq_zero_iff
      inner_op_smul_right := by
        intro a x y
        simp only [map_smul, CStarModule.inner_op_smul_right]
      inner_smul_right_complex := by
        intro z x y
        simp only [hsmulc, CStarModule.inner_smul_right_complex]
      star_inner := by
        intro x y
        exact CStarModule.star_inner _ _
      norm_eq_sqrt_norm_inner_self := by
        intro x
        rw [hnorm]
        exact CStarModule.norm_eq_sqrt_norm_inner_self _ }
  have hiso : @Isometry _ _ n.toPseudoMetricSpace.toPseudoEMetricSpace _ e := by
    refine @Isometry.of_dist_eq _ _ n.toPseudoMetricSpace _ _ (fun x y => ?_)
    rw [dist_eq_norm, ← map_sub, @dist_eq_norm _ n.toSeminormedAddCommGroup x y]
    rfl
  refine ⟨I, fun x => ?_, fun x y => rfl, hiso, ?_⟩
  · simp [e, LinearMap.quotKerEquivRange_apply_mk]
  · let ei : (H ⧸ LinearMap.ker T) ≃ᵢ LinearMap.range T :=
      { toEquiv := e.toEquiv, isometry_toFun := hiso }
    exact ei.completeSpace_iff.2 inferInstance
