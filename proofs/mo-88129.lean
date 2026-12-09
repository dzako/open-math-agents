import OMAStatements.S_mo_88129
import Mathlib

open MeasureTheory Topology Filter in
theorem OMA.solution : type_of% @OMA.S_mo_88129.main := by
  intro E _ _ _ _
  letI : MeasurableSpace (OnePoint E) := borel _
  haveI : BorelSpace (OnePoint E) := ⟨rfl⟩
  refine ⟨?_, ?_⟩
  · intro μ
    constructor
    · intro hμ f _
      rw [continuous_iff_continuousAt]
      intro x₀
      exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hμ.tendsto x₀) f
    · intro h
      rw [continuous_iff_continuousAt]
      intro x₀
      refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr (fun f => ?_)
      have hc := h (f - BoundedContinuousFunction.const (OnePoint E) (f OnePoint.infty))
        (by simp)
      have key : ∀ x, ∫ y, f y ∂(μ x : Measure (OnePoint E)) =
          ∫ y, (f - BoundedContinuousFunction.const (OnePoint E) (f OnePoint.infty)) y
            ∂(μ x : Measure (OnePoint E)) + f OnePoint.infty := by
        intro x
        have e : (fun y => f y) = fun y =>
            (f - BoundedContinuousFunction.const (OnePoint E) (f OnePoint.infty)) y +
              f OnePoint.infty := by
          funext y; simp
        rw [e, integral_add (BoundedContinuousFunction.integrable _ _) (integrable_const _)]
        simp
      have hcont : Continuous (fun x => ∫ y, f y ∂(μ x : Measure (OnePoint E))) := by
        rw [funext key]
        exact hc.add continuous_const
      exact hcont.continuousAt
  · intro Ω _ P _ X hX hXc f _
    exact continuous_of_dominated (F := fun (p : NNReal × E) ω => f (X p.1 p.2 ω))
      (bound := fun _ => ‖f‖)
      (fun p => (f.continuous.measurable.comp (hX p.1 p.2)).aestronglyMeasurable)
      (fun p => Eventually.of_forall (fun ω => f.norm_coe_le_norm _))
      (integrable_const _)
      (hXc.mono (fun ω hω => f.continuous.comp hω))
