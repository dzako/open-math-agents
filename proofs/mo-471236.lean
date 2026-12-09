import OMAStatements.S_mo_471236
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_471236.main := by
  intro X Y Z _ _ _ _ _ _ _ _ _ ν ρ _ _ F hF g hg hcont hFg μ K
  have hgy : ∀ y, Measurable (fun z => g (y, z)) := fun y => hg.comp measurable_prodMk_left
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((ν.prod ρ).map g).map F = ν
    rw [Measure.map_map hF hg]
    have e : F ∘ g = Prod.fst := funext (fun p => hFg p.1 p.2)
    rw [e, Measure.map_fst_prod, measure_univ, one_smul]
  · intro A hA
    have hK : ∀ y, K y A = ρ (Prod.mk y ⁻¹' (g ⁻¹' A)) := fun y =>
      Measure.map_apply (hgy y) hA
    refine ⟨?_, ?_⟩
    · have e : (fun y => K y A) = fun y => ρ (Prod.mk y ⁻¹' (g ⁻¹' A)) := funext hK
      rw [e]
      exact measurable_measure_prodMk_left (hg hA)
    · show (ν.prod ρ).map g A = _
      rw [Measure.map_apply hg hA, Measure.prod_apply (hg hA)]
      exact lintegral_congr (fun y => (hK y).symm)
  · intro y
    show ρ.map (fun z => g (y, z)) (F ⁻¹' {y}) = 1
    rw [Measure.map_apply (hgy y) (hF (measurableSet_singleton y))]
    have e : (fun z => g (y, z)) ⁻¹' (F ⁻¹' {y}) = Set.univ := by
      ext z
      simp [hFg]
    rw [e, measure_univ]
  · intro f
    have e : (fun y => ∫ x, f x ∂K y) = fun y => ∫ z, f (g (y, z)) ∂ρ :=
      funext (fun y => integral_map (hgy y).aemeasurable
        f.continuous.measurable.aestronglyMeasurable)
    rw [e]
    exact continuous_of_dominated
      (fun y => (f.continuous.measurable.comp (hgy y)).aestronglyMeasurable)
      (fun y => Filter.Eventually.of_forall (fun z => f.norm_coe_le_norm _))
      (integrable_const ‖f‖)
      (Filter.Eventually.of_forall (fun z => f.continuous.comp (hcont z)))
