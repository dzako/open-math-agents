import OMAStatements.S_mo_415555
import Mathlib

open MeasureTheory TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_415555.main := by
  intro E _ _ _
  constructor
  · rintro ⟨m, hm⟩
    let _ : MeasurableSpace E := m
    have hprob : IsProbabilityMeasure (Measure.dirac (0 : E)) :=
      Measure.dirac.isProbabilityMeasure
    have hsm : StronglyMeasurable (id : E → E) :=
      (hm E m (Measure.dirac (0 : E)) hprob id).mpr measurable_id
    have hsep : TopologicalSpace.IsSeparable (Set.range (id : E → E)) := hsm.isSeparable_range
    rw [Set.range_id] at hsep
    exact isSeparable_univ_iff.mp hsep
  · intro hsep
    let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
    refine ⟨borel E, fun Ω mΩ P _ X => ?_⟩
    let _ : MeasurableSpace Ω := mΩ
    exact stronglyMeasurable_iff_measurable
