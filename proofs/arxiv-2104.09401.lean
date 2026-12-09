import OMAStatements.S_arxiv_2104_09401
import Mathlib

namespace OMA.P_arxiv_2104_09401

open MeasureTheory Set

theorem preimage_meas (G : Measure ℝ) (a b x : ℝ) :
    G (Prod.mk x ⁻¹' {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b}) =
      (Ioc a b).indicator (fun x => G (Ioc x b)) x := by
  by_cases hx : x ∈ Ioc a b
  · rw [indicator_of_mem hx]
    congr 1
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hx.1, h.1, h.2⟩⟩
  · rw [indicator_of_notMem hx]
    have he : Prod.mk x ⁻¹' {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} = ∅ := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      simp only [mem_Ioc, not_and, not_le] at hx
      exact lt_asymm (h.2.1.trans_le h.2.2) (hx h.1)
    rw [he, measure_empty]

theorem one (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (a b : ℝ) :
    (∫ x in Ioc a b, G.real (Iic b) - G.real (Iic x) ∂F) =
      (F.prod G).real {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} := by
  have hS : MeasurableSet {z : ℝ × ℝ | a < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ b} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
  have h1 : (∫ x in Ioc a b, G.real (Iic b) - G.real (Iic x) ∂F) =
      ∫ x in Ioc a b, (G (Ioc x b)).toReal ∂F := by
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro x hx
    have hsub : Iic x ⊆ Iic b := Iic_subset_Iic.mpr hx.2
    show G.real (Iic b) - G.real (Iic x) = (G (Ioc x b)).toReal
    rw [← measureReal_sdiff hsub measurableSet_Iic, Iic_sdiff_Iic]
    rfl
  have hmeas : Measurable (fun x : ℝ => G (Ioc x b)) := by
    apply Antitone.measurable
    intro x y hxy
    exact measure_mono (Ioc_subset_Ioc_left hxy)
  rw [h1, integral_toReal hmeas.aemeasurable (Filter.Eventually.of_forall
    (fun x => measure_lt_top G _))]
  rw [measureReal_def, Measure.prod_apply hS, ← lintegral_indicator measurableSet_Ioc]
  congr 1
  apply lintegral_congr
  intro x
  exact (preimage_meas G a b x).symm

theorem solution_main : type_of% @OMA.S_arxiv_2104_09401.main := by
  intro κ F G _ _ a b
  funext i
  exact one (F i) (G i) (a i) (b i)

end OMA.P_arxiv_2104_09401

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_09401.main :=
  OMA.P_arxiv_2104_09401.solution_main
