import OMAStatements.S_mo_90812
import Mathlib
open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_90812.main := by
  intro A _ _ _ μ _ g hg
  have hm : Measurable (fun x => (g x, x)) := hg.prodMk measurable_id
  set ρ : Measure (ℝ × A) := μ.map (fun x => (g x, x)) with hρ
  have hfst : ρ.fst = μ.map g := by
    rw [hρ]; exact Measure.fst_map_prodMk measurable_id
  refine ⟨ρ.condKernel, inferInstance, ?_, ?_⟩
  · have hS : MeasurableSet {p : ℝ × A | g p.2 ≠ p.1} :=
      (measurableSet_eq_fun (hg.comp measurable_snd) measurable_fst).compl
    have hρS : ρ {p : ℝ × A | g p.2 ≠ p.1} = 0 := by
      rw [hρ, Measure.map_apply hm hS]; simp
    have hint := Measure.lintegral_condKernel_mem (ρ := ρ) hS
    have hmeas : Measurable (fun x => ρ.condKernel x {y | (x, y) ∈ {p : ℝ × A | g p.2 ≠ p.1}}) :=
      Kernel.measurable_kernel_prodMk_left hS
    rw [hρS, lintegral_eq_zero_iff hmeas] at hint
    rw [← hfst]
    filter_upwards [hint] with r hr
    simp only [Pi.zero_apply, Set.mem_setOf_eq] at hr
    have hc : {x | g x = r} = {x | g x ≠ r}ᶜ := by ext; simp
    have hms : MeasurableSet {x | g x ≠ r} := (hg (measurableSet_singleton r)).compl
    rw [hc, prob_compl_eq_one_iff hms]
    exact hr
  · intro f hf ⟨C, hC⟩
    have hint : Integrable (fun p : ℝ × A => f p.2) ρ := by
      refine Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun p => ?_)
      simpa [Real.norm_eq_abs] using hC p.2
    rw [← hfst, Measure.integral_condKernel hint, hρ]
    exact (integral_map hm.aemeasurable (hf.comp measurable_snd).aestronglyMeasurable).symm
