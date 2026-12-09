import OMAStatements.S_mo_224130
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_224130.main := by
  intro μ _ _
  set F : ℝ → ℝ := fun x => cdf μ x with hFdef
  have hmono : Monotone F := monotone_cdf μ
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [hmono.continuousAt_iff_leftLim_eq_rightLim]
    have h1 : (cdf μ).measure {a} = 0 := by rw [measure_cdf]; exact measure_singleton a
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h1
    have h2 : Function.leftLim F a ≤ F a := hmono.leftLim_le (le_refl a)
    have h3 : Function.rightLim F a = F a := (cdf μ).rightLim_eq a
    rw [h3]
    have : Function.leftLim F a = Function.leftLim (cdf μ) a := rfl
    linarith
  set Q : ℝ → ℝ := fun u => if u ∈ Ioo (0 : ℝ) 1 then sInf {x | u ≤ F x} else 0 with hQdef
  have hQ : ∀ u ∈ Ioo (0 : ℝ) 1, F (Q u) = u ∧ ∀ x, Q u ≤ x ↔ u ≤ F x := by
    intro u hu
    have hQu : Q u = sInf {x | u ≤ F x} := by simp only [hQdef, if_pos hu]
    obtain ⟨x0, hx0⟩ : ∃ x0, u ≤ F x0 := by
      have := (tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu.2)
      obtain ⟨x, hx⟩ := this.exists
      exact ⟨x, hx.le⟩
    obtain ⟨b, hb⟩ : ∃ b, F b < u := by
      have := (tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu.1)
      obtain ⟨x, hx⟩ := this.exists
      exact ⟨x, hx⟩
    have hbdd : BddBelow {x | u ≤ F x} := by
      refine ⟨b, fun x hx => ?_⟩
      by_contra h
      push_neg at h
      have := hmono h.le
      simp only [mem_setOf_eq] at hx
      linarith
    have hgal : ∀ x, Q u ≤ x ↔ u ≤ F x := by
      intro x
      constructor
      · intro hx
        have hclosed : IsClosed {x | u ≤ F x} := isClosed_le continuous_const hFc
        have hmem := hclosed.csInf_mem ⟨x0, hx0⟩ hbdd
        rw [← hQu] at hmem
        exact le_trans hmem (hmono hx)
      · intro hx
        rw [hQu]
        exact csInf_le hbdd hx
    refine ⟨?_, hgal⟩
    have hbx : b ≤ x0 := by
      by_contra h
      push_neg at h
      have := hmono h.le
      linarith
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc hbx hFc.continuousOn ⟨hb.le, hx0⟩
    have h1 : Q u ≤ c := (hgal c).2 hc.ge
    have h2 : u ≤ F (Q u) := (hgal (Q u)).1 le_rfl
    have h3 := hmono h1
    linarith
  have hFm : Measurable F := hFc.measurable
  have hQm : Measurable Q := by
    refine measurable_of_Iic fun a => ?_
    have : Q ⁻¹' Iic a = (Ioo (0 : ℝ) 1 ∩ Iic (F a)) ∪ ((Ioo (0 : ℝ) 1)ᶜ ∩ {_u | (0 : ℝ) ≤ a}) := by
      ext u
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, hu, true_and, mem_compl_iff,
          not_true_eq_false, false_and, or_false]
        exact (hQ u hu).2 a
      · have hQ0 : Q u = 0 := if_neg hu
        simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, hu, false_and, mem_compl_iff,
          not_false_eq_true, true_and, false_or, mem_setOf_eq, hQ0]
    rw [this]
    exact (measurableSet_Ioo.inter measurableSet_Iic).union
      (measurableSet_Ioo.compl.inter (MeasurableSet.const _))
  have hν : volume.restrict (Icc (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hFQ : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), F (Q u) = u :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => (hQ u hu).1
  have hmapQ : (volume.restrict (Ioo (0 : ℝ) 1)).map Q = μ := by
    refine Measure.ext_of_Iic _ _ fun a => ?_
    rw [Measure.map_apply hQm measurableSet_Iic, Measure.restrict_apply (hQm measurableSet_Iic),
      ← ofReal_cdf]
    have hpre : Q ⁻¹' Iic a ∩ Ioo (0 : ℝ) 1 = Iic (F a) ∩ Ioo (0 : ℝ) 1 := by
      ext u
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨((hQ u h2).2 a).1 h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨((hQ u h2).2 a).2 h1, h2⟩
    rw [hpre]
    have h0 : 0 ≤ F a := cdf_nonneg μ a
    have h1 : F a ≤ 1 := cdf_le_one μ a
    rcases h1.lt_or_eq with h1 | h1
    · have : Iic (F a) ∩ Ioo (0 : ℝ) 1 = Ioc 0 (F a) := by
        ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        constructor
        · rintro ⟨h, h', _⟩; exact ⟨h', h⟩
        · rintro ⟨h, h'⟩; exact ⟨h', h, by linarith⟩
      rw [this, Real.volume_Ioc, sub_zero]
    · have : Iic (F a) ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 := by
        rw [h1]; exact inter_eq_right.2 (fun u hu => le_of_lt hu.2)
      rw [this, Real.volume_Ioo, sub_zero]
      show _ = ENNReal.ofReal (F a)
      rw [h1]
  refine ⟨F, Q, hFm, hQm, ?_, ?_, ?_, ?_⟩
  · rw [hν, ← hmapQ, Measure.map_map hFm hQm]
    have hFQ' : (F ∘ Q) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] id := hFQ
    rw [Measure.map_congr hFQ', Measure.map_id]
  · rw [hν, hmapQ]
  · rw [← hmapQ]
    have hms : MeasurableSet {x | Q (F x) = x} := measurableSet_eq_fun (hQm.comp hFm) measurable_id
    rw [ae_map_iff hQm.aemeasurable hms]
    filter_upwards [hFQ] with u hu
    rw [hu]
  · rw [hν]
    exact hFQ
