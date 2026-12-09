import OMAStatements.S_mo_63919
import Mathlib

namespace OMA.Aux63919
open MeasureTheory

def S : Set ((ℝ × ℝ) × ℝ) := {p : (ℝ × ℝ) × ℝ | p.1.1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      p.1.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
      0 < p.1.1 ∧ 0 < p.1.2 ∧ p.2 ^ 2 < p.1.1 * p.1.2}

lemma hS : MeasurableSet S := by
  have h1 : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.1 := measurable_fst.fst
  have h2 : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.2 := measurable_fst.snd
  have h3 : Measurable fun p : (ℝ × ℝ) × ℝ => p.2 := measurable_snd
  exact ((h1 measurableSet_Icc).inter ((h2 measurableSet_Icc).inter
    ((h3 measurableSet_Icc).inter ((measurableSet_lt measurable_const h1).inter
    ((measurableSet_lt measurable_const h2).inter
    (measurableSet_lt (h3.pow_const 2) (h1.mul h2)))))))

noncomputable def h (t : ℝ) : ENNReal :=
  ENNReal.ofReal (Set.indicator (Set.Ioc (0 : ℝ) 1) Real.sqrt t)

lemma h_meas : Measurable h :=
  ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.indicator measurableSet_Ioc)

lemma int_sqrt : ∫ x in (0 : ℝ)..1, Real.sqrt x = 2 / 3 := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num

lemma lint_h : ∫⁻ t, h t = ENNReal.ofReal (2 / 3) := by
  unfold h
  have e : (fun t => ENNReal.ofReal (Set.indicator (Set.Ioc (0 : ℝ) 1) Real.sqrt t))
      = Set.indicator (Set.Ioc (0 : ℝ) 1) (fun t => ENNReal.ofReal (Real.sqrt t)) := by
    funext t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht]
  rw [e, lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal,
    ← intervalIntegral.integral_of_le (by norm_num), int_sqrt]
  · exact (Real.continuous_sqrt.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · exact Filter.Eventually.of_forall (fun x => Real.sqrt_nonneg x)

lemma slice (a c : ℝ) : volume (Prod.mk (a, c) ⁻¹' S) = 2 * h a * h c := by
  by_cases hac : a ∈ Set.Ioc (0 : ℝ) 1 ∧ c ∈ Set.Ioc (0 : ℝ) 1
  · obtain ⟨ha, hc⟩ := hac
    have e : Prod.mk (a, c) ⁻¹' S
        = Set.Ioo (-(Real.sqrt a * Real.sqrt c)) (Real.sqrt a * Real.sqrt c) := by
      ext b
      simp only [S, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_Icc]
      rw [← Real.sqrt_mul ha.1.le]
      constructor
      · rintro ⟨_, _, _, _, _, h6⟩
        exact Real.sq_lt.mp h6
      · intro hb
        have h6 := Real.sq_lt.mpr hb
        have hac1 : a * c ≤ 1 := by nlinarith [ha.1, ha.2, hc.1, hc.2]
        have hs1 : Real.sqrt (a * c) ≤ 1 := Real.sqrt_le_one.mpr hac1
        exact ⟨⟨by linarith [ha.1], ha.2⟩, ⟨by linarith [hc.1], hc.2⟩,
          ⟨by linarith [hb.1], by linarith [hb.2]⟩, ha.1, hc.1, h6⟩
    rw [e, Real.volume_Ioo]
    unfold h
    rw [Set.indicator_of_mem ha, Set.indicator_of_mem hc]
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · have e : Prod.mk (a, c) ⁻¹' S = ∅ := by
      ext b
      simp only [S, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨h1, h2, _, h4, h5, _⟩
      exact hac ⟨⟨h4, h1.2⟩, ⟨h5, h2.2⟩⟩
    rw [e, measure_empty]
    unfold h
    rw [not_and_or] at hac
    rcases hac with ha | hc
    · rw [Set.indicator_of_notMem ha]
      simp
    · rw [Set.indicator_of_notMem hc]
      simp

end OMA.Aux63919

theorem OMA.solution : type_of% @OMA.S_mo_63919.main := by
  show (MeasureTheory.volume : MeasureTheory.Measure ((ℝ × ℝ) × ℝ)) OMA.Aux63919.S = _
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_apply OMA.Aux63919.hS]
  simp_rw [show ∀ x : ℝ × ℝ, MeasureTheory.volume (Prod.mk x ⁻¹' OMA.Aux63919.S)
    = 2 * OMA.Aux63919.h x.1 * OMA.Aux63919.h x.2 from fun x => OMA.Aux63919.slice x.1 x.2]
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.lintegral_prod_mul (OMA.Aux63919.h_meas.const_mul 2).aemeasurable
      OMA.Aux63919.h_meas.aemeasurable,
    MeasureTheory.lintegral_const_mul' _ _ (by simp), OMA.Aux63919.lint_h]
  rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num
