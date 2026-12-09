import OMAStatements.S_mo_374964
import Mathlib

open MeasureTheory

namespace OMA.Aux374964

theorem analytic_cpt_zero (f : OMA.S_mo_374964.Plane → ℝ) (hf : ContDiff ℝ ⊤ f)
    (hcs : HasCompactSupport f) (x : OMA.S_mo_374964.Plane) : f x = 0 := by
  have han : AnalyticOnNhd ℝ f Set.univ := hf.analyticOnNhd
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).1 hcs.ne_univ
  have hz' : f =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) hz'
  exact this (Set.mem_univ x)

end OMA.Aux374964

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374964.main) := by
  intro h
  obtain ⟨_, _, h3, _⟩ := h
  have hk : OMA.S_mo_374964.isLocalKernel (fun _ => 0) := by
    refine ⟨integrableOn_zero, fun f hf hcs _ => ?_⟩
    simp only [mul_zero, integral_zero]
    exact (OMA.Aux374964.analytic_cpt_zero f hf hcs 0).symm
  obtain ⟨H, hH, hae⟩ := h3 _ hk
  have h0disk : (0 : OMA.S_mo_374964.Plane) ∈ OMA.S_mo_374964.disk := by
    simp [OMA.S_mo_374964.disk]
  have hcont : ContinuousAt H 0 :=
    hH.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h0disk)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.1 hcont 1 one_pos
  set c : ℝ := |H 0| + 1 with hc
  have hc1 : 1 ≤ c := by
    have := abs_nonneg (H 0)
    linarith
  set ε : ℝ := min (min δ (1/4)) (Real.exp (-12 * c)) with hε
  have hεpos : 0 < ε := lt_min (lt_min hδpos (by norm_num)) (Real.exp_pos _)
  have hεδ : ε ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε4 : ε ≤ 1/4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hεexp : ε ≤ Real.exp (-12 * c) := min_le_right _ _
  have hlogε : Real.log ε ≤ -12 * c := by
    calc Real.log ε ≤ Real.log (Real.exp (-12 * c)) := Real.log_le_log hεpos hεexp
      _ = -12 * c := Real.log_exp _
  have hneg : ∀ x : OMA.S_mo_374964.Plane,
      x ∈ Metric.ball (0 : OMA.S_mo_374964.Plane) ε \ {0} →
      OMA.S_mo_374964.fundamental x + H x < 0 := by
    rintro x ⟨hxb, hx0⟩
    have hxn : ‖x‖ < ε := by simpa using hxb
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hHx : H x < H 0 + 1 := by
      have hd : dist x 0 < δ := by
        rw [dist_zero_right]
        exact lt_of_lt_of_le hxn hεδ
      have := hδ hd
      rw [Real.dist_eq] at this
      linarith [(abs_lt.1 this).2]
    have hx0bound : |x 0| ≤ ‖x‖ := by
      have := PiLp.norm_apply_le x 0
      simpa [Real.norm_eq_abs] using this
    have ha : 3/4 ≤ 1 + x 0 := by
      have := neg_abs_le (x 0)
      linarith
    have hL : Real.log ‖x‖ ≤ -12 * c := le_trans (Real.log_le_log hxpos hxn.le) hlogε
    have hLneg : Real.log ‖x‖ ≤ 0 := by linarith
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpipos : 0 < Real.pi := Real.pi_pos
    have hprod : (1 + x 0) * Real.log ‖x‖ ≤ (3/4) * Real.log ‖x‖ := by
      nlinarith
    have hfund : OMA.S_mo_374964.fundamental x < -c := by
      unfold OMA.S_mo_374964.fundamental
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hH0 : H 0 ≤ |H 0| := le_abs_self _
    linarith
  have hnull : (volume.restrict OMA.S_mo_374964.disk)
      {x | ¬ ((0 : ℝ) = OMA.S_mo_374964.fundamental x + H x)} = 0 := ae_iff.1 hae
  have hsub : Metric.ball (0 : OMA.S_mo_374964.Plane) ε \ {0} ⊆
      {x | ¬ ((0 : ℝ) = OMA.S_mo_374964.fundamental x + H x)} := by
    intro x hx
    have := hneg x hx
    simp only [Set.mem_setOf_eq]
    intro heq
    linarith
  have h2 := measure_mono_null hsub hnull
  have hballsub : Metric.ball (0 : OMA.S_mo_374964.Plane) ε \ {0} ⊆ OMA.S_mo_374964.disk := by
    intro x hx
    have hx1 := hx.1
    simp only [OMA.S_mo_374964.disk, Metric.mem_ball] at hx1 ⊢
    linarith
  rw [Measure.restrict_apply (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton _)),
    Set.inter_eq_left.2 hballsub, measure_sdiff_null (measure_singleton _)] at h2
  exact (Metric.measure_ball_pos volume (0 : OMA.S_mo_374964.Plane) hεpos).ne' h2
