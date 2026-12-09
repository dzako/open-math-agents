import OMAStatements.S_mo_479292
import Mathlib
open MeasureTheory Filter Topology OMA.S_mo_479292

namespace OMA.Aux_mo_479292

lemma porous (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) : DirPorous α ({0} : Set UnitAddCircle) := by
  refine ⟨min (1/2) ((1/2 : ℝ) ^ (1/α)), lt_min (by norm_num) (by positivity), ?_⟩
  intro θ hθ ε hε hε0
  have hθ0 : θ = 0 := hθ
  subst hθ0
  have hε1 : ε < 1/2 := lt_of_lt_of_le hε0 (min_le_left _ _)
  have hε0 := lt_of_lt_of_le hε0 (min_le_right _ _)
  have h2 : ε ^ α < 1/2 := by
    have := Real.rpow_lt_rpow hε.le hε0 hα
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hα.ne', Real.rpow_one] at this
  refine ⟨ε, ε + ε ^ α, by have := Real.rpow_pos_of_pos hε α; linarith, ?_, by linarith, ?_, ?_⟩
  · linarith
  · rw [Set.disjoint_singleton_right]
    rintro ⟨t, ht, h⟩
    rw [AddCircle.coe_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    simp at hk
    have a1 : (0:ℝ) < k := by linarith [ht.1]
    have a2 : (k:ℝ) < 1 := by linarith [ht.2]
    have b1 : 0 < k := by exact_mod_cast a1
    have b2 : k < 1 := by exact_mod_cast a2
    omega
  · calc Metric.infDist (0 : UnitAddCircle) (arc ε (ε + ε ^ α))
        ≤ dist (0 : UnitAddCircle) ((ε : ℝ) : UnitAddCircle) :=
          Metric.infDist_le_dist_of_mem ⟨ε, ⟨le_rfl, by linarith [Real.rpow_pos_of_pos hε α]⟩, rfl⟩
      _ ≤ ε := by
          rw [dist_comm, dist_eq_norm, sub_zero]
          exact (QuotientAddGroup.norm_mk_le_norm).trans (by simp [abs_of_pos hε])

end OMA.Aux_mo_479292

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479292.main) := by
  rintro ⟨α, h0, h1, φ, hpos, hlim, h⟩
  obtain ⟨C, hC⟩ := h (Measure.dirac 0) inferInstance {0} isClosed_singleton
    (OMA.Aux_mo_479292.porous α h0 h1) (by simp)
  have hl : Tendsto (fun n => C * φ n) atTop (𝓝 0) := by simpa using hlim.const_mul C
  have := (hl.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).and hC
  obtain ⟨n, h1, h2⟩ := this.exists
  simp at h2
  linarith
