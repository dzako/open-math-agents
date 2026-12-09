import OMAStatements.S_mo_187032
import Mathlib

namespace OMA.Aux_mo_187032
open MeasureTheory Set Filter Topology
open OMA.S_mo_187032

noncomputable def mu (x : unitInterval) : SignedMeasure unitInterval :=
  VectorMeasure.dirac (0 : unitInterval) (1 : ℝ) - VectorMeasure.dirac x (1 : ℝ)

lemma integrable_dirac (a : unitInterval) (f : C(unitInterval, ℝ)) :
    (VectorMeasure.dirac a (1 : ℝ)).Integrable (fun t => f t) := by
  unfold VectorMeasure.Integrable
  rw [VectorMeasure.variation_dirac]
  have h1 : ‖(1:ℝ)‖ₑ • Measure.dirac a = Measure.dirac a := by simp
  rw [h1]
  exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma int_mu (x : unitInterval) (f : C(unitInterval, ℝ)) :
    ∫ᵛ t, f t ∂<•(mu x) = f 0 - f x := by
  unfold mu
  rw [VectorMeasure.integral_sub_vectorMeasure (integrable_dirac _ f) (integrable_dirac _ f)]
  simp

lemma mu_apply (x : unitInterval) : mu x {0} = if x = 0 then 0 else 1 := by
  unfold mu
  rw [sub_apply, VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) (by simp)]
  by_cases hx : x = 0
  · simp [hx]
  · rw [VectorMeasure.dirac_apply_of_notMem (by simpa [eq_comm] using hx)]
    simp [hx]

end OMA.Aux_mo_187032

open OMA.Aux_mo_187032 OMA.S_mo_187032 MeasureTheory Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187032.main) := by
  intro h
  have hc := h ∅ (by simp) (fun μ => μ {0}) (by
    intro ε hε
    exact ⟨1, one_pos, by simp⟩)
  have ht : Tendsto mu (𝓝[≠] (0 : unitInterval)) (@nhds _ weakStar (mu 0)) := by
    unfold weakStar
    rw [nhds_induced, tendsto_comap_iff]
    refine tendsto_pi_nhds.2 fun f => ?_
    have : Tendsto (fun x : unitInterval => f 0 - f x) (𝓝[≠] 0) (𝓝 (∫ᵛ t, f t ∂<•(mu 0))) := by
      rw [int_mu]
      exact (tendsto_const_nhds.sub (f.continuous.tendsto 0)).mono_left nhdsWithin_le_nhds
    refine this.congr fun x => ?_
    simp [Function.comp, int_mu]
  have h2 := (@Continuous.tendsto _ _ weakStar _ _ hc (mu 0)).comp ht
  have h3 : Tendsto (fun x : unitInterval => (mu x) {0}) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [mu_apply]; simp at hx; simp [hx])
  have h4 := tendsto_nhds_unique h2 h3
  rw [mu_apply] at h4
  simp at h4
