import OMAStatements.S_arxiv_2106_08084
import Mathlib

open Filter MeasureTheory Metric Set
open scoped Topology

namespace P2106

lemma avg_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ) (c : ℝ)
    (E B : Set α) (hEB : E ⊆ B) (hgi : IntegrableOn g B μ) (hBfin : μ B < ⊤)
    (a : ℝ) (ha : 0 < a) (hEpos : 0 < μ.real E) (haB : a * μ.real B ≤ μ.real E) :
    ‖(⨍ y in E, g y ∂μ) - c‖ ≤ 1 / a * ⨍ y in B, ‖g y - c‖ ∂μ := by
  have hEfin : μ E < ⊤ := (measure_mono hEB).trans_lt hBfin
  have hgE : IntegrableOn g E μ := hgi.mono_set hEB
  have hcE : IntegrableOn (fun _ => c) E μ := integrableOn_const hEfin.ne
  have hcB : IntegrableOn (fun _ => c) B μ := integrableOn_const hBfin.ne
  have hBpos : 0 < μ.real B := by
    have : μ.real E ≤ μ.real B := measureReal_mono hEB hBfin.ne
    linarith
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have key : (μ.real E)⁻¹ * ∫ y in E, g y ∂μ - c = (μ.real E)⁻¹ * ∫ y in E, (g y - c) ∂μ := by
    rw [integral_sub hgE hcE, setIntegral_const, smul_eq_mul]
    field_simp
  rw [key, norm_mul, norm_inv, Real.norm_of_nonneg hEpos.le]
  have h1 : ‖∫ y in E, (g y - c) ∂μ‖ ≤ ∫ y in E, ‖g y - c‖ ∂μ := norm_integral_le_integral_norm _
  have hnB : IntegrableOn (fun y => ‖g y - c‖) B μ := (hgi.sub hcB).norm
  have h2 : ∫ y in E, ‖g y - c‖ ∂μ ≤ ∫ y in B, ‖g y - c‖ ∂μ :=
    setIntegral_mono_set hnB (Eventually.of_forall fun y => norm_nonneg _)
      (Eventually.of_forall hEB)
  have hI : 0 ≤ ∫ y in B, ‖g y - c‖ ∂μ := setIntegral_nonneg_of_ae_restrict
    (Eventually.of_forall fun y => norm_nonneg _) |>.trans_eq rfl
  have h3 : (μ.real E)⁻¹ ≤ 1 / a * (μ.real B)⁻¹ := by
    rw [one_div, ← mul_inv]
    exact inv_anti₀ (by positivity) haB
  calc (μ.real E)⁻¹ * ‖∫ y in E, (g y - c) ∂μ‖ ≤ (μ.real E)⁻¹ * ∫ y in B, ‖g y - c‖ ∂μ :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ ≤ 1 / a * (μ.real B)⁻¹ * ∫ y in B, ‖g y - c‖ ∂μ := mul_le_mul_of_nonneg_right h3 hI
    _ = 1 / a * ((μ.real B)⁻¹ * ∫ y in B, ‖g y - c‖ ∂μ) := by ring

end P2106

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08084.main := by
  intro d f hf
  have hcc : IsClosed (OMA.S_arxiv_2106_08084.cube d) := by
    have : OMA.S_arxiv_2106_08084.cube d =
        ⋂ i, (fun x : OMA.S_arxiv_2106_08084.Space d => x i) ⁻¹' Icc (0 : ℝ) 1 := by
      ext x; simp [OMA.S_arxiv_2106_08084.cube]
    rw [this]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)
  have hcm : MeasurableSet (OMA.S_arxiv_2106_08084.cube d) := hcc.measurableSet
  set g := (OMA.S_arxiv_2106_08084.cube d).indicator f with hg
  have hgi : Integrable g volume := (integrable_indicator_iff hcm).2 hf
  have hL := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure (OMA.S_arxiv_2106_08084.Space d))) hgi.locallyIntegrable 1
  filter_upwards [ae_restrict_of_ae hL, ae_restrict_mem hcm] with x hx hxc
  constructor
  · have := hx (fun _ => x) id tendsto_id (by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp only [one_mul, id, Metric.mem_closedBall, dist_self]
      exact le_of_lt hr)
    exact this
  · rintro E hE ⟨a, r, ha, hr, hEr⟩
    have hrl : Tendsto r atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hr, Eventually.of_forall fun n => (hEr n).1⟩
    have hball := hx (fun _ => x) r hrl (Eventually.of_forall fun n => by
      simp only [one_mul, Metric.mem_closedBall, dist_self]
      exact (hEr n).1.le)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n => 1 / a * ⨍ y in closedBall x (r n), ‖g y - g x‖) atTop
        (𝓝 (1 / a * 0)) := hball.const_mul (1 / a)
    rw [mul_zero] at hlim
    apply squeeze_zero (fun n => norm_nonneg _) _ hlim
    intro n
    obtain ⟨hrn, hEb, haE⟩ := hEr n
    have hEsub : E n ⊆ closedBall x (r n) := (hEb).trans ball_subset_closedBall
    have hBfin : volume (closedBall x (r n)) < ⊤ := measure_closedBall_lt_top
    have hballeq : volume.real (closedBall x (r n)) = volume.real (ball x (r n)) := by
      simp only [Measure.real]
      rw [Measure.addHaar_closedBall_eq_addHaar_ball]
    have hballpos : 0 < volume.real (ball x (r n)) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨measure_ball_pos _ _ hrn, measure_ball_lt_top⟩
    have hEpos : 0 < volume.real (E n) := by
      have : 0 < a * volume.real (ball x (r n)) := mul_pos ha hballpos
      linarith
    have hfg : (⨍ y in E n, f y) = ⨍ y in E n, g y := by
      rw [setAverage_eq, setAverage_eq]
      congr 1
      apply setIntegral_congr_fun (hE n).1
      intro y hy
      simp only [hg, Set.indicator_of_mem ((hE n).2 hy)]
    have hfx : f x = g x := by simp only [hg, Set.indicator_of_mem hxc]
    rw [hfg, hfx]
    exact P2106.avg_bound volume g (g x) (E n) (closedBall x (r n)) hEsub hgi.integrableOn hBfin
      a ha hEpos (by rw [hballeq]; exact haE)
