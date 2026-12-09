import OMAStatements.S_arxiv_2502_02989
import Mathlib

open Filter Set Asymptotics OMA.S_arxiv_2502_02989
open scoped Topology

private lemma scale_right {z : ℝ} (hz : 0 < z) : Tendsto (fun r : ℝ => z*r) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · have h : Continuous (fun r : ℝ => z*r) := by fun_prop
    simpa using ((h.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)).tendsto
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_pos hz hr

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ _ _ hz _ hlim
  let a : ℝ := (n : ℝ) - d
  let f := sausageVolume Ω
  change Tendsto (fun r : ℝ => f r / r^a) _ _ at hlim
  have h1 : Tendsto (fun r : ℝ => f (z*r) / (z*r)^a) (𝓝[>] 0) (𝓝 M) := hlim.comp (scale_right hz)
  have h2 := (h1.sub hlim).const_mul (z^a)
  have h3 : Tendsto (fun r : ℝ => (f (z*r) - z^a*f r) / r^a) (𝓝[>] 0) (𝓝 0) := by
    rw [sub_self, mul_zero] at h2
    apply h2.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    change z^a * (f (z*r) / (z*r)^a - f r / r^a) = _
    rw [Real.mul_rpow hz.le (le_of_lt hr)]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hz a), ne_of_gt (Real.rpow_pos_of_pos hr a)]
  apply isLittleO_iff.mpr
  intro c hc
  filter_upwards [Metric.tendsto_nhds.mp h3 c hc, self_mem_nhdsWithin] with r h hr
  change ‖f (z*r) - z^a*f r‖ ≤ c * ‖r^a‖
  rw [dist_zero_right, norm_div] at h
  exact (div_lt_iff₀ (norm_pos_iff.mpr (Real.rpow_pos_of_pos hr a).ne')).mp h |>.le
