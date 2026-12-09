import OMAStatements.S_mo_231986
import Mathlib

open MeasureTheory Metric Set Filter
open scoped Topology

 theorem OMA.solution : type_of% @OMA.S_mo_231986.main := by
  intro n E Ω φ s G hΩc hLip hs hρ hc h0 hG r hr
  obtain ⟨ρ, hρ, hΩ⟩ := hρ
  have ht : 0 < min r 1 := lt_min hr one_pos
  have hf : ContinuousAt (fun x : E => x - G x) 0 := continuousAt_id.sub hc
  have hn : (fun x : E => x - G x) ⁻¹' ball 0 (min r 1) ∈ 𝓝 0 := by
    apply hf.preimage_mem_nhds
    simpa [h0] using (ball_mem_nhds (0 : E) ht)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hn
  let ε : ℝ := min δ ρ
  have hεδ : 0 < ε := lt_min hδ hρ
  have himg : ball (0 : E) ε ⊆ s '' ball 0 (min r 1) := by
    intro x hx
    have hxδ : x ∈ ball (0 : E) δ := ball_subset_ball (min_le_left δ ρ) hx
    have hxρ : x ∈ ball (0 : E) ρ := ball_subset_ball (min_le_right δ ρ) hx
    have hxΩ : x ∈ Ω := hΩ hxρ
    have hz : x - G x ∈ ball (0 : E) (min r 1) := hsub hxδ
    have hz1 : x - G x ∈ ball (0 : E) 1 :=
      ball_subset_ball (min_le_right r 1) hz
    have hsx := (hs (x - G x) hz1).1
    have hmax := (hs (x - G x) hz1).2 x hxΩ
    have hineq := hG x hxΩ (s (x - G x)) hsx
    have heq : s (x - G x) = x := by
      have hnorm : ‖s (x - G x) - x‖ ^ 2 ≤ 0 := by
        have h := hmax
        rw [show x - (x - G x) = G x by abel,
          show s (x - G x) - (x - G x) = (s (x - G x) - x) + G x by abel,
          norm_add_sq_real] at h
        nlinarith [hineq, sq_nonneg (‖s (x - G x) - x‖)]
      have : ‖s (x - G x) - x‖ = 0 := by nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    exact ⟨x - G x, hz, heq⟩
  apply lt_of_lt_of_le (measure_ball_pos volume (0 : E) hεδ)
  exact measure_mono himg
