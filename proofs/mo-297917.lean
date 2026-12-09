import OMAStatements.S_mo_297917
import Mathlib

open Filter MeasureTheory Metric Set
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297917.main) := by
  intro h
  have hQ : ¬ LocallyCompactSpace ℚ := by
    intro hlc
    obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (0 : ℚ)
    have h1 := Rat.interior_compact_eq_empty hK
    have h0 : (0 : ℚ) ∈ interior K := mem_interior_iff_mem_nhds.mpr hK0
    rw [h1] at h0
    exact h0
  obtain ⟨μ, hμ, S, hS, hneg⟩ := h ℚ hQ
  apply hneg
  rw [ae_iff]
  have hFc : {a : ℚ | ¬ (a ∈ S → Tendsto (fun r : ℝ => μ (closedBall a r ∩ S) / μ (closedBall a r))
      (𝓝[>] 0) (𝓝 1))}.Countable := Set.to_countable _
  rw [← Set.biUnion_of_singleton {a : ℚ | ¬ (a ∈ S →
    Tendsto (fun r : ℝ => μ (closedBall a r ∩ S) / μ (closedBall a r)) (𝓝[>] 0) (𝓝 1))}]
  rw [measure_biUnion_null_iff hFc]
  intro x hx
  by_contra hx0
  apply hx
  intro hxS
  have hfin : ∃ r > (0 : ℝ), μ (closedBall x r) ≠ ⊤ := by
    obtain ⟨s, hs, hsfin⟩ := μ.finiteAt_nhds x
    obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
    exact ⟨r, hr, ((measure_mono hrs).trans_lt hsfin).ne⟩
  have hxtop : μ {x} ≠ ⊤ := by
    obtain ⟨r, hr, hfr⟩ := hfin
    have hsub : ({x} : Set ℚ) ⊆ closedBall x r := by
      intro y hy
      rw [mem_singleton_iff.mp hy]
      exact mem_closedBall_self hr.le
    exact ((measure_mono hsub).trans_lt (lt_top_iff_ne_top.mpr hfr)).ne
  have h1 : Tendsto (fun r : ℝ => μ (closedBall x r)) (𝓝[>] 0) (𝓝 (μ {x})) := by
    have h := tendsto_measure_biInter_gt (μ := μ) (s := fun r : ℝ => closedBall x r) (a := (0 : ℝ))
      (fun r _ => measurableSet_closedBall.nullMeasurableSet)
      (fun i j _ hij => closedBall_subset_closedBall hij) hfin
    rw [Metric.biInter_gt_closedBall x 0, closedBall_zero] at h
    exact h
  have h2 : Tendsto (fun r : ℝ => μ (closedBall x r ∩ S)) (𝓝[>] 0) (𝓝 (μ {x})) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      apply measure_mono
      intro y hy
      rw [mem_singleton_iff.mp hy]
      exact ⟨mem_closedBall_self (le_of_lt hr), hxS⟩
    · filter_upwards with r
      exact measure_mono inter_subset_left
  have h3 := ENNReal.Tendsto.div h2 (Or.inl hx0) h1 (Or.inl hxtop)
  rw [ENNReal.div_self hx0 hxtop] at h3
  exact h3
