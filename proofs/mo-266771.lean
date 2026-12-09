import OMAStatements.S_mo_266771
import Mathlib

/-!
Steinhaus: for A = Y ∩ (-∞, t) and B = Y ∩ (t, ∞), both A - A and B - B are neighbourhoods of 0,
so they share some d > 0; writing d = a₂ - a₁ = b₂ - b₁ gives the four points a₁ < a₂ < t < b₁ < b₂.
-/

theorem OMA.solution : type_of% @OMA.S_mo_266771.main := by
  intro Y t hY hA hB
  have h1 := MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos MeasureTheory.volume
    (Y ∩ Set.Iio t) (hY.inter measurableSet_Iio) hA
  have h2 := MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos MeasureTheory.volume
    (Y ∩ Set.Ioi t) (hY.inter measurableSet_Ioi) hB
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h1 h2)
  have hd : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  obtain ⟨hdA, hdB⟩ := hball hd
  obtain ⟨a₂, ⟨ha₂Y, ha₂t⟩, a₁, ⟨ha₁Y, -⟩, ha⟩ := Set.mem_sub.1 hdA
  obtain ⟨b₂, ⟨hb₂Y, -⟩, b₁, ⟨hb₁Y, hb₁t⟩, hb⟩ := Set.mem_sub.1 hdB
  rw [Set.mem_Iio] at ha₂t
  rw [Set.mem_Ioi] at hb₁t
  exact ⟨a₁, ha₁Y, a₂, ha₂Y, b₁, hb₁Y, b₂, hb₂Y, by linarith, by linarith, by linarith,
    by linarith⟩
