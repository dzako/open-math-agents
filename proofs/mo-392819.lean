import OMAStatements.S_mo_392819
import Mathlib

namespace OMA.S_mo_392819

open Filter Topology MeasureTheory

theorem main_proof : ∀ (𝕜 : Type) [RCLike 𝕜] (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A S : H →L[𝕜] H) (Ah St : ℕ → Ω → (H →L[𝕜] H)),
    ‖A‖ < 1 →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun T => μ {ω | ε ≤ ‖Ah T ω - A‖}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun T => μ {ω | ε ≤
        ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A
          - Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun T => μ {ω | ε ≤ ‖S - St T ω‖}) atTop (𝓝 0) := by
  intro 𝕜 _ H _ _ _ Ω _ μ _ A S Ah St hA hAh hSt ε hε
  let r : ℝ := (1 + ‖A‖) / 2
  have hAn : 0 ≤ ‖A‖ := norm_nonneg A
  have hr_gt : ‖A‖ < r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt hAn hr_gt
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  let δ1 : ℝ := (1 - ‖A‖) / 2
  have hδ1 : 0 < δ1 := by dsimp [δ1]; linarith
  let ε1 : ℝ := (1 - r ^ 2) * ε / 2
  have hε1 : 0 < ε1 := by positivity
  let δ2 : ℝ := (1 - r ^ 2) * ε / (4 * (‖S‖ + 1))
  have hδ2 : 0 < δ2 := by positivity
  let δ : ℝ := min δ1 δ2
  have hδ : 0 < δ := lt_min hδ1 hδ2
  have hsub : ∀ T, {ω | ε ≤ ‖S - St T ω‖} ⊆
      {ω | δ ≤ ‖Ah T ω - A‖} ∪
      {ω | ε1 ≤ ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A
          - Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖} := by
    intro T ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hnot hω ⊢
    obtain ⟨h1, h2⟩ := hnot
    have hAh_r : ‖Ah T ω‖ ≤ r := by
      have htri : ‖Ah T ω‖ ≤ ‖A‖ + ‖Ah T ω - A‖ := by
        simpa [add_sub_cancel] using norm_add_le A (Ah T ω - A)
      have h1' : ‖Ah T ω - A‖ < δ1 := lt_of_lt_of_le h1 (min_le_left _ _)
      dsimp [r, δ1] at *
      linarith
    have hAh_δ2 : ‖Ah T ω - A‖ < δ2 := lt_of_lt_of_le h1 (min_le_right _ _)
    let D : H →L[𝕜] H := S - St T ω
    let Ahw : H →L[𝕜] H := Ah T ω
    let η : H →L[𝕜] H :=
      S - St T ω + A * S * ContinuousLinearMap.adjoint A -
        Ahw * St T ω * ContinuousLinearMap.adjoint Ahw
    have hid : D = η - Ahw * D * ContinuousLinearMap.adjoint Ahw +
        (Ahw - A) * S * ContinuousLinearMap.adjoint Ahw +
        A * S * ContinuousLinearMap.adjoint (Ahw - A) := by
      dsimp [D, η]
      rw [map_sub (ContinuousLinearMap.adjoint)]
      simp only [mul_sub, sub_mul]
      abel
    have hnormD : ‖D‖ ≤ ‖η‖ + ‖Ahw * D * ContinuousLinearMap.adjoint Ahw‖ +
        ‖(Ahw - A) * S * ContinuousLinearMap.adjoint Ahw‖ +
        ‖A * S * ContinuousLinearMap.adjoint (Ahw - A)‖ := by
      calc ‖D‖ = ‖η - Ahw * D * ContinuousLinearMap.adjoint Ahw +
            (Ahw - A) * S * ContinuousLinearMap.adjoint Ahw +
            A * S * ContinuousLinearMap.adjoint (Ahw - A)‖ := congrArg norm hid
        _ ≤ ‖η - Ahw * D * ContinuousLinearMap.adjoint Ahw +
            (Ahw - A) * S * ContinuousLinearMap.adjoint Ahw‖ +
            ‖A * S * ContinuousLinearMap.adjoint (Ahw - A)‖ := norm_add_le _ _
        _ ≤ ‖η - Ahw * D * ContinuousLinearMap.adjoint Ahw‖ +
            ‖(Ahw - A) * S * ContinuousLinearMap.adjoint Ahw‖ +
            ‖A * S * ContinuousLinearMap.adjoint (Ahw - A)‖ := by
              gcongr; exact norm_add_le _ _
        _ ≤ ‖η‖ + ‖Ahw * D * ContinuousLinearMap.adjoint Ahw‖ +
            ‖(Ahw - A) * S * ContinuousLinearMap.adjoint Ahw‖ +
            ‖A * S * ContinuousLinearMap.adjoint (Ahw - A)‖ := by
              gcongr; exact norm_sub_le _ _
    have ht1 : ‖Ahw * D * ContinuousLinearMap.adjoint Ahw‖ ≤ r ^ 2 * ‖D‖ := by
      calc ‖Ahw * D * ContinuousLinearMap.adjoint Ahw‖
          ≤ ‖Ahw * D‖ * ‖ContinuousLinearMap.adjoint Ahw‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖Ahw‖ * ‖D‖) * ‖ContinuousLinearMap.adjoint Ahw‖ := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖Ahw‖ * ‖D‖ * ‖Ahw‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ r * ‖D‖ * r := by gcongr
        _ = r ^ 2 * ‖D‖ := by ring
    have ht2 : ‖(Ahw - A) * S * ContinuousLinearMap.adjoint Ahw‖ ≤ δ2 * (‖S‖ + 1) := by
      calc ‖(Ahw - A) * S * ContinuousLinearMap.adjoint Ahw‖
          ≤ ‖(Ahw - A) * S‖ * ‖ContinuousLinearMap.adjoint Ahw‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖Ahw - A‖ * ‖S‖) * ‖ContinuousLinearMap.adjoint Ahw‖ := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖Ahw - A‖ * ‖S‖ * ‖Ahw‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ δ2 * (‖S‖ + 1) * 1 :=
            mul_le_mul (mul_le_mul hAh_δ2.le (by linarith) (norm_nonneg _) hδ2.le)
              (hAh_r.trans hr_lt.le) (norm_nonneg _) (by positivity)
        _ = δ2 * (‖S‖ + 1) := by ring
    have ht3 : ‖A * S * ContinuousLinearMap.adjoint (Ahw - A)‖ ≤ δ2 * (‖S‖ + 1) := by
      calc ‖A * S * ContinuousLinearMap.adjoint (Ahw - A)‖
          ≤ ‖A * S‖ * ‖ContinuousLinearMap.adjoint (Ahw - A)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖A‖ * ‖S‖) * ‖ContinuousLinearMap.adjoint (Ahw - A)‖ := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖A‖ * ‖S‖ * ‖Ahw - A‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ 1 * (‖S‖ + 1) * δ2 :=
            mul_le_mul (mul_le_mul hA.le (by linarith) (norm_nonneg _) zero_le_one)
              hAh_δ2.le (norm_nonneg _) (by positivity)
        _ = δ2 * (‖S‖ + 1) := by ring
    have hη_lt : ‖η‖ < ε1 := h2
    have hδ2_eq : 2 * (δ2 * (‖S‖ + 1)) = (1 - r ^ 2) * ε / 2 := by
      dsimp [δ2]
      have hS1 : (‖S‖ + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hS1]
      ring
    have hD_lt : (1 - r ^ 2) * ‖D‖ < (1 - r ^ 2) * ε := by
      calc (1 - r ^ 2) * ‖D‖
          = ‖D‖ - r ^ 2 * ‖D‖ := by ring
        _ ≤ ‖η‖ + ‖(Ahw - A) * S * ContinuousLinearMap.adjoint Ahw‖ +
            ‖A * S * ContinuousLinearMap.adjoint (Ahw - A)‖ := by linarith [hnormD, ht1]
        _ < ε1 + δ2 * (‖S‖ + 1) + δ2 * (‖S‖ + 1) := by linarith [hη_lt, ht2, ht3]
        _ = ε1 + 2 * (δ2 * (‖S‖ + 1)) := by ring
        _ = (1 - r ^ 2) * ε / 2 + (1 - r ^ 2) * ε / 2 := by rw [hδ2_eq]
        _ = (1 - r ^ 2) * ε := by ring
    have hD_lt' : ‖D‖ < ε := (mul_lt_mul_iff_right₀ hr2).mp hD_lt
    exact (not_le_of_gt hD_lt') hω
  have hle : ∀ T, μ {ω | ε ≤ ‖S - St T ω‖} ≤
      μ {ω | δ ≤ ‖Ah T ω - A‖} +
      μ {ω | ε1 ≤ ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A
          - Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖} := by
    intro T
    exact (measure_mono (hsub T)).trans (measure_union_le _ _)
  have hsum : Tendsto (fun T =>
      μ {ω | δ ≤ ‖Ah T ω - A‖} +
      μ {ω | ε1 ≤ ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A
          - Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖})
      atTop (𝓝 0) := by
    simpa using (hAh δ hδ).add (hSt ε1 hε1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) hle

end OMA.S_mo_392819

theorem OMA.solution : type_of% @OMA.S_mo_392819.main :=
  OMA.S_mo_392819.main_proof
