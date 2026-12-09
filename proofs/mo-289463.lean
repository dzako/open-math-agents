import OMAStatements.S_mo_289463

/-!
# Disproof of MathOverflow 289463

We disprove `OMA.S_mo_289463.main` on `ℝ` equipped with the uniform probability measure
`P = volume.restrict (Set.Icc 0 1)`. Taking the indicator sequence `X_n = 1_{(0, 2^{-(n+1)})}`
converging in probability to `0`, for any candidate metric `d` inducing convergence in probability we
have `0 < d(X_n, 0) → 0`. Setting `r_n = d(X_n, 0) / (n + 1) > 0` gives `r_n → 0` and
`|X_n| ∈ O_p(r_n)` (`RateDef2`) because `P(X_n ≠ 0) = 2^{-(n+1)} → 0`, whereas
`r_n⁻¹ * d(X_n, 0) = n + 1 → ∞`, falsifying `RateDef1`.
-/

open MeasureTheory Filter Topology

/-- Disproof of `OMA.S_mo_289463.main` via shrinking indicator variables on `[0, 1]`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289463.main) := by
  intro hmain
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  rcases hmain ℝ inferInstance P hP with ⟨d, hd_met, hd_rate⟩
  let A : ℕ → Set ℝ := fun n => Set.Ioo (0 : ℝ) ((1 / 2 : ℝ) ^ (n + 1))
  have hA_meas : ∀ n, MeasurableSet (A n) := fun _ => measurableSet_Ioo
  have hA_sub : ∀ n, A n ⊆ Set.Icc (0 : ℝ) 1 := by
    intro n x hx
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨hx.1.le, hx.2.le.trans hpow⟩
  have hPA : ∀ n, P (A n) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
    intro n
    rw [Measure.restrict_apply (hA_meas n), Set.inter_eq_left.2 (hA_sub n), Real.volume_Ioo, sub_zero]
  have hPA_pos : ∀ n, 0 < P (A n) := by
    intro n
    rw [hPA n, ENNReal.ofReal_pos]
    positivity
  let f : ℕ → ℝ → ℝ := fun n => (A n).indicator (fun _ => (1 : ℝ))
  have hf_meas : ∀ n, Measurable (f n) := fun n => measurable_const.indicator (hA_meas n)
  let X : ℕ → (ℝ →ₘ[P] ℝ) := fun n => AEEqFun.mk (f n) (hf_meas n).aestronglyMeasurable
  let Y : ℝ →ₘ[P] ℝ := 0
  have hX_ae : ∀ n, (X n : ℝ → ℝ) =ᵐ[P] f n := fun n => AEEqFun.coeFn_mk _ _
  have hY_ae : (Y : ℝ → ℝ) =ᵐ[P] (0 : ℝ → ℝ) := AEEqFun.coeFn_zero
  have hX_ne : ∀ n, X n ≠ Y := by
    intro n heq
    have h_ae : f n =ᵐ[P] (0 : ℝ → ℝ) := by
      have h0 : (X n : ℝ → ℝ) =ᵐ[P] (Y : ℝ → ℝ) := by rw [heq]
      exact (hX_ae n).symm.trans (h0.trans hY_ae)
    have h_sub_null : P (A n) ≤ P {ω | f n ω ≠ 0} := by
      refine measure_mono fun ω hω => ?_
      simp [f, hω]
    have h_null : P {ω | f n ω ≠ 0} = 0 := ae_iff.1 h_ae
    rw [h_null] at h_sub_null
    exact (hPA_pos n).not_ge h_sub_null
  have hdist_pos : ∀ n, 0 < d.dist (X n) Y := by
    intro n
    refine lt_of_le_of_ne (@dist_nonneg _ d.toPseudoMetricSpace (X n) Y) ?_
    intro hzero
    exact hX_ne n (d.eq_of_dist_eq_zero hzero.symm)
  have h_in_meas : TendstoInMeasure P (fun n => (X n : ℝ → ℝ)) atTop (Y : ℝ → ℝ) := by
    intro ε hε
    have hle : ∀ n, P {ω | ε ≤ edist ((X n : ℝ → ℝ) ω) ((Y : ℝ → ℝ) ω)} ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
      intro n
      rw [← hPA n]
      refine measure_mono_ae ?_
      filter_upwards [hX_ae n, hY_ae] with ω hXω hYω hmem
      change ε ≤ edist ((X n : ℝ → ℝ) ω) ((Y : ℝ → ℝ) ω) at hmem
      rw [hXω, hYω, Pi.zero_apply] at hmem
      by_contra hnot
      have hnot' : ω ∉ A n := hnot
      have hf0 : f n ω = 0 := Set.indicator_of_notMem hnot' _
      simp only [hf0, edist_self] at hmem
      exact hε.not_ge hmem
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) hle
  have hd_zero : Tendsto (fun n => d.dist (X n) Y) atTop (𝓝 0) := (hd_met X Y).2 h_in_meas
  let r : ℕ → ℝ := fun n => d.dist (X n) Y / ((n : ℝ) + 1)
  have hr_pos : ∀ n, 0 < r n := fun n => div_pos (hdist_pos n) (by positivity)
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have hr_nonneg : ∀ n, 0 ≤ r n := fun n => (hr_pos n).le
    have hr_le : ∀ n, r n ≤ d.dist (X n) Y := fun n =>
      div_le_self (hdist_pos n).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd_zero hr_nonneg hr_le
  have h_rate2 : OMA.S_mo_289463.RateDef2 P (fun n => (X n : ℝ → ℝ)) (Y : ℝ → ℝ) r := by
    intro ε hε
    rcases exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1) with ⟨N, hN⟩
    let K : ℝ := 1 + ∑ i ∈ Finset.range N, (r i)⁻¹
    have hK_pos : 0 < K := by
      have hsum : 0 ≤ ∑ i ∈ Finset.range N, (r i)⁻¹ :=
        Finset.sum_nonneg fun i _ => inv_nonneg.2 (hr_pos i).le
      linarith
    refine ⟨K, hK_pos, fun n => ?_⟩
    by_cases hn : n < N
    · have hr_lt : (r n)⁻¹ < K := by
        have hmem : (r n)⁻¹ ≤ ∑ i ∈ Finset.range N, (r i)⁻¹ :=
          Finset.single_le_sum (fun i _ => inv_nonneg.2 (hr_pos i).le) (Finset.mem_range.2 hn)
        linarith
      have hnull : P {ω | K < (r n)⁻¹ * |(X n : ℝ → ℝ) ω - (Y : ℝ → ℝ) ω|} = 0 := by
        refine measure_mono_null (t := {ω | (X n : ℝ → ℝ) ω ≠ f n ω ∨ (Y : ℝ → ℝ) ω ≠ 0}) ?_ ?_
        · intro ω hω
          change K < (r n)⁻¹ * |(X n : ℝ → ℝ) ω - (Y : ℝ → ℝ) ω| at hω
          by_contra hnot
          have hnot' : (X n : ℝ → ℝ) ω = f n ω ∧ (Y : ℝ → ℝ) ω = 0 := by
            simpa [not_or] using hnot
          rw [hnot'.1, hnot'.2, sub_zero] at hω
          have hf_le : |f n ω| ≤ 1 := by
            by_cases hmem : ω ∈ A n
            · simp [f, hmem]
            · simp [f, hmem]
          have hprod_le : (r n)⁻¹ * |f n ω| ≤ (r n)⁻¹ := by
            simpa using mul_le_mul_of_nonneg_left hf_le (inv_nonneg.2 (hr_pos n).le)
          linarith
        · have h1 : P {ω | (X n : ℝ → ℝ) ω ≠ f n ω} = 0 := ae_iff.1 (hX_ae n)
          have h2 : P {ω | (Y : ℝ → ℝ) ω ≠ 0} = 0 := ae_iff.1 hY_ae
          exact measure_mono_null (fun ω hω => hω) (measure_union_null h1 h2)
      rw [hnull]
      exact ENNReal.ofReal_pos.2 hε
    · have hN_le : N ≤ n := le_of_not_gt hn
      have h_sub_A : P {ω | K < (r n)⁻¹ * |(X n : ℝ → ℝ) ω - (Y : ℝ → ℝ) ω|} ≤ P (A n) := by
        refine measure_mono_ae ?_
        filter_upwards [hX_ae n, hY_ae] with ω hXω hYω hmem
        change K < (r n)⁻¹ * |(X n : ℝ → ℝ) ω - (Y : ℝ → ℝ) ω| at hmem
        rw [hXω, hYω, Pi.zero_apply, sub_zero] at hmem
        by_contra hnot
        have hnot' : ω ∉ A n := hnot
        have hf0 : f n ω = 0 := Set.indicator_of_notMem hnot' _
        rw [hf0, abs_zero, mul_zero] at hmem
        linarith
      refine lt_of_le_of_lt h_sub_A ?_
      rw [hPA n, ENNReal.ofReal_lt_ofReal_iff hε]
      have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact lt_of_le_of_lt hpow_le hN
  have h_rate1 := (hd_rate X Y r h_in_meas hr_pos hr_lim).2 h_rate2
  rcases h_rate1 with ⟨C, hC⟩
  rw [eventually_atTop] at hC
  rcases hC with ⟨N₁, hN₁⟩
  rcases exists_nat_gt C with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have hleC := hN₁ N (le_max_left _ _)
  have hEq : (r N)⁻¹ * d.dist (X N) Y = (N : ℝ) + 1 := by
    dsimp [r]
    have hdne : d.dist (X N) Y ≠ 0 := (hdist_pos N).ne'
    field_simp [hdne]
  have hN2_le : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (le_max_right _ _)
  linarith
