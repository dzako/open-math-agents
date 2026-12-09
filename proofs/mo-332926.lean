import OMAStatements.S_mo_332926

/-!
# Proof for MathOverflow 332926

Proves `OMA.S_mo_332926.main`: if `μ` is supported on a finite set `S` of isolated points
at each of which the limit probability measure `ν` assigns positive mass, then
`klDiv μ (νs n) → klDiv μ ν` whenever `νs n → ν` weakly.
For each `x ∈ S`, `{x}` is clopen (`{x}` is open by assumption and closed since `K` is
metrizable), so `Set.indicator {x} 1` is bounded continuous and weak convergence yields
`(νs n).real {x} → ν.real {x}`. Eventually `(νs n) {x} > 0` for all `x ∈ S`, reducing
`klDiv` to the finite sum `ENNReal.ofReal (∑ x ∈ S, μ.real {x} * log (μ.real {x} / η.real {x}))`.
-/

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

private lemma setIntegral_finset_eq_sum {K : Type*} [MeasurableSpace K] [MeasurableSingletonClass K]
    (μ : Measure K) [IsFiniteMeasure μ] (T : Finset K) (f : K → ℝ) :
    IntegrableOn f (↑T : Set K) μ ∧
      ∫ x in (↑T : Set K), f x ∂μ = ∑ x ∈ T, μ.real {x} * f x := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp [integrableOn_empty]
  | insert a T ha ih =>
    have hdisj : Disjoint ({a} : Set K) (↑T : Set K) := Set.disjoint_singleton_left.mpr ha
    have hint_a : IntegrableOn f {a} μ := integrableOn_singleton
    have hset : (↑(insert a T) : Set K) = ({a} : Set K) ∪ (↑T : Set K) := by simp
    refine ⟨?_, ?_⟩
    · rw [hset]
      exact hint_a.union ih.1
    · rw [hset, setIntegral_union hdisj T.finite_toSet.measurableSet hint_a ih.1,
        integral_singleton, smul_eq_mul, ih.2, Finset.sum_insert ha]

private lemma klDiv_eq_sum_of_finite_support {K : Type*} [MeasurableSpace K]
    [MeasurableSingletonClass K] (μ η : Measure K)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (S : Finset K) (hμS : μ (↑S : Set K)ᶜ = 0) (hηS : ∀ x ∈ S, 0 < η {x}) :
    klDiv μ η = ENNReal.ofReal (∑ x ∈ S, μ.real {x} * Real.log (μ.real {x} / η.real {x})) := by
  have h_ac : μ ≪ η := by
    refine Measure.AbsolutelyContinuous.mk fun A _ hηA => ?_
    have hsub : A ⊆ (↑S : Set K)ᶜ := by
      intro x hxA hxS
      have hle : η {x} ≤ η A := measure_mono (Set.singleton_subset_iff.mpr hxA)
      have hpos := hηS x hxS
      rw [hηA] at hle
      exact absurd hle (not_le.mpr hpos)
    exact measure_mono_null hsub hμS
  have hrn : ∀ x ∈ S, (μ.rnDeriv η x).toReal = μ.real {x} / η.real {x} := by
    intro x hx
    have hset := Measure.setLIntegral_rnDeriv h_ac {x}
    rw [Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac' _ (Measure.measurable_rnDeriv _ _), smul_eq_mul] at hset
    have hreal := congrArg ENNReal.toReal hset
    rw [ENNReal.toReal_mul] at hreal
    have hη_pos : 0 < η.real {x} := ENNReal.toReal_pos (hηS x hx).ne' (measure_ne_top η {x})
    change η.real {x} * (μ.rnDeriv η x).toReal = μ.real {x} at hreal
    exact eq_div_of_mul_eq hη_pos.ne' (by linarith)
  have hμ_eq : μ = μ.restrict (↑S : Set K) := by
    have h := (Measure.restrict_add_restrict_compl (μ := μ) (S.finite_toSet.measurableSet)).symm
    rw [Measure.restrict_eq_zero.mpr hμS, add_zero] at h
    exact h
  have hspec := setIntegral_finset_eq_sum μ S (llr μ η)
  have h_int : Integrable (llr μ η) μ := by
    nth_rw 2 [hμ_eq]
    exact hspec.1
  have h_int_val : ∫ x, llr μ η x ∂μ = ∑ x ∈ S, μ.real {x} * Real.log (μ.real {x} / η.real {x}) := by
    calc
      ∫ x, llr μ η x ∂μ = ∫ x in (↑S : Set K), llr μ η x ∂μ := by nth_rw 1 [hμ_eq]
      _ = ∑ x ∈ S, μ.real {x} * llr μ η x := hspec.2
      _ = ∑ x ∈ S, μ.real {x} * Real.log (μ.real {x} / η.real {x}) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [llr_def]
        dsimp only
        rw [hrn x hx]
  rw [klDiv_of_ac_of_integrable h_ac h_int, h_int_val]
  simp [measureReal_def]

/-- Weak continuity of KL divergence when the first argument is finitely supported on isolated
points where the limit measure has positive mass. -/
theorem OMA.solution : type_of% @OMA.S_mo_332926.main := by
  intro K _ _ _ _ _ μ ν S hμS hS νs hνs
  have hν_pos_enn : ∀ x ∈ S, 0 < (ν : Measure K) {x} := fun x hx => by
    simpa [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      ENNReal.coe_pos.mpr (hS x hx).2
  have h_tend_real : ∀ x ∈ S,
      Tendsto (fun n => (νs n : Measure K).real {x}) atTop (𝓝 ((ν : Measure K).real {x})) := by
    intro x hx
    have hcl : IsClosed ({x} : Set K) := isClosed_singleton
    have hop : IsOpen ({x} : Set K) := (hS x hx).1
    have hcont : Continuous (Set.indicator ({x} : Set K) fun _ => (1 : ℝ)) := by
      rw [continuous_iff_isClosed]
      intro s _
      change IsClosed (Set.indicator ({x} : Set K) (fun _ => (1 : ℝ)) ⁻¹' s)
      by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s
      · convert isClosed_univ; ext y; by_cases hy : y = x <;> simp [hy, h1, h0]
      · convert hcl; ext y; by_cases hy : y = x <;> simp [hy, h1, h0]
      · convert hop.isClosed_compl; ext y; by_cases hy : y = x <;> simp [hy, h1, h0]
      · convert isClosed_empty; ext y; by_cases hy : y = x <;> simp [hy, h1, h0]
    let fx : BoundedContinuousFunction K ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩
    have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hνs) fx
    simp only [fx, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
      integral_indicator (MeasurableSet.singleton x), setIntegral_const, smul_eq_mul, mul_one] at hint
    exact hint
  have h_ev_pos : ∀ᶠ n in atTop, ∀ x ∈ S, 0 < (νs n : Measure K) {x} := by
    rw [Finset.eventually_all]
    intro x hx
    have hν_pos : 0 < (ν : Measure K).real {x} :=
      ENNReal.toReal_pos (hν_pos_enn x hx).ne' (measure_ne_top (ν : Measure K) {x})
    filter_upwards [(h_tend_real x hx).eventually (Ioi_mem_nhds hν_pos)] with n hn
    by_contra hle
    have h0 : (νs n : Measure K) {x} = 0 := le_antisymm (not_lt.mp hle) bot_le
    have hr0 : (νs n : Measure K).real {x} = 0 := by simp [measureReal_def, h0]
    linarith
  let F : ProbabilityMeasure K → ℝ := fun η =>
    ∑ x ∈ S, (μ : Measure K).real {x} * Real.log ((μ : Measure K).real {x} / (η : Measure K).real {x})
  have h_kl_ν : klDiv (μ : Measure K) (ν : Measure K) = ENNReal.ofReal (F ν) :=
    klDiv_eq_sum_of_finite_support μ ν S hμS hν_pos_enn
  have h_kl_ev : ∀ᶠ n in atTop, klDiv (μ : Measure K) (νs n : Measure K) = ENNReal.ofReal (F (νs n)) := by
    filter_upwards [h_ev_pos] with n hn
    exact klDiv_eq_sum_of_finite_support μ (νs n) S hμS hn
  have h_tend_F : Tendsto (fun n => F (νs n)) atTop (𝓝 (F ν)) := by
    refine tendsto_finsetSum S fun x hx => ?_
    by_cases hμx : (μ : Measure K).real {x} = 0
    · simp [hμx]
    · have hν_pos : 0 < (ν : Measure K).real {x} :=
        ENNReal.toReal_pos (hν_pos_enn x hx).ne' (measure_ne_top (ν : Measure K) {x})
      have hdiv : Tendsto (fun n => (μ : Measure K).real {x} / (νs n : Measure K).real {x})
          atTop (𝓝 ((μ : Measure K).real {x} / (ν : Measure K).real {x})) :=
        tendsto_const_nhds.div (h_tend_real x hx) hν_pos.ne'
      have hdiv_ne : (μ : Measure K).real {x} / (ν : Measure K).real {x} ≠ 0 :=
        div_ne_zero hμx hν_pos.ne'
      exact tendsto_const_nhds.mul ((Real.continuousAt_log hdiv_ne).tendsto.comp hdiv)
  have h_tend_ofReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_tend_F
  rw [h_kl_ν]
  exact h_tend_ofReal.congr' (h_kl_ev.mono fun _ h => h.symm)
