import OMAStatements.S_mo_328622
import Mathlib

/-! Part 1: couple each `μ i` with a standard Gaussian almost optimally, take the product of the
couplings and push it forward by the two normalized sums; the second marginal is again a standard
Gaussian (sum of independent Gaussians), and the triangle inequality bounds the cost.
Part 2: take all `μ i` equal to the Dirac mass at 0 and `n > C ^ 2`. -/

open MeasureTheory ProbabilityTheory Finset

namespace OMA.P328622

open OMA.S_mo_328622

lemma cost_nonneg (p : ℝ × ℝ) : 0 ≤ cost p := abs_nonneg _

lemma cost_cont : Continuous cost := continuous_abs.comp (continuous_fst.sub continuous_snd)

lemma costs_bdd (μ ν : Measure ℝ) : BddBelow (costs μ ν) := by
  refine ⟨0, ?_⟩
  rintro r ⟨γ, -, -, -, rfl⟩
  exact integral_nonneg cost_nonneg

lemma gauss_sum_aux (n : ℕ) (s : Finset (Fin n)) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (∑ j ∈ s, fun x : Fin n → ℝ => x j) =
      gaussianReal 0 (s.card : NNReal) := by
  set P := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hind : iIndepFun (fun i (x : Fin n → ℝ) => x i) P :=
    iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 1) (X := fun _ (y : ℝ) => y)
      (fun _ => aemeasurable_id)
  have hmeas : ∀ i : Fin n, Measurable (fun x : Fin n → ℝ => x i) := fun i => measurable_pi_apply i
  have hlaw : ∀ i : Fin n, P.map (fun x : Fin n → ℝ => x i) = gaussianReal 0 1 :=
    fun i => (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, gaussianReal_zero_var]
    have : (0 : (Fin n → ℝ) → ℝ) = fun _ => (0 : ℝ) := rfl
    rw [this, Measure.map_const]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_comm, Finset.card_insert_of_notMem ha]
    have hI := hind.indepFun_finsetSum_of_notMem hmeas ha
    rw [gaussianReal_add_gaussianReal_of_indepFun hI ih (hlaw a)]
    congr 1
    · simp
    · push_cast; ring

lemma gauss_sum (n : ℕ) (hn : 0 < n) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
      (fun x : Fin n → ℝ => (∑ i, x i) / Real.sqrt n) = gaussianReal 0 1 := by
  have h1 := gauss_sum_aux n Finset.univ
  have hfun : (fun x : Fin n → ℝ => (∑ i, x i) / Real.sqrt n) =
      (fun y => y / Real.sqrt n) ∘ (∑ j ∈ Finset.univ, fun x : Fin n → ℝ => x j) := by
    ext x; simp [Finset.sum_apply]
  rw [hfun, ← Measure.map_map (f := ∑ j ∈ Finset.univ, fun x : Fin n → ℝ => x j)
    (g := fun y : ℝ => y / Real.sqrt n) (measurable_id.div_const _)
    (by
      rw [show (∑ j ∈ Finset.univ, fun x : Fin n → ℝ => x j) = fun x => ∑ j, x j from by
        ext x; simp [Finset.sum_apply]]
      exact Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)), h1,
    gaussianReal_map_div_const]
  congr 1
  · simp
  · ext
    simp only [Finset.card_univ, Fintype.card_fin, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_mk, NNReal.coe_one]
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

lemma part2 : ∀ (D : Measure ℝ → Measure ℝ → ℝ),
      (∀ μ ν, μ ≠ ν → 0 < D μ ν) → ∀ C : ℝ,
      ∃ (n : ℕ) (_ : 0 < n) (μ : Fin n → Measure ℝ),
        (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ i, (∫ x, x ∂μ i) = 0) ∧
        D (normalizedLaw μ) (gaussianReal 0 1) >
          C * (⨆ i, D (μ i) (gaussianReal 0 1)) / Real.sqrt n := by
  intro D hD C
  have hne : (Measure.dirac (0:ℝ)) ≠ gaussianReal 0 1 := by
    intro h
    have h1 := congrArg (fun m : Measure ℝ => m {0}) h
    simp only [Measure.dirac_apply_of_mem (Set.mem_singleton (0:ℝ))] at h1
    haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [measure_singleton] at h1
    exact one_ne_zero h1
  set d := D (Measure.dirac 0) (gaussianReal 0 1) with hd
  have hdpos : 0 < d := hD _ _ hne
  set n : ℕ := Nat.ceil (C ^ 2) + 1 with hn
  have hn0 : 0 < n := Nat.succ_pos _
  refine ⟨n, hn0, fun _ => Measure.dirac 0, fun _ => inferInstance, fun _ => by simp, ?_⟩
  have hlaw : normalizedLaw (fun _ : Fin n => Measure.dirac (0:ℝ)) = Measure.dirac 0 := by
    unfold normalizedLaw
    have hpi : Measure.pi (fun _ : Fin n => Measure.dirac (0:ℝ)) = Measure.dirac (fun _ => 0) := by
      refine Measure.pi_eq (fun s hs => ?_)
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
      simp only [Measure.dirac_apply' _ (hs _)]
      by_cases h : ∀ i, (0:ℝ) ∈ s i
      · have h' : (fun _ : Fin n => (0:ℝ)) ∈ Set.univ.pi s := by simpa [Set.mem_univ_pi] using h
        simp [Set.indicator_of_mem h', Set.indicator_of_mem (h _)]
      · push Not at h
        obtain ⟨i, hi⟩ := h
        have h' : (fun _ : Fin n => (0:ℝ)) ∉ Set.univ.pi s := by
          simp only [Set.mem_univ_pi, not_forall]; exact ⟨i, hi⟩
        rw [Set.indicator_of_notMem h', eq_comm]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi])
    rw [hpi, Measure.map_dirac' ((Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).div_const _)]
    simp
  rw [hlaw]
  haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  rw [ciSup_const, ← hd]
  have hsq : C < Real.sqrt n := by
    have h1 : C ^ 2 < (n : ℝ) := by
      rw [hn]; push_cast
      linarith [Nat.le_ceil (C ^ 2)]
    calc C ≤ |C| := le_abs_self C
      _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
      _ < Real.sqrt n := Real.sqrt_lt_sqrt (sq_nonneg _) h1
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
  rw [gt_iff_lt, div_lt_iff₀ hs]
  nlinarith

end OMA.P328622

open OMA.P328622 OMA.S_mo_328622 in
theorem OMA.solution : type_of% @OMA.S_mo_328622.main := by
  refine ⟨?_, part2⟩
  intro n hn μ _ hne
  set N := gaussianReal 0 1 with hN
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_of_forall_pos_le_add
  intro δ hδ
  set ε : ℝ := δ * Real.sqrt n / n with hεdef
  have hε : 0 < ε := by positivity
  have hex : ∀ i, ∃ r ∈ costs (μ i) N, r < wassersteinOne (μ i) N + ε :=
    fun i => Real.lt_sInf_add_pos (hne i) hε
  choose r hr hrlt using hex
  have hcpl : ∀ i, ∃ γ : Measure (ℝ × ℝ), γ.map Prod.fst = μ i ∧ γ.map Prod.snd = N ∧
      Integrable cost γ ∧ (∫ p, cost p ∂γ) = r i := fun i => hr i
  choose γ hγ1 hγ2 hγ3 hγ4 using hcpl
  have hγprob : ∀ i, IsProbabilityMeasure (γ i) := by
    intro i
    constructor
    have := congrArg (fun m : Measure ℝ => m Set.univ) (hγ1 i)
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
    rw [this]; exact measure_univ
  set Γ := Measure.pi γ with hΓ
  set Φ : (Fin n → ℝ × ℝ) → ℝ × ℝ :=
    fun w => ((∑ i, (w i).1) / Real.sqrt n, (∑ i, (w i).2) / Real.sqrt n) with hΦ
  have hΦm : Measurable Φ := by
    refine Measurable.prodMk ?_ ?_
    · exact (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).fst)).div_const _
    · exact (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).snd)).div_const _
  have hS : Measurable (fun x : Fin n → ℝ => (∑ i, x i) / Real.sqrt n) :=
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).div_const _
  have hm1 : (Γ.map Φ).map Prod.fst = normalizedLaw μ := by
    rw [Measure.map_map measurable_fst hΦm]
    have : Prod.fst ∘ Φ = (fun x : Fin n → ℝ => (∑ i, x i) / Real.sqrt n) ∘
        (fun w : Fin n → ℝ × ℝ => fun i => (w i).1) := rfl
    rw [this, ← Measure.map_map hS (measurable_pi_lambda _ (fun i => (measurable_pi_apply i).fst)),
      hΓ, Measure.pi_map_pi (fun i => measurable_fst.aemeasurable)]
    simp only [hγ1]
    rfl
  have hm2 : (Γ.map Φ).map Prod.snd = N := by
    rw [Measure.map_map measurable_snd hΦm]
    have : Prod.snd ∘ Φ = (fun x : Fin n → ℝ => (∑ i, x i) / Real.sqrt n) ∘
        (fun w : Fin n → ℝ × ℝ => fun i => (w i).2) := rfl
    rw [this, ← Measure.map_map hS (measurable_pi_lambda _ (fun i => (measurable_pi_apply i).snd)),
      hΓ, Measure.pi_map_pi (fun i => measurable_snd.aemeasurable)]
    simp only [hγ2]
    exact gauss_sum n hn
  have hevl : ∀ i, Γ.map (fun w => w i) = γ i := fun i => (measurePreserving_eval γ i).map_eq
  have hcomp_int : ∀ i, Integrable (fun w : Fin n → ℝ × ℝ => cost (w i)) Γ := by
    intro i
    have := hγ3 i
    rw [← hevl i] at this
    exact this.comp_measurable (measurable_pi_apply i)
  have hbound_int : Integrable (fun w : Fin n → ℝ × ℝ => (∑ i, cost (w i)) / Real.sqrt n) Γ :=
    (integrable_finsetSum _ (fun i _ => hcomp_int i)).div_const _
  have hpt : ∀ w, cost (Φ w) ≤ (∑ i, cost (w i)) / Real.sqrt n := by
    intro w
    simp only [cost, hΦ]
    rw [← sub_div, abs_div, abs_of_pos hs, ← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hs.le
  have hint : Integrable (fun w => cost (Φ w)) Γ := by
    refine hbound_int.mono' (cost_cont.measurable.comp hΦm).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cost_nonneg _)]; exact hpt w)
  have hintm : Integrable cost (Γ.map Φ) :=
    (integrable_map_measure cost_cont.aestronglyMeasurable hΦm.aemeasurable).2 hint
  have hmem : (∫ p, cost p ∂(Γ.map Φ)) ∈ costs (normalizedLaw μ) N :=
    ⟨Γ.map Φ, hm1, hm2, hintm, rfl⟩
  have hle1 : wassersteinOne (normalizedLaw μ) N ≤ ∫ p, cost p ∂(Γ.map Φ) :=
    csInf_le (costs_bdd _ _) hmem
  have hle2 : (∫ p, cost p ∂(Γ.map Φ)) ≤ (∑ i, r i) / Real.sqrt n := by
    rw [integral_map hΦm.aemeasurable cost_cont.aestronglyMeasurable]
    refine (integral_mono hint hbound_int hpt).trans (le_of_eq ?_)
    rw [integral_div, integral_finsetSum _ (fun i _ => hcomp_int i)]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hγ4 i, ← hevl i, integral_map (measurable_pi_apply i).aemeasurable
      cost_cont.aestronglyMeasurable]
  have hle3 : (∑ i, r i) ≤ (∑ i, wassersteinOne (μ i) N) + n * ε := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hrlt i).le)
    rw [Finset.sum_add_distrib] at this
    simpa using this
  have hfin : n * ε / Real.sqrt n = δ := by
    rw [hεdef]
    field_simp
  calc wassersteinOne (normalizedLaw μ) N ≤ (∑ i, r i) / Real.sqrt n := hle1.trans hle2
    _ ≤ ((∑ i, wassersteinOne (μ i) N) + n * ε) / Real.sqrt n :=
        div_le_div_of_nonneg_right hle3 hs.le
    _ = (∑ i, wassersteinOne (μ i) N) / Real.sqrt n + δ := by rw [add_div, hfin]
