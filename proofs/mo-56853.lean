import OMAStatements.S_mo_56853

/-!
Proof of `OMA.S_mo_56853.main`:
Given Borel probability measures `μ, ν` on `EuclideanSpace ℝ (Fin n)` with `μ ≪ volume`,
we construct a measurable map `s` such that `μ.map s = ν`:
* If `n = 0`, `EuclideanSpace ℝ (Fin 0)` is a subsingleton, so `μ = ν` and `s = id` works.
* If `1 ≤ n`:
  1. The first coordinate projection `π₀ x = x 0` pushes `μ` to an atomless probability
     measure `μ₀` on `ℝ` (since affine hyperplanes `{x | x 0 = c}` have Haar/Lebesgue
     measure `0`, hence `μ`-measure `0`).
  2. The continuous cumulative distribution function `F t = (μ₀ (Set.Iic t)).toReal`
     pushes `μ₀` to `volume.restrict (Set.Ioc 0 1)`.
  3. Using the Borel isomorphism `e : EuclideanSpace ℝ (Fin n) ≃ᵐ ℝ` (from
     `PolishSpace.measurableEquivOfNotCountable`), let `ν₁ := ν.map e` and define its quantile
     map `Q u := sInf {t : ℝ | u ≤ (ν₁ (Set.Iic t)).toReal}` on `(0, 1)` (extended by `0`
     elsewhere). Then `Q` pushes `volume.restrict (Set.Ioc 0 1)` forward to `ν₁`, so
     `s := e.symm ∘ Q ∘ F ∘ π₀` is measurable and satisfies `μ.map s = ν`.
-/

namespace OMA.P_mo_56853

open MeasureTheory Set Filter Topology

/-- Two probability measures on a subsingleton measurable space are equal. -/
lemma eq_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ = ν := by
  ext s hs
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have huniv : s = Set.univ := by
      ext y
      simp only [Set.mem_univ, iff_true]
      rwa [Subsingleton.elim y x]
    rw [huniv, measure_univ, measure_univ]

/-- Any two probability measures on `ℝ` agreeing on all rays `Set.Iic t` are equal. -/
lemma measure_real_eq_of_Iic (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ t : ℝ, μ (Set.Iic t) = ν (Set.Iic t)) :
    μ = ν :=
  Measure.ext_of_Iic μ ν h

/-- First-coordinate projection pushes `μ ≪ volume` (when `n ≥ 1`) to a measure
on `ℝ` giving zero mass to every singleton. -/
lemma singletons_null_map_coord0 {n : ℕ} (hn : 0 < n) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (habs : μ ≪ volume) :
    ∀ c : ℝ, (μ.map (fun x : EuclideanSpace ℝ (Fin n) => x (⟨0, hn⟩ : Fin n))) {c} = 0 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let π₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => x i₀
  have hπ₀_cont : Continuous π₀ := PiLp.continuous_apply 2 _ i₀
  have hπ₀_meas : Measurable π₀ := hπ₀_cont.measurable
  intro c
  rw [Measure.map_apply hπ₀_meas (measurableSet_singleton c)]
  refine habs ?_
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    { toFun := π₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker L
  let e₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n => if i = i₀ then (1 : ℝ) else 0)
  have hLe₀ : L e₀ = 1 := by
    change (if i₀ = i₀ then (1 : ℝ) else 0) = 1
    simp
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have he₀ : e₀ ∈ W := htop ▸ Submodule.mem_top
    have : L e₀ = 0 := LinearMap.mem_ker.mp he₀
    linarith
  have hvolW : volume (W : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
    Measure.addHaar_submodule volume W hW_ne_top
  have hpre : π₀ ⁻¹' {c} = (fun x => -(c • e₀) + x) ⁻¹' (W : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
    change π₀ x = c ↔ L (-(c • e₀) + x) = 0
    rw [map_add, map_neg, map_smul, hLe₀, smul_eq_mul, mul_one]
    change π₀ x = c ↔ -c + π₀ x = 0
    constructor <;> intro h <;> linarith
  rw [hpre, measure_preimage_add volume (-(c • e₀)) (W : Set (EuclideanSpace ℝ (Fin n)))]
  exact hvolW

/-- Right-continuity of `t ↦ (μ (Set.Iic t)).toReal` for any probability measure on `ℝ`. -/
lemma tendsto_cdf_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Tendsto (fun k : ℕ => (μ (Set.Iic (t + 1 / ((k : ℝ) + 1)))).toReal)
      atTop (𝓝 (μ (Set.Iic t)).toReal) := by
  have hIic : (⋂ k : ℕ, Set.Iic (t + 1 / ((k : ℝ) + 1))) = Set.Iic t := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iic]
    constructor
    · intro hx
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hkx := hx k
      linarith
    · intro hxt k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hanti : Antitone (fun k : ℕ => Set.Iic (t + 1 / ((k : ℝ) + 1))) := by
    intro a b hab
    refine Set.Iic_subset_Iic.mpr ?_
    have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    linarith
  have hmeas : Tendsto (fun k : ℕ => μ (Set.Iic (t + 1 / ((k : ℝ) + 1))))
      atTop (𝓝 (μ (Set.Iic t))) := by
    rw [← hIic]
    exact tendsto_measure_iInter_atTop (fun k => measurableSet_Iic.nullMeasurableSet) hanti
      ⟨0, measure_ne_top μ _⟩
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hmeas

/-- Left-limit of `t ↦ (μ (Set.Iic t)).toReal` equals `(μ (Set.Iio t)).toReal`. -/
lemma tendsto_cdf_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    Tendsto (fun k : ℕ => (μ (Set.Iic (t - 1 / ((k : ℝ) + 1)))).toReal)
      atTop (𝓝 (μ (Set.Iio t)).toReal) := by
  have hIio : (⋃ k : ℕ, Set.Iic (t - 1 / ((k : ℝ) + 1))) = Set.Iio t := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨k, hk⟩
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro hxt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hxt)
      exact ⟨k, by linarith⟩
  have hmono : Monotone (fun k : ℕ => Set.Iic (t - 1 / ((k : ℝ) + 1))) := by
    intro a b hab
    refine Set.Iic_subset_Iic.mpr ?_
    have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    linarith
  have hmeas : Tendsto (fun k : ℕ => μ (Set.Iic (t - 1 / ((k : ℝ) + 1))))
      atTop (𝓝 (μ (Set.Iio t))) := by
    rw [← hIio]
    exact tendsto_measure_iUnion_atTop hmono
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hmeas

/-- Limit at `+∞` of `t ↦ (μ (Set.Iic t)).toReal` is `1`. -/
lemma tendsto_cdf_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun t : ℝ => (μ (Set.Iic t)).toReal) atTop (𝓝 1) := by
  have huniv : (⋃ k : ℕ, Set.Iic (k : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact exists_nat_ge x
  have hmono : Monotone (fun k : ℕ => Set.Iic (k : ℝ)) := fun a b hab =>
    Set.Iic_subset_Iic.mpr (by exact_mod_cast hab)
  have hseq : Tendsto (fun k : ℕ => (μ (Set.Iic (k : ℝ))).toReal) atTop (𝓝 1) := by
    have hm : Tendsto (fun k : ℕ => μ (Set.Iic (k : ℝ))) atTop (𝓝 (μ Set.univ)) := by
      rw [← huniv]
      exact tendsto_measure_iUnion_atTop hmono
    rw [measure_univ] at hm
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hm
    simpa [Function.comp_def] using hcomp
  rw [Metric.tendsto_atTop] at hseq ⊢
  intro ε hε
  obtain ⟨k, hk⟩ := hseq ε hε
  refine ⟨(k : ℝ), fun t ht => ?_⟩
  have hmon : (μ (Set.Iic (k : ℝ))).toReal ≤ (μ (Set.Iic t)).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Iic_subset_Iic.mpr ht))
  have hle1 : (μ (Set.Iic t)).toReal ≤ 1 := by
    have hmu : μ (Set.Iic t) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hmu
  have hk0 := hk k le_rfl
  rw [Real.dist_eq, abs_lt] at hk0 ⊢
  constructor <;> linarith

/-- Limit at `-∞` of `t ↦ (μ (Set.Iic t)).toReal` is `0`. -/
lemma tendsto_cdf_atBot (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun t : ℝ => (μ (Set.Iic t)).toReal) atBot (𝓝 0) := by
  have hempty : (⋂ k : ℕ, Set.Iic (-(k : ℝ))) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨k, hk⟩ := exists_nat_gt (-x)
    have hkx := hx k
    linarith
  have hanti : Antitone (fun k : ℕ => Set.Iic (-(k : ℝ))) := fun a b hab =>
    Set.Iic_subset_Iic.mpr (by exact_mod_cast Int.neg_le_neg (Int.ofNat_le.mpr hab))
  have hseq : Tendsto (fun k : ℕ => (μ (Set.Iic (-(k : ℝ)))).toReal) atTop (𝓝 0) := by
    have hm : Tendsto (fun k : ℕ => μ (Set.Iic (-(k : ℝ)))) atTop (𝓝 (μ ∅)) := by
      rw [← hempty]
      exact tendsto_measure_iInter_atTop (fun k => measurableSet_Iic.nullMeasurableSet) hanti
        ⟨0, measure_ne_top μ _⟩
    rw [measure_empty] at hm
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hm
    simpa [Function.comp_def] using hcomp
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hseq ε hε
  rw [Filter.eventually_atBot]
  refine ⟨-(k : ℝ), fun t ht => ?_⟩
  have hnonneg : 0 ≤ (μ (Set.Iic t)).toReal := ENNReal.toReal_nonneg
  have hmon : (μ (Set.Iic t)).toReal ≤ (μ (Set.Iic (-(k : ℝ)))).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Iic_subset_Iic.mpr ht))
  have hk0 := hk k le_rfl
  rw [Real.dist_eq, abs_lt] at hk0 ⊢
  constructor <;> linarith

/-- Continuity of the CDF for a probability measure on `ℝ` with null singletons. -/
lemma continuous_cdf_of_singletons_null (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hno : ∀ c : ℝ, μ {c} = 0) :
    Continuous (fun t : ℝ => (μ (Set.Iic t)).toReal) := by
  let F : ℝ → ℝ := fun t => (μ (Set.Iic t)).toReal
  have hmono : Monotone F := fun a b hab =>
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Iic_subset_Iic.mpr hab))
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hIio_eq : μ (Set.Iio t) = μ (Set.Iic t) := by
    have hsplit : Set.Iic t = Set.Iio t ∪ {t} := by ext x; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint (Set.Iio t) {t} := by simp
    rw [hsplit, measure_union hdisj (measurableSet_singleton t), hno t, add_zero]
  have hr := Metric.tendsto_atTop.mp (tendsto_cdf_right μ t) ε hε
  have hl := Metric.tendsto_atTop.mp (by simpa [hIio_eq] using tendsto_cdf_left μ t) ε hε
  obtain ⟨k₁, hk₁⟩ := hr
  obtain ⟨k₂, hk₂⟩ := hl
  let k := max k₁ k₂
  refine ⟨1 / ((k : ℝ) + 1), by positivity, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx
  have hright := hk₁ k (le_max_left k₁ k₂)
  have hleft := hk₂ k (le_max_right k₁ k₂)
  rw [Real.dist_eq] at hright hleft
  have hx_lo : t - 1 / ((k : ℝ) + 1) ≤ x := by linarith [(abs_lt.mp hx).1]
  have hx_hi : x ≤ t + 1 / ((k : ℝ) + 1) := by linarith [(abs_lt.mp hx).2]
  have hFl : F (t - 1 / ((k : ℝ) + 1)) ≤ F x := hmono hx_lo
  have hFr : F x ≤ F (t + 1 / ((k : ℝ) + 1)) := hmono hx_hi
  have hFt1 : F (t - 1 / ((k : ℝ) + 1)) ≤ F t :=
    hmono (by linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity])
  have hFt2 : F t ≤ F (t + 1 / ((k : ℝ) + 1)) :=
    hmono (by linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity])
  rw [Real.dist_eq, abs_lt]
  have hl_lt : F t - F (t - 1 / ((k : ℝ) + 1)) < ε := by
    dsimp [F]
    rw [one_div]
    linarith [(abs_lt.mp hleft).1, (abs_lt.mp hleft).2]
  have hr_lt : F (t + 1 / ((k : ℝ) + 1)) - F t < ε := by
    dsimp [F]
    linarith [(abs_lt.mp hright).1, (abs_lt.mp hright).2]
  constructor <;> linarith

/-- The CDF of a probability measure `μ₀` with null singletons pushes `μ₀` forward to
`volume.restrict (Set.Ioc 0 1)`. -/
lemma map_cdf_eq_lebesgue_Ioc (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (hno : ∀ c : ℝ, μ₀ {c} = 0) :
    μ₀.map (fun t : ℝ => (μ₀ (Set.Iic t)).toReal) = volume.restrict (Set.Ioc 0 1) := by
  let F : ℝ → ℝ := fun t => (μ₀ (Set.Iic t)).toReal
  have hF_mono : Monotone F := fun a b hab =>
    ENNReal.toReal_mono (measure_ne_top μ₀ _) (measure_mono (Set.Iic_subset_Iic.mpr hab))
  have hF_cont : Continuous F := continuous_cdf_of_singletons_null μ₀ hno
  have hF_meas : Measurable F := hF_cont.measurable
  have hF_01 : ∀ t, 0 ≤ F t ∧ F t ≤ 1 := fun t => by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hmu : μ₀ (Set.Iic t) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hmu
  have hbot : Tendsto F atBot (𝓝 0) := tendsto_cdf_atBot μ₀
  have htop : Tendsto F atTop (𝓝 1) := tendsto_cdf_atTop μ₀
  have : IsProbabilityMeasure (μ₀.map F) := Measure.isProbabilityMeasure_map hF_meas.aemeasurable
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  refine measure_real_eq_of_Iic _ _ fun u => ?_
  rw [Measure.map_apply hF_meas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  by_cases hu0 : u ≤ 0
  · have hIoc_empty : Set.Iic u ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      intro ⟨hx1, hx2, _⟩
      linarith
    rw [hIoc_empty, measure_empty]
    by_cases hu_neg : u < 0
    · have hempty : F ⁻¹' Set.Iic u = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        intro hle
        linarith [(hF_01 t).1]
      rw [hempty, measure_empty]
    · have hu_eq : u = 0 := le_antisymm hu0 (not_lt.mp hu_neg)
      rw [hu_eq]
      by_cases hne : (F ⁻¹' Set.Iic 0).Nonempty
      · have hbdd : BddAbove (F ⁻¹' Set.Iic 0) := by
          obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htop (1 / 2 : ℝ) (by norm_num)
          refine ⟨M, fun t ht => ?_⟩
          by_contra hgt
          have ht_ge : M ≤ t := (lt_of_not_ge hgt).le
          have hMt := hM t ht_ge
          rw [Real.dist_eq, abs_lt] at hMt
          have hle0 : F t ≤ 0 := ht
          linarith [hMt.1]
        let t₀ := sSup (F ⁻¹' Set.Iic 0)
        have hsub : F ⁻¹' Set.Iic 0 ⊆ Set.Iic t₀ := fun t ht => le_csSup hbdd ht
        have hF_t0 : F t₀ = 0 := by
          have hmem : t₀ ∈ F ⁻¹' Set.Iic 0 :=
            (isClosed_Iic.preimage hF_cont).csSup_mem hne hbdd
          exact le_antisymm hmem (hF_01 t₀).1
        have hle_zero : μ₀ (F ⁻¹' Set.Iic 0) ≤ 0 := by
          calc
            μ₀ (F ⁻¹' Set.Iic 0) ≤ μ₀ (Set.Iic t₀) := measure_mono hsub
            _ = ENNReal.ofReal (F t₀) := (ENNReal.ofReal_toReal (measure_ne_top μ₀ _)).symm
            _ = 0 := by simp [hF_t0]
        exact nonpos_iff_eq_zero.mp hle_zero
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  · push Not at hu0
    by_cases hu1 : 1 ≤ u
    · have huniv1 : F ⁻¹' Set.Iic u = Set.univ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact (hF_01 t).2.trans hu1
      have hsub2 : Set.Iic u ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, and_iff_right_iff_imp]
        intro ⟨_, hx⟩
        exact hx.trans hu1
      rw [huniv1, hsub2, measure_univ, Real.volume_Ioc]
      norm_num
    · push Not at hu1
      have hne : (F ⁻¹' Set.Iic u).Nonempty := by
        have hbot_ev := Metric.tendsto_nhds.mp hbot u hu0
        rw [Filter.eventually_atBot] at hbot_ev
        obtain ⟨M, hM⟩ := hbot_ev
        refine ⟨M, ?_⟩
        have hlt := hM M le_rfl
        rw [Real.dist_eq, abs_lt] at hlt
        change F M ≤ u
        linarith [hlt.2]
      have hbdd : BddAbove (F ⁻¹' Set.Iic u) := by
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htop (1 - u) (by linarith)
        refine ⟨M, fun t ht => ?_⟩
        by_contra hgt
        have hlt := hM t (lt_of_not_ge hgt).le
        rw [Real.dist_eq, abs_lt] at hlt
        have hle : F t ≤ u := ht
        linarith [hlt.1]
      let t₀ := sSup (F ⁻¹' Set.Iic u)
      have ht0_le : F t₀ ≤ u := (isClosed_Iic.preimage hF_cont).csSup_mem hne hbdd
      have hF_t0 : F t₀ = u := by
        by_contra hne_u
        have hlt : F t₀ < u := lt_of_le_of_ne ht0_le hne_u
        have hca := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := t₀))
          (u - F t₀) (by linarith)
        rcases hca with ⟨δ, hδ_pos, hδ⟩
        have hle_t1 : F (t₀ + δ / 2) ≤ u := by
          have hd := hδ (x := t₀ + δ / 2) (by
            rw [Real.dist_eq]
            simpa [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)] using half_lt_self hδ_pos)
          rw [Real.dist_eq, abs_lt] at hd
          linarith [hd.2]
        have hmem1 : t₀ + δ / 2 ∈ F ⁻¹' Set.Iic u := hle_t1
        have := le_csSup hbdd hmem1
        linarith
      have hsub1 : Set.Iio t₀ ⊆ F ⁻¹' Set.Iic u := fun t ht =>
        (hF_mono (le_of_lt ht)).trans (le_of_eq hF_t0)
      have hsub2 : F ⁻¹' Set.Iic u ⊆ Set.Iic t₀ := fun t ht => le_csSup hbdd ht
      have hIio_eq : μ₀ (Set.Iio t₀) = μ₀ (Set.Iic t₀) := by
        have hsp : Set.Iic t₀ = Set.Iio t₀ ∪ {t₀} := by ext x; simp [le_iff_lt_or_eq]
        have hdisj : Disjoint (Set.Iio t₀) {t₀} := by simp
        rw [hsp, measure_union hdisj (measurableSet_singleton t₀), hno t₀, add_zero]
      have hlhs : μ₀ (F ⁻¹' Set.Iic u) = ENNReal.ofReal u := by
        have h1 : μ₀ (Set.Iic t₀) ≤ μ₀ (F ⁻¹' Set.Iic u) :=
          hIio_eq ▸ measure_mono hsub1
        have h2 : μ₀ (F ⁻¹' Set.Iic u) ≤ μ₀ (Set.Iic t₀) := measure_mono hsub2
        have heq := le_antisymm h2 h1
        rw [heq, ← hF_t0]
        exact (ENNReal.ofReal_toReal (measure_ne_top μ₀ _)).symm
      have hrhs : volume (Set.Iic u ∩ Set.Ioc (0 : ℝ) 1) = ENNReal.ofReal u := by
        have hset : Set.Iic u ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 u := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          constructor
          · rintro ⟨h1, h2, _⟩
            exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h2, h1, h2.trans hu1.le⟩
        rw [hset, Real.volume_Ioc, sub_zero]
      rw [hlhs, hrhs]

/-- Quantile transport: any Borel probability measure `ν₁` on `ℝ` is the pushforward of
`volume.restrict (Set.Ioc 0 1)` along a measurable map `Q : ℝ → ℝ`. -/
lemma exists_measurable_pushforward_from_Ioc (ν₁ : Measure ℝ) [IsProbabilityMeasure ν₁] :
    ∃ Q : ℝ → ℝ, Measurable Q ∧ (volume.restrict (Set.Ioc (0 : ℝ) 1)).map Q = ν₁ := by
  let G : ℝ → ℝ := fun t => (ν₁ (Set.Iic t)).toReal
  have hG_mono : Monotone G := fun a b hab =>
    ENNReal.toReal_mono (measure_ne_top ν₁ _) (measure_mono (Set.Iic_subset_Iic.mpr hab))
  have hG_01 : ∀ t, 0 ≤ G t ∧ G t ≤ 1 := fun t => by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hnu : ν₁ (Set.Iic t) ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hnu
  have hbot : Tendsto G atBot (𝓝 0) := tendsto_cdf_atBot ν₁
  have htop : Tendsto G atTop (𝓝 1) := tendsto_cdf_atTop ν₁
  let Q : ℝ → ℝ := fun u => if u ∈ Set.Ioo (0 : ℝ) 1 then sInf {t : ℝ | u ≤ G t} else 0
  have hgalois : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, Q u ≤ t ↔ u ≤ G t := by
    intro u hu t
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hQ : Q u = sInf {x : ℝ | u ≤ G x} := if_pos hu
    rw [hQ]
    have hne : {x : ℝ | u ≤ G x}.Nonempty := by
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htop (1 - u) (by linarith)
      refine ⟨M, ?_⟩
      have hlt := hM M le_rfl
      rw [Real.dist_eq, abs_lt] at hlt
      change u ≤ G M
      linarith [hlt.1]
    have hbdd : BddBelow {x : ℝ | u ≤ G x} := by
      have hbot_ev := Metric.tendsto_nhds.mp hbot u hu0
      rw [Filter.eventually_atBot] at hbot_ev
      obtain ⟨M, hM⟩ := hbot_ev
      refine ⟨M, fun x hx => ?_⟩
      by_contra hlt
      have hdist := hM x (lt_of_not_ge hlt).le
      rw [Real.dist_eq, abs_lt] at hdist
      have hgx : u ≤ G x := hx
      linarith [hdist.2]
    constructor
    · intro hle
      have hseq : ∀ k : ℕ, u ≤ G (t + 1 / ((k : ℝ) + 1)) := by
        intro k
        have hlt_inf : sInf {x : ℝ | u ≤ G x} < sInf {x : ℝ | u ≤ G x} + 1 / ((k : ℝ) + 1) :=
          lt_add_of_pos_right _ (by positivity)
        obtain ⟨x, hx, hlt_x⟩ := exists_lt_of_csInf_lt hne hlt_inf
        have hx_le : x ≤ t + 1 / ((k : ℝ) + 1) := by linarith
        exact (hx : u ≤ G x).trans (hG_mono hx_le)
      exact ge_of_tendsto (tendsto_cdf_right ν₁ t) (Eventually.of_forall hseq)
    · intro hle
      exact csInf_le hbdd hle
  have hpre : ∀ t : ℝ, Q ⁻¹' Set.Iic t =
      (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (G t)) ∪ (if 0 ≤ t then (Set.Ioo (0 : ℝ) 1)ᶜ else ∅) := by
    intro t
    ext u
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff]
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · have hQ_iff := hgalois u hu t
      constructor
      · intro hq
        left
        exact ⟨hu, hQ_iff.mp hq⟩
      · rintro (⟨_, hg⟩ | hother)
        · exact hQ_iff.mpr hg
        · split_ifs at hother
          · exact absurd hu hother
          · exact False.elim hother
    · have hQ0 : Q u = 0 := if_neg hu
      rw [hQ0]
      constructor
      · intro ht0
        right
        rw [if_pos ht0]
        exact hu
      · rintro (⟨hu', _⟩ | hother)
        · exact absurd hu' hu
        · split_ifs at hother with ht0
          · exact ht0
          · exact False.elim hother
  have hQ_meas : Measurable Q := by
    refine measurable_of_Iic fun t => ?_
    rw [hpre t]
    refine (measurableSet_Ioo.inter measurableSet_Iic).union ?_
    split_ifs
    · exact measurableSet_Ioo.compl
    · exact MeasurableSet.empty
  refine ⟨Q, hQ_meas, ?_⟩
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  have : IsProbabilityMeasure ((volume.restrict (Set.Ioc (0 : ℝ) 1)).map Q) :=
    Measure.isProbabilityMeasure_map hQ_meas.aemeasurable
  refine measure_real_eq_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hQ_meas measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage hQ_meas), hpre t]
  have hIoo_ae : ∀ A : Set ℝ, MeasurableSet A →
      volume (A ∩ Set.Ioc (0 : ℝ) 1) = volume (A ∩ Set.Ioo (0 : ℝ) 1) := by
    intro A hA
    have hdiff : A ∩ Set.Ioc (0 : ℝ) 1 = (A ∩ Set.Ioo (0 : ℝ) 1) ∪ (A ∩ {1}) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_union,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxA, h0, h1⟩
        rcases lt_or_eq_of_le h1 with hlt | rfl
        · left; exact ⟨hxA, h0, hlt⟩
        · right; exact ⟨hxA, rfl⟩
      · rintro (⟨hxA, h0, h1⟩ | ⟨hxA, rfl⟩)
        · exact ⟨hxA, h0, h1.le⟩
        · exact ⟨hxA, zero_lt_one, le_rfl⟩
    have hdisj : Disjoint (A ∩ Set.Ioo (0 : ℝ) 1) (A ∩ {1}) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      have : x < 1 := h1.2.2
      have : x = 1 := h2.2
      linarith
    rw [hdiff, measure_union hdisj (hA.inter (measurableSet_singleton 1))]
    have hnull : volume (A ∩ {1}) = 0 :=
      measure_mono_null Set.inter_subset_right (measure_singleton (1 : ℝ))
    rw [hnull, add_zero]
  have hmeas_union : MeasurableSet ((Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (G t)) ∪
      (if 0 ≤ t then (Set.Ioo (0 : ℝ) 1)ᶜ else ∅)) := by
    refine (measurableSet_Ioo.inter measurableSet_Iic).union ?_
    split_ifs <;> simp [measurableSet_Ioo]
  rw [hIoo_ae _ hmeas_union]
  have hinter : ((Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (G t)) ∪
      (if 0 ≤ t then (Set.Ioo (0 : ℝ) 1)ᶜ else ∅)) ∩ Set.Ioo (0 : ℝ) 1 =
      Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (G t) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioo, Set.mem_Iic]
    constructor
    · rintro ⟨(⟨hx1, hx2⟩ | hother), hx3⟩
      · exact ⟨hx1, hx2⟩
      · split_ifs at hother
        · exact absurd hx3 hother
        · exact False.elim hother
    · rintro ⟨hx1, hx2⟩
      exact ⟨Or.inl ⟨hx1, hx2⟩, hx1⟩
  rw [hinter]
  have hvol : volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (G t)) = ENNReal.ofReal (G t) := by
    rcases (hG_01 t) with ⟨h0, h1⟩
    by_cases h1eq : G t = 1
    · have hsub : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (G t) = Set.Ioo 0 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, and_iff_left_iff_imp]
        intro ⟨_, hx⟩
        linarith
      rw [hsub, h1eq, Real.volume_Ioo]
      norm_num
    · have hlt1 : G t < 1 := lt_of_le_of_ne h1 h1eq
      have hsub : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (G t) = Set.Ioc 0 (G t) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
        constructor
        · rintro ⟨⟨h0x, _⟩, hxG⟩
          exact ⟨h0x, hxG⟩
        · rintro ⟨h0x, hxG⟩
          exact ⟨⟨h0x, hxG.trans_lt hlt1⟩, hxG⟩
      rw [hsub, Real.volume_Ioc, sub_zero]
  rw [hvol]
  dsimp [G]
  exact ENNReal.ofReal_toReal (measure_ne_top ν₁ _)

end OMA.P_mo_56853

/-- Solution to `OMA.S_mo_56853.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_56853.main := by
  intro n μ ν _ _ _ _ _ _ _ _ _ habs
  by_cases hn : n = 0
  · subst hn
    exact ⟨id, measurable_id, by simpa using OMA.P_mo_56853.eq_of_subsingleton μ ν⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let i₀ : Fin n := ⟨0, hn_pos⟩
    have hunc : Uncountable (EuclideanSpace ℝ (Fin n)) := by
      have hinj : Function.Injective (fun r : ℝ =>
          (WithLp.toLp 2 (fun _ : Fin n => r) : EuclideanSpace ℝ (Fin n))) := by
        intro a b hab
        have h0 := congrFun (congrArg WithLp.ofLp hab) i₀
        simpa using h0
      exact hinj.uncountable
    let e : EuclideanSpace ℝ (Fin n) ≃ᵐ ℝ :=
      PolishSpace.measurableEquivOfNotCountable
        (α := EuclideanSpace ℝ (Fin n)) (β := ℝ)
        hunc.not_countable Uncountable.not_countable
    let π₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => x i₀
    let μ₀ : MeasureTheory.Measure ℝ := μ.map π₀
    have hπ₀_meas : Measurable π₀ := (PiLp.continuous_apply 2 _ i₀).measurable
    have hprob_μ₀ : MeasureTheory.IsProbabilityMeasure μ₀ :=
      MeasureTheory.Measure.isProbabilityMeasure_map hπ₀_meas.aemeasurable
    have hno : ∀ c : ℝ, μ₀ {c} = 0 := OMA.P_mo_56853.singletons_null_map_coord0 hn_pos μ habs
    let F : ℝ → ℝ := fun t => (μ₀ (Set.Iic t)).toReal
    have hF_meas : Measurable F :=
      (OMA.P_mo_56853.continuous_cdf_of_singletons_null μ₀ hno).measurable
    have hF_map : μ₀.map F = MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1) :=
      OMA.P_mo_56853.map_cdf_eq_lebesgue_Ioc μ₀ hno
    let ν₁ : MeasureTheory.Measure ℝ := ν.map e
    have hprob_ν₁ : MeasureTheory.IsProbabilityMeasure ν₁ :=
      MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
    obtain ⟨Q, hQ_meas, hQ_map⟩ :=
      OMA.P_mo_56853.exists_measurable_pushforward_from_Ioc ν₁
    let s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := e.symm ∘ Q ∘ F ∘ π₀
    refine ⟨s, e.symm.measurable.comp (hQ_meas.comp (hF_meas.comp hπ₀_meas)), ?_⟩
    calc
      μ.map s = (((μ.map π₀).map F).map Q).map e.symm := by
        dsimp [s]
        rw [← MeasureTheory.Measure.map_map e.symm.measurable (hQ_meas.comp (hF_meas.comp hπ₀_meas)),
          ← MeasureTheory.Measure.map_map hQ_meas (hF_meas.comp hπ₀_meas),
          ← MeasureTheory.Measure.map_map hF_meas hπ₀_meas]
      _ = ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)).map Q).map e.symm := by
        rw [show μ.map π₀ = μ₀ from rfl, hF_map]
      _ = ν₁.map e.symm := by rw [hQ_map]
      _ = ν := by
        dsimp [ν₁]
        rw [MeasureTheory.Measure.map_map e.symm.measurable e.measurable]
        simp
