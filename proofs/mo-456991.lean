import OMAStatements.S_mo_456991

/-!
Disproof of `OMA.S_mo_456991.main`:
All three KR-compactness statements fail:
1. Locally compact case (`X = ℝ`, base point `0`): take `u n = (1 / (2*(n+1))) • (δ_{n+1} - δ_0)`.
   Each `u n` belongs to `M 0` (balanced, Radon, total variation `1/(n+1) ≤ 1`, first moment `1/2 ≤ 1`).
   For any `μ ∈ M 0`, finite first moment forces `∫_{|x| ≥ K} |x| d|μ| < 1/8` for some `K ≥ 1`, so
   pairing against `f(x) = max 0 (x - K)` gives `KR 0 (u n - μ) ≥ 1/8` for `n + 1 ≥ 2*K`.
2. Banach unit-ball and Banach-space cases (`E = ℓ²(ℕ)`): take `u n = (1/2) • (δ_{e_n} - δ_0)` where
   `e_n = lp.single 2 n 1` has `‖e_n‖ = 1` and `1 ≤ ‖e_n - e_m‖` for `n ≠ m`. Pairing `u (φ k) - u (φ (k+1))`
   against `f(x) = dist x y - dist 0 y` (`y = e_{φ(k+1)}`) bounds `1/2 ≤ sInt < 2/5`.
-/

namespace OMA.Proof_mo_456991

open MeasureTheory Filter Topology OMA.S_mo_456991

private noncomputable def dipole {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : X) (hab : a ≠ b) (c : ℝ) : SignedMeasure X :=
  let p : Measure X := ENNReal.ofReal c • Measure.dirac a
  let q : Measure X := ENNReal.ofReal c • Measure.dirac b
  have : IsFiniteMeasure p := ⟨by simp [p]⟩
  have : IsFiniteMeasure q := ⟨by simp [q]⟩
  have hms : Measure.MutuallySingular p q := by
    refine ⟨{b}, MeasurableSet.singleton b, ?_, ?_⟩
    · simp [p, hab]
    · simp [q]
  (⟨p, q, hms⟩ : JordanDecomposition X).toSignedMeasure

private theorem dipole_posPart {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : X) (hab : a ≠ b) (c : ℝ) :
    (dipole a b hab c).toJordanDecomposition.posPart = ENNReal.ofReal c • Measure.dirac a := by
  dsimp only [dipole]
  rw [SignedMeasure.toJordanDecomposition_eq rfl]

private theorem dipole_negPart {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : X) (hab : a ≠ b) (c : ℝ) :
    (dipole a b hab c).toJordanDecomposition.negPart = ENNReal.ofReal c • Measure.dirac b := by
  dsimp only [dipole]
  rw [SignedMeasure.toJordanDecomposition_eq rfl]

private theorem dipole_totalVariation {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : X) (hab : a ≠ b) (c : ℝ) :
    (dipole a b hab c).totalVariation =
      ENNReal.ofReal c • Measure.dirac a + ENNReal.ofReal c • Measure.dirac b := by
  rw [SignedMeasure.totalVariation, dipole_posPart, dipole_negPart]

private theorem innerRegular_dirac_pair {X : Type} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (a b : X) (p q : ENNReal) :
    (p • Measure.dirac a + q • Measure.dirac b).InnerRegular := by
  refine ⟨fun U _ r hr => ?_⟩
  refine ⟨U ∩ {a, b}, Set.inter_subset_left, ?_, ?_⟩
  · exact (Set.Finite.subset (Set.toFinite {a, b}) Set.inter_subset_right).isCompact
  · have ha : Measure.dirac a (U ∩ {a, b}) = Measure.dirac a U := by
      simp only [Measure.dirac_apply]
      by_cases hx : a ∈ U <;> simp [hx]
    have hb : Measure.dirac b (U ∩ {a, b}) = Measure.dirac b U := by
      simp only [Measure.dirac_apply]
      by_cases hx : b ∈ U <;> simp [hx]
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ha, hb]
    exact hr

private theorem dipole_mem_M {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (x₀ a : X) (ha : a ≠ x₀) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : 2 * c ≤ 1)
    (hmom : c * dist a x₀ ≤ 1) :
    dipole a x₀ ha c ∈ M x₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dipole_totalVariation]
    exact innerRegular_dirac_pair a x₀ _ _
  · dsimp only [dipole, JordanDecomposition.toSignedMeasure]
    rw [sub_apply, Measure.toSignedMeasure_apply, Measure.toSignedMeasure_apply]
    simp [MeasurableSet.univ, ENNReal.toReal_ofReal hc0]
  · rw [dipole_totalVariation]
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← two_mul, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_one.mpr hc1
  · rw [dipole_totalVariation, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac, dist_self, ENNReal.ofReal_zero]
    simp only [smul_eq_mul, mul_zero, add_zero]
    rw [← ENNReal.ofReal_mul hc0]
    exact ENNReal.ofReal_le_one.mpr hmom

private theorem sInt_dipole {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : X) (hab : a ≠ b) (c : ℝ) (hc0 : 0 ≤ c) (f : X → ℝ) :
    sInt (dipole a b hab c) f = c * f a - c * f b := by
  rw [sInt, dipole_posPart, dipole_negPart, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hc0, smul_eq_mul, smul_eq_mul]

private theorem sInt_neg {X : Type} [MeasurableSpace X] (μ : SignedMeasure X) (f : X → ℝ) :
    sInt μ (-f) = -sInt μ f := by
  simp only [sInt, Pi.neg_apply, integral_neg]
  ring

private theorem signedMeasure_apply_eq {X : Type} [MeasurableSpace X] (σ : SignedMeasure X)
    {s : Set X} (hs : MeasurableSet s) :
    σ s = (σ.toJordanDecomposition.posPart s).toReal -
      (σ.toJordanDecomposition.negPart s).toReal := by
  conv_lhs => rw [← SignedMeasure.toSignedMeasure_toJordanDecomposition σ]
  dsimp only [JordanDecomposition.toSignedMeasure]
  rw [sub_apply, Measure.toSignedMeasure_apply, Measure.toSignedMeasure_apply,
    if_pos hs, if_pos hs]
  rfl

private theorem lip_integrable_of_mem_M {X : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {x₀ : X} {μ : SignedMeasure X} (hμ : μ ∈ M x₀)
    {f : X → ℝ} (hfLip : LipschitzWith 1 f) (hf0 : f x₀ = 0) :
    Integrable f μ.toJordanDecomposition.posPart ∧
      Integrable f μ.toJordanDecomposition.negPart := by
  have hmom : ∫⁻ x, ENNReal.ofReal (dist x x₀) ∂μ.totalVariation ≤ 1 := hμ.2.2.2
  have hbound : ∀ x : X, ‖f x‖ ≤ dist x x₀ := by
    intro x
    have h1 := hfLip.dist_le_mul x x₀
    rw [NNReal.coe_one, one_mul, hf0, Real.dist_eq, sub_zero] at h1
    simpa [Real.norm_eq_abs] using h1
  have hpos_le : μ.toJordanDecomposition.posPart ≤ μ.totalVariation := by
    rw [Measure.le_iff]
    intro s _
    rw [SignedMeasure.totalVariation, Measure.coe_add, Pi.add_apply]
    exact le_self_add
  have hneg_le : μ.toJordanDecomposition.negPart ≤ μ.totalVariation := by
    rw [Measure.le_iff]
    intro s _
    rw [SignedMeasure.totalVariation, Measure.coe_add, Pi.add_apply]
    exact le_add_self
  have hint_tv : Integrable f μ.totalVariation := by
    refine ⟨hfLip.continuous.aestronglyMeasurable, ?_⟩
    have hlt : ∫⁻ x, ENNReal.ofReal (dist x x₀) ∂μ.totalVariation < ⊤ :=
      lt_of_le_of_lt hmom ENNReal.one_lt_top
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hlt
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hbound x)
  exact ⟨hint_tv.mono_measure hpos_le, hint_tv.mono_measure hneg_le⟩

private theorem sInt_sub {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {x₀ : X} {ν μ : SignedMeasure X} (hν : ν ∈ M x₀) (hμ : μ ∈ M x₀)
    {f : X → ℝ} (hfLip : LipschitzWith 1 f) (hf0 : f x₀ = 0) :
    sInt (ν - μ) f = sInt ν f - sInt μ f := by
  let σ := ν - μ
  have hσpos : σ.toJordanDecomposition.posPart ≤
      ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart := by
    rw [Measure.le_iff]
    intro s hs
    obtain ⟨P, hPm, hPpos, hPneg⟩ := σ.toJordanDecomposition.mutuallySingular
    have hsub : σ.toJordanDecomposition.posPart s =
        σ.toJordanDecomposition.posPart (s ∩ Pᶜ) := by
      have hm := measure_inter_add_sdiff s hPm.compl (μ := σ.toJordanDecomposition.posPart)
      rw [← hm]
      have hd : σ.toJordanDecomposition.posPart (s \ Pᶜ) = 0 :=
        measure_mono_null (fun x hx => by simp only [Set.mem_sdiff, Set.mem_compl_iff, not_not] at hx; exact hx.2) hPpos
      rw [hd, add_zero]
    rw [hsub]
    have hneg0 : σ.toJordanDecomposition.negPart (s ∩ Pᶜ) = 0 :=
      measure_mono_null Set.inter_subset_right hPneg
    have hsP : MeasurableSet (s ∩ Pᶜ) := hs.inter hPm.compl
    have htoReal : (σ.toJordanDecomposition.posPart (s ∩ Pᶜ)).toReal = σ (s ∩ Pᶜ) := by
      rw [signedMeasure_apply_eq σ hsP, hneg0, ENNReal.toReal_zero, sub_zero]
    have hσ_eq : σ (s ∩ Pᶜ) = ν (s ∩ Pᶜ) - μ (s ∩ Pᶜ) :=
      sub_apply ν μ (s ∩ Pᶜ)
    rw [signedMeasure_apply_eq ν hsP, signedMeasure_apply_eq μ hsP] at hσ_eq
    have hle_real : (σ.toJordanDecomposition.posPart (s ∩ Pᶜ)).toReal ≤
        ((ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart) s).toReal := by
      rw [htoReal, hσ_eq, Measure.coe_add, Pi.add_apply,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have h1 : (ν.toJordanDecomposition.posPart (s ∩ Pᶜ)).toReal ≤
          (ν.toJordanDecomposition.posPart s).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
      have h2 : (μ.toJordanDecomposition.negPart (s ∩ Pᶜ)).toReal ≤
          (μ.toJordanDecomposition.negPart s).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
      have h3 : 0 ≤ (ν.toJordanDecomposition.negPart (s ∩ Pᶜ)).toReal := ENNReal.toReal_nonneg
      have h4 : 0 ≤ (μ.toJordanDecomposition.posPart (s ∩ Pᶜ)).toReal := ENNReal.toReal_nonneg
      linarith
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hle_real
  have hσneg : σ.toJordanDecomposition.negPart ≤
      ν.toJordanDecomposition.negPart + μ.toJordanDecomposition.posPart := by
    rw [Measure.le_iff]
    intro s hs
    obtain ⟨P, hPm, hPpos, hPneg⟩ := σ.toJordanDecomposition.mutuallySingular
    have hsub : σ.toJordanDecomposition.negPart s =
        σ.toJordanDecomposition.negPart (s ∩ P) := by
      have hm := measure_inter_add_sdiff s hPm (μ := σ.toJordanDecomposition.negPart)
      rw [← hm]
      have hd : σ.toJordanDecomposition.negPart (s \ P) = 0 :=
        measure_mono_null (fun x hx => hx.2) hPneg
      rw [hd, add_zero]
    rw [hsub]
    have hpos0 : σ.toJordanDecomposition.posPart (s ∩ P) = 0 :=
      measure_mono_null Set.inter_subset_right hPpos
    have hsP : MeasurableSet (s ∩ P) := hs.inter hPm
    have htoReal : (σ.toJordanDecomposition.negPart (s ∩ P)).toReal = -σ (s ∩ P) := by
      rw [signedMeasure_apply_eq σ hsP, hpos0, ENNReal.toReal_zero, zero_sub, neg_neg]
    have hσ_eq : σ (s ∩ P) = ν (s ∩ P) - μ (s ∩ P) :=
      sub_apply ν μ (s ∩ P)
    rw [signedMeasure_apply_eq ν hsP, signedMeasure_apply_eq μ hsP] at hσ_eq
    have hle_real : (σ.toJordanDecomposition.negPart (s ∩ P)).toReal ≤
        ((ν.toJordanDecomposition.negPart + μ.toJordanDecomposition.posPart) s).toReal := by
      rw [htoReal, hσ_eq, Measure.coe_add, Pi.add_apply,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have h1 : (ν.toJordanDecomposition.negPart (s ∩ P)).toReal ≤
          (ν.toJordanDecomposition.negPart s).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
      have h2 : (μ.toJordanDecomposition.posPart (s ∩ P)).toReal ≤
          (μ.toJordanDecomposition.posPart s).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
      have h3 : 0 ≤ (ν.toJordanDecomposition.posPart (s ∩ P)).toReal := ENNReal.toReal_nonneg
      have h4 : 0 ≤ (μ.toJordanDecomposition.negPart (s ∩ P)).toReal := ENNReal.toReal_nonneg
      linarith
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hle_real
  obtain ⟨hνp, hνn⟩ := lip_integrable_of_mem_M hν hfLip hf0
  obtain ⟨hμp, hμn⟩ := lip_integrable_of_mem_M hμ hfLip hf0
  have hσp : Integrable f σ.toJordanDecomposition.posPart :=
    (hνp.add_measure hμn).mono_measure hσpos
  have hσn : Integrable f σ.toJordanDecomposition.negPart :=
    (hνn.add_measure hμp).mono_measure hσneg
  have hmeas_eq : σ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart +
      μ.toJordanDecomposition.posPart =
      σ.toJordanDecomposition.negPart + ν.toJordanDecomposition.posPart +
        μ.toJordanDecomposition.negPart := by
    refine Measure.ext fun s hs => ?_
    have hσ_eq : σ s = ν s - μ s := sub_apply ν μ s
    rw [signedMeasure_apply_eq σ hs, signedMeasure_apply_eq ν hs, signedMeasure_apply_eq μ hs] at hσ_eq
    have hreal : ((σ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart +
        μ.toJordanDecomposition.posPart) s).toReal =
        ((σ.toJordanDecomposition.negPart + ν.toJordanDecomposition.posPart +
          μ.toJordanDecomposition.negPart) s).toReal := by
      rw [Measure.coe_add, Pi.add_apply, Measure.coe_add, Pi.add_apply,
        Measure.coe_add, Pi.add_apply, Measure.coe_add, Pi.add_apply,
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
          (measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
          (measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  have hint_eq : ∫ x, f x ∂(σ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart +
      μ.toJordanDecomposition.posPart) =
      ∫ x, f x ∂(σ.toJordanDecomposition.negPart + ν.toJordanDecomposition.posPart +
        μ.toJordanDecomposition.negPart) := by
    rw [hmeas_eq]
  rw [integral_add_measure (hσp.add_measure hνn) hμp,
    integral_add_measure hσp hνn,
    integral_add_measure (hσn.add_measure hνp) hμn,
    integral_add_measure hσn hνp] at hint_eq
  dsimp only [sInt]
  change ∫ x, f x ∂σ.toJordanDecomposition.posPart - ∫ x, f x ∂σ.toJordanDecomposition.negPart = _
  linarith

private theorem real_counterexample :
    ¬ KRCompact ℝ (0 : ℝ) := by
  intro hcomp
  let u : ℕ → SignedMeasure ℝ := fun n =>
    dipole ((n : ℝ) + 1) 0 (by positivity) (1 / (2 * ((n : ℝ) + 1)))
  have hu : ∀ n, u n ∈ M (0 : ℝ) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hc0 : 0 ≤ 1 / (2 * ((n : ℝ) + 1)) := by positivity
    have hc1 : 2 * (1 / (2 * ((n : ℝ) + 1))) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      field_simp
      exact h1
    have hmom : (1 / (2 * ((n : ℝ) + 1))) * dist ((n : ℝ) + 1) 0 ≤ 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hn]
      field_simp
      norm_num
    exact dipole_mem_M 0 ((n : ℝ) + 1) (by positivity) _ hc0 hc1 hmom
  obtain ⟨μ, hμ, φ, hφ, htend⟩ := hcomp u hu
  let ν : Measure ℝ := μ.totalVariation.withDensity (fun x : ℝ => ENNReal.ofReal |x|)
  have hν_univ : ν Set.univ ≤ 1 := by
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    simpa [Real.dist_eq, sub_zero] using hμ.2.2.2
  have hν_fin : ν Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hν_univ
  let E : ℕ → Set ℝ := fun k => {x : ℝ | (k : ℝ) ≤ |x|}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k =>
    measurableSet_le measurable_const (measurable_abs)
  have hE_anti : Antitone E := fun k₁ k₂ hk x hx =>
    show (k₁ : ℝ) ≤ |x| from le_trans (Nat.cast_le.mpr hk) hx
  have hE_inter : ⋂ k : ℕ, E k = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, E, Set.mem_ofPred_eq]
    obtain ⟨k, hk⟩ := exists_nat_gt |x|
    exact fun h => not_le_of_gt hk (h k)
  have hν_tend : Tendsto (fun k => ν (E k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := ν) (fun k => (hE_meas k).nullMeasurableSet)
      hE_anti ⟨0, ne_top_of_le_ne_top hν_fin (measure_mono (Set.subset_univ _))⟩
    rwa [hE_inter, measure_empty] at h
  have hlt_ev : ∀ᶠ k : ℕ in atTop, ν (E k) < ENNReal.ofReal (1 / 16) :=
    hν_tend (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num)))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hlt_ev
  let K : ℕ := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  have hνK : ν (E K) < ENNReal.ofReal (1 / 16) := hK₀ K (le_max_left K₀ 1)
  let f : ℝ → ℝ := fun x => max 0 (x - K)
  have hfLip : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, f]
    rcases le_total 0 (x - K) with hx | hx <;> rcases le_total 0 (y - K) with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
      linarith [le_abs_self (x - y)]
    · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
      linarith [neg_le_abs (x - y)]
    · simp [max_eq_left hx, max_eq_left hy]
  have hf0 : f 0 = 0 := by
    have : (0 : ℝ) - K ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    exact max_eq_left this
  have hμ_int : |sInt μ f| ≤ 1 / 16 := by
    obtain ⟨hμp, hμn⟩ := lip_integrable_of_mem_M hμ hfLip hf0
    have h1 : |sInt μ f| ≤ ∫ x, |f x| ∂μ.totalVariation := by
      dsimp only [sInt]
      have htr : |∫ x, f x ∂μ.toJordanDecomposition.posPart -
          ∫ x, f x ∂μ.toJordanDecomposition.negPart| ≤
          |∫ x, f x ∂μ.toJordanDecomposition.posPart| +
          |∫ x, f x ∂μ.toJordanDecomposition.negPart| := abs_sub _ _
      have hp := abs_integral_le_integral_abs (μ := μ.toJordanDecomposition.posPart) (f := f)
      have hn := abs_integral_le_integral_abs (μ := μ.toJordanDecomposition.negPart) (f := f)
      have hsum : ∫ x, |f x| ∂μ.toJordanDecomposition.posPart +
          ∫ x, |f x| ∂μ.toJordanDecomposition.negPart =
          ∫ x, |f x| ∂μ.totalVariation := by
        rw [SignedMeasure.totalVariation, integral_add_measure hμp.abs hμn.abs]
      linarith
    have h2 : ∫ x, |f x| ∂μ.totalVariation =
        (∫⁻ x, ENNReal.ofReal |f x| ∂μ.totalVariation).toReal := by
      have hnn : 0 ≤ᵐ[μ.totalVariation] fun x => |f x| := ae_of_all _ (fun x => abs_nonneg _)
      rw [integral_eq_lintegral_of_nonneg_ae hnn hfLip.continuous.abs.aestronglyMeasurable]
    have h3 : ∫⁻ x, ENNReal.ofReal |f x| ∂μ.totalVariation ≤ ν (E K) := by
      dsimp only [ν]
      rw [withDensity_apply _ (hE_meas K), ← lintegral_indicator (hE_meas K)]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ E K
      · rw [Set.indicator_of_mem hx]
        refine ENNReal.ofReal_le_ofReal ?_
        have hfx : |f x| ≤ |x| := by
          dsimp only [f]
          rcases le_total 0 (x - K) with hle | hle
          · rw [max_eq_right hle, abs_of_nonneg hle]
            linarith [Nat.cast_nonneg (α := ℝ) K, le_abs_self x]
          · rw [max_eq_left hle, abs_zero]
            exact abs_nonneg x
        exact hfx
      · rw [Set.indicator_of_notMem hx]
        have hxlt : |x| < K := by
          simpa [E, Set.mem_ofPred_eq] using hx
        have hsub : x - K ≤ 0 := by linarith [le_abs_self x]
        simp [f, max_eq_left hsub]
    have h4 : (∫⁻ x, ENNReal.ofReal |f x| ∂μ.totalVariation).toReal ≤ 1 / 16 := by
      have hle' : ∫⁻ x, ENNReal.ofReal |f x| ∂μ.totalVariation ≤ ENNReal.ofReal (1 / 16) :=
        le_trans h3 hνK.le
      calc (∫⁻ x, ENNReal.ofReal |f x| ∂μ.totalVariation).toReal
          ≤ (ENNReal.ofReal (1 / 16)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle'
        _ = 1 / 16 := ENNReal.toReal_ofReal (by norm_num)
    linarith
  have hKR_ev : ∀ᶠ k : ℕ in atTop, KR 0 (u (φ k) - μ) < ((1 / 8 : ℝ) : EReal) :=
    htend (Iio_mem_nhds (by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 8)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hKR_ev
  let k := max N₀ (2 * K)
  have hkN : N₀ ≤ k := le_max_left N₀ (2 * K)
  have hkK : 2 * K ≤ φ k + 1 :=
    Nat.le_trans (le_max_right N₀ (2 * K)) (Nat.le_trans (hφ.id_le k) (Nat.le_succ _))
  have hKR_lt : KR 0 (u (φ k) - μ) < ((1 / 8 : ℝ) : EReal) := hN₀ k hkN
  have hsInt_lt : sInt (u (φ k) - μ) f < 1 / 8 := by
    have hle : ((sInt (u (φ k) - μ) f : ℝ) : EReal) ≤ KR 0 (u (φ k) - μ) :=
      le_iSup (fun g : {g : ℝ → ℝ // LipschitzWith 1 g ∧ g 0 = 0} =>
        ((sInt (u (φ k) - μ) g.1 : ℝ) : EReal)) ⟨f, hfLip, hf0⟩
    exact EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hle hKR_lt)
  have hsInt_u : 1 / 4 ≤ sInt (u (φ k)) f := by
    dsimp only [u]
    rw [sInt_dipole _ _ _ _ (by positivity), hf0, mul_zero, sub_zero]
    have hpos_m : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
    have hge : ((K : ℝ)) ≤ ((φ k : ℝ) + 1) / 2 := by
      have : (2 * K : ℝ) ≤ (φ k : ℝ) + 1 := by exact_mod_cast hkK
      linarith
    have hmax : f ((φ k : ℝ) + 1) = (φ k : ℝ) + 1 - K := by
      dsimp only [f]
      exact max_eq_right (by linarith)
    rw [hmax]
    have hdiv : ((φ k : ℝ) + 1) / 2 ≤ (φ k : ℝ) + 1 - K := by linarith
    calc (1 / 4 : ℝ) = (1 / (2 * ((φ k : ℝ) + 1))) * (((φ k : ℝ) + 1) / 2) := by
          field_simp; norm_num
      _ ≤ (1 / (2 * ((φ k : ℝ) + 1))) * ((φ k : ℝ) + 1 - K) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
  have heq_sub := sInt_sub (hu (φ k)) hμ hfLip hf0
  have h_abs := (abs_le.mp hμ_int).2
  linarith

private theorem no_uniform_separated {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (x₀ : X) (pts : ℕ → X) (hdist1 : ∀ n, dist (pts n) x₀ = 1)
    (hsep : ∀ m n, m ≠ n → 1 ≤ dist (pts m) (pts n)) :
    ¬ KRCompact X x₀ := by
  intro hcomp
  have hne : ∀ n, pts n ≠ x₀ := fun n h => by
    have := hdist1 n
    rw [h, dist_self] at this
    norm_num at this
  let u : ℕ → SignedMeasure X := fun n => dipole (pts n) x₀ (hne n) (1 / 2)
  have hu : ∀ n, u n ∈ M x₀ := fun n =>
    dipole_mem_M x₀ (pts n) (hne n) (1 / 2) (by norm_num) (by norm_num)
      (by rw [hdist1 n]; norm_num)
  obtain ⟨μ, hμ, φ, hφ, htend⟩ := hcomp u hu
  have hKR_ev : ∀ᶠ k : ℕ in atTop, KR x₀ (u (φ k) - μ) < ((1 / 5 : ℝ) : EReal) :=
    htend (Iio_mem_nhds (by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 5)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hKR_ev
  let a := pts (φ N)
  let b := pts (φ (N + 1))
  let f : X → ℝ := fun x => dist x b - dist x₀ b
  have hfLip : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, f, sub_sub_sub_cancel_right]
    exact abs_dist_sub_le x y b
  have hf0 : f x₀ = 0 := sub_self _
  have hLip_neg : LipschitzWith 1 (-f) := by
    simpa [LipschitzWith] using hfLip.neg
  have hf0_neg : (-f) x₀ = 0 := by simp [hf0]
  have h1 : sInt (u (φ N) - μ) f < 1 / 5 := by
    have hle : ((sInt (u (φ N) - μ) f : ℝ) : EReal) ≤ KR x₀ (u (φ N) - μ) :=
      le_iSup (fun g : {g : X → ℝ // LipschitzWith 1 g ∧ g x₀ = 0} =>
        ((sInt (u (φ N) - μ) g.1 : ℝ) : EReal)) ⟨f, hfLip, hf0⟩
    exact EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hle (hN N le_rfl))
  have h2 : sInt (u (φ (N + 1)) - μ) (-f) < 1 / 5 := by
    have hle : ((sInt (u (φ (N + 1)) - μ) (-f) : ℝ) : EReal) ≤ KR x₀ (u (φ (N + 1)) - μ) :=
      le_iSup (fun g : {g : X → ℝ // LipschitzWith 1 g ∧ g x₀ = 0} =>
        ((sInt (u (φ (N + 1)) - μ) g.1 : ℝ) : EReal)) ⟨-f, hLip_neg, hf0_neg⟩
    exact EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt hle (hN (N + 1) (Nat.le_succ N)))
  rw [sInt_sub (hu (φ N)) hμ hfLip hf0] at h1
  rw [sInt_neg, sInt_sub (hu (φ (N + 1))) hμ hfLip hf0] at h2
  have hdiff_lt : sInt (u (φ N)) f - sInt (u (φ (N + 1))) f < 2 / 5 := by linarith
  have hdiff_ge : 1 / 2 ≤ sInt (u (φ N)) f - sInt (u (φ (N + 1))) f := by
    dsimp only [u]
    rw [sInt_dipole (pts (φ N)) x₀ (hne (φ N)) (1 / 2) (by norm_num),
      sInt_dipole (pts (φ (N + 1))) x₀ (hne (φ (N + 1))) (1 / 2) (by norm_num)]
    simp only [hf0, mul_zero, sub_zero]
    change (1 / 2 : ℝ) ≤ 1 / 2 * f a - 1 / 2 * f b
    have hfb : f b = -dist x₀ b := by simp [f, dist_self]
    have hfa : f a = dist a b - dist x₀ b := rfl
    rw [hfa, hfb]
    have hne_idx : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
    have hsep_ab : 1 ≤ dist a b := hsep (φ N) (φ (N + 1)) hne_idx
    linarith
  linarith

private theorem ell2_ball_and_space_counterexamples
    [MeasurableSpace (lp (fun _ : ℕ => ℝ) 2)] [BorelSpace (lp (fun _ : ℕ => ℝ) 2)] :
    let E := lp (fun _ : ℕ => ℝ) 2
    ¬ KRCompact (Metric.closedBall (0 : E) 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩ ∧
      ¬ KRCompact E 0 := by
  intro E
  let e : ℕ → E := fun n => lp.single 2 n (1 : ℝ)
  have hnorm : ∀ n, ‖e n‖ = 1 := fun n => by
    dsimp only [e]
    rw [lp.norm_single]
    · simp
    · norm_num
  have hsep : ∀ m n, m ≠ n → 1 ≤ dist (e m) (e n) := by
    intro m n hmn
    rw [dist_eq_norm]
    have hle := lp.norm_apply_le_norm (p := (2 : ENNReal)) (by norm_num) (e m - e n) m
    have hval : ‖(e m - e n) m‖ = 1 := by
      simp [e, lp.single_apply, hmn.symm]
    linarith
  refine ⟨?_, ?_⟩
  · let x₀ : Metric.closedBall (0 : E) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    let pts : ℕ → Metric.closedBall (0 : E) 1 := fun n =>
      ⟨e n, by rw [Metric.mem_closedBall, dist_zero_right, hnorm n]⟩
    exact no_uniform_separated x₀ pts
      (fun n => by change dist (e n) 0 = 1; rw [dist_zero_right, hnorm n])
      (fun m n hmn => hsep m n hmn)
  · exact no_uniform_separated (0 : E) e
      (fun n => by rw [dist_zero_right, hnorm n])
      hsep

theorem main_disproof : ¬ (type_of% @OMA.S_mo_456991.main) := by
  rintro (h1 | h2 | h3)
  · exact real_counterexample (h1 ℝ 0)
  · let E := lp (fun _ : ℕ => ℝ) 2
    let mE : MeasurableSpace E := borel E
    have bE : BorelSpace E := ⟨rfl⟩
    exact (@ell2_ball_and_space_counterexamples mE bE).1 (@h2 E _ _ _ mE bE)
  · let E := lp (fun _ : ℕ => ℝ) 2
    let mE : MeasurableSpace E := borel E
    have bE : BorelSpace E := ⟨rfl⟩
    exact (@ell2_ball_and_space_counterexamples mE bE).2 (@h3 E _ _ _ mE bE)

end OMA.Proof_mo_456991

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456991.main) := OMA.Proof_mo_456991.main_disproof
