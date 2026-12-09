import OMAStatements.S_mo_304896
import Mathlib

open MeasureTheory Filter Topology

noncomputable def OMA.cl_304896 (α : ℝ) : ℝ := max 0 (min α 1)

theorem OMA.cl0_304896 (α : ℝ) : 0 ≤ OMA.cl_304896 α := le_max_left _ _

theorem OMA.cl1_304896 (α : ℝ) : OMA.cl_304896 α ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

theorem OMA.clid_304896 {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : OMA.cl_304896 α = α := by
  unfold OMA.cl_304896; rw [min_eq_left h1, max_eq_right h0]

theorem OMA.clc_304896 : Continuous OMA.cl_304896 :=
  continuous_const.max (continuous_id.min continuous_const)

noncomputable def OMA.mixM_304896 {X : Type*} [MeasurableSpace X] (α : ℝ) (a b : X) :
    Measure X :=
  ENNReal.ofReal (OMA.cl_304896 α) • Measure.dirac a +
    ENNReal.ofReal (1 - OMA.cl_304896 α) • Measure.dirac b

theorem OMA.mixP_304896 {X : Type*} [MeasurableSpace X] (α : ℝ) (a b : X) :
    IsProbabilityMeasure (OMA.mixM_304896 α a b) := by
  constructor
  simp only [OMA.mixM_304896, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  rw [← ENNReal.ofReal_add (OMA.cl0_304896 α) (by linarith [OMA.cl1_304896 α])]
  simp

noncomputable def OMA.mix_304896 {X : Type*} [MeasurableSpace X] (α : ℝ) (a b : X) :
    ProbabilityMeasure X :=
  ⟨OMA.mixM_304896 α a b, OMA.mixP_304896 α a b⟩

theorem OMA.mixInt_304896 {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (g : X → ℝ) (α : ℝ) (a b : X) :
    ∫ x, g x ∂(OMA.mix_304896 α a b : Measure X) =
      OMA.cl_304896 α * g a + (1 - OMA.cl_304896 α) * g b := by
  have h0 := OMA.cl0_304896 α
  have h1 := OMA.cl1_304896 α
  show ∫ x, g x ∂(OMA.mixM_304896 α a b) = _
  unfold OMA.mixM_304896
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

theorem OMA.mixLim_304896 {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {α : ℕ → ℝ} {α0 : ℝ} {a : ℕ → X} {a0 b : X} (hα : Tendsto α atTop (𝓝 α0))
    (ha : Tendsto a atTop (𝓝 a0)) :
    Tendsto (fun n => OMA.mix_304896 (α n) (a n) b) atTop (𝓝 (OMA.mix_304896 α0 a0 b)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  simp only [OMA.mixInt_304896]
  have hc : Tendsto (fun n => OMA.cl_304896 (α n)) atTop (𝓝 (OMA.cl_304896 α0)) :=
    (OMA.clc_304896.tendsto _).comp hα
  have hg : Tendsto (fun n => g (a n)) atTop (𝓝 (g a0)) := (g.continuous.tendsto _).comp ha
  exact (hc.mul hg).add ((tendsto_const_nhds.sub hc).mul tendsto_const_nhds)

theorem OMA.key_304896 {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → ℝ) {x : ℕ → X} {x0 y : X} {L : ℝ} (hx : Tendsto x atTop (𝓝 x0))
    (hL : Tendsto (fun n => f (x n)) atTop (𝓝 L)) (hLne : L ≠ f x0)
    (hpos : ∀ n, 0 ≤ f (x n)) (hy : f y < 0) :
    ¬ IsClosed {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
  intro hS
  have hL0 : 0 ≤ L := ge_of_tendsto' hL hpos
  set β : ℕ → ℝ := fun n => f y / (f y - f (x n)) with hβdef
  set β0 := f y / (f y - L) with hβ0def
  have hden : ∀ n, f y - f (x n) < 0 := fun n => by linarith [hpos n]
  have hden0 : f y - L < 0 := by linarith
  have hβ0 : ∀ n, 0 ≤ β n := fun n => div_nonneg_of_nonpos hy.le (hden n).le
  have hβ1 : ∀ n, β n ≤ 1 := fun n => by
    simp only [hβdef]; rw [div_le_one_of_neg (hden n)]; linarith [hpos n]
  have hβ : Tendsto β atTop (𝓝 β0) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub hL) hden0.ne
  have hmem : ∀ n, OMA.mix_304896 (β n) (x n) y ∈
      {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
    intro n
    show ∫ x, f x ∂(OMA.mix_304896 (β n) (x n) y : Measure X) = 0
    rw [OMA.mixInt_304896, OMA.clid_304896 (hβ0 n) (hβ1 n)]
    have hne := (hden n).ne
    simp only [hβdef]
    rw [div_mul_eq_mul_div, one_sub_div hne, div_mul_eq_mul_div, ← add_div,
      div_eq_zero_iff]
    left; ring
  have hlim := hS.mem_of_tendsto (OMA.mixLim_304896 (b := y) hβ hx)
    (Eventually.of_forall hmem)
  have hβ0' : 0 ≤ β0 := div_nonneg_of_nonpos hy.le hden0.le
  have hβ1' : β0 ≤ 1 := by rw [hβ0def, div_le_one_of_neg hden0]; linarith
  have hβpos : 0 < β0 := div_pos_of_neg_of_neg hy hden0
  change ∫ x, f x ∂(OMA.mix_304896 β0 x0 y : Measure X) = 0 at hlim
  rw [OMA.mixInt_304896, OMA.clid_304896 hβ0' hβ1'] at hlim
  have e : β0 * L + (1 - β0) * f y = 0 := by
    rw [hβ0def, div_mul_eq_mul_div, one_sub_div hden0.ne, div_mul_eq_mul_div, ← add_div,
      div_eq_zero_iff]
    left; ring
  have h3 : β0 * (f x0 - L) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · exact hLne (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_304896.main := by
  intro X _ _ _ _ f hfm hBex
  obtain ⟨B, hB⟩ := hBex
  have hcont : ∀ g : X → ℝ, Continuous g →
      IsClosed {μ : ProbabilityMeasure X | ∫ x, g x ∂(μ : Measure X) = 0} := by
    intro g hg
    let G : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩
    have hc : Continuous fun μ : ProbabilityMeasure X => ∫ x, G x ∂(μ : Measure X) := by
      rw [continuous_iff_continuousAt]; intro μ
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 tendsto_id) G
    exact isClosed_eq hc continuous_const
  have hint : ∀ μ : ProbabilityMeasure X, Integrable f (μ : Measure X) := fun μ =>
    Integrable.of_bound hfm.aestronglyMeasurable B
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)
  have nonneg_case : ∀ g : X → ℝ, (∀ x, 0 ≤ g x) →
      (∀ μ : ProbabilityMeasure X, Integrable g (μ : Measure X)) → IsClosed {x | g x = 0} →
      IsClosed {μ : ProbabilityMeasure X | ∫ x, g x ∂(μ : Measure X) = 0} := by
    intro g hg0 hgi hZ
    obtain ⟨h, hc, hh0, hzero⟩ : ∃ h : X → ℝ, Continuous h ∧ (∀ x, 0 ≤ h x) ∧
        ∀ x, g x = 0 ↔ h x = 0 := by
      by_cases hne : {x | g x = 0}.Nonempty
      · refine ⟨fun x => Metric.infDist x {x | g x = 0}, Metric.continuous_infDist_pt _,
          fun x => Metric.infDist_nonneg, fun x => ?_⟩
        rw [← Metric.mem_closure_iff_infDist_zero hne, hZ.closure_eq]; rfl
      · refine ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, fun x => ?_⟩
        constructor
        · intro hx; exact absurd ⟨x, hx⟩ hne
        · intro h; exact absurd h one_ne_zero
    have hset : {μ : ProbabilityMeasure X | ∫ x, g x ∂(μ : Measure X) = 0} =
        {μ : ProbabilityMeasure X | ∫ x, h x ∂(μ : Measure X) = 0} := by
      ext μ
      simp only [Set.mem_setOf_eq]
      have hhi : Integrable h (μ : Measure X) :=
        (BoundedContinuousFunction.mkOfCompact ⟨h, hc⟩).integrable _
      rw [integral_eq_zero_iff_of_nonneg (fun x => hg0 x) (hgi μ),
        integral_eq_zero_iff_of_nonneg (fun x => hh0 x) hhi]
      exact eventually_congr (Eventually.of_forall fun x => hzero x)
    rw [hset]; exact hcont h hc
  constructor
  · intro hS
    by_cases hfc : Continuous f
    · exact Or.inl hfc
    right
    have hZ : IsClosed {x | f x = 0} := by
      apply isClosed_of_closure_subset
      intro x hx
      obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hx
      have hmem : ∀ n, OMA.mix_304896 1 (u n) x ∈
          {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
        intro n
        show ∫ z, f z ∂(OMA.mix_304896 1 (u n) x : Measure X) = 0
        rw [OMA.mixInt_304896, OMA.clid_304896 zero_le_one le_rfl]
        simp [show f (u n) = 0 from hu n]
      have h1 := hS.mem_of_tendsto
        (OMA.mixLim_304896 (b := x) (tendsto_const_nhds (x := (1 : ℝ))) hlim)
        (Eventually.of_forall hmem)
      change ∫ z, f z ∂(OMA.mix_304896 1 x x : Measure X) = 0 at h1
      rw [OMA.mixInt_304896, OMA.clid_304896 zero_le_one le_rfl] at h1
      simpa using h1
    refine ⟨?_, hZ⟩
    by_contra hsign
    rw [not_or] at hsign
    obtain ⟨hs1, hs2⟩ := hsign
    push Not at hs1 hs2
    obtain ⟨y1, hy1⟩ := hs1
    obtain ⟨y2, hy2⟩ := hs2
    rw [continuous_iff_continuousAt] at hfc
    push Not at hfc
    obtain ⟨x0, hx0⟩ := hfc
    rw [Metric.continuousAt_iff] at hx0
    push Not at hx0
    obtain ⟨ε, hε, hδ⟩ := hx0
    choose x hxd hxf using fun n : ℕ => hδ (1 / ((n : ℝ) + 1)) (by positivity)
    have hxt : Tendsto x atTop (𝓝 x0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun n => dist_nonneg) (fun n => (hxd n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have finish : ∀ g : X → ℝ,
        (∀ μ : ProbabilityMeasure X,
          (∫ z, g z ∂(μ : Measure X) = 0 ↔ ∫ z, f z ∂(μ : Measure X) = 0)) →
        (∀ z, |g z| ≤ B) → (∀ z, dist (g z) (g x0) = dist (f z) (f x0)) →
        (∃ᶠ n in atTop, 0 ≤ g (x n)) → (∃ y, g y < 0) → False := by
      intro g hgS hgB hgd hfr hy
      obtain ⟨y, hy⟩ := hy
      obtain ⟨φ, hφ, hφp⟩ := extraction_of_frequently_atTop hfr
      obtain ⟨L, -, ψ, hψ, hψL⟩ := tendsto_subseq_of_bounded (x := fun n => g (x (φ n)))
        (Metric.isBounded_Icc (-B) B) (fun n => abs_le.1 (hgB _))
      have hx' : Tendsto (fun n => x (φ (ψ n))) atTop (𝓝 x0) :=
        hxt.comp (hφ.comp hψ).tendsto_atTop
      have hdist : ε ≤ dist L (g x0) := by
        refine ge_of_tendsto' (hψL.dist tendsto_const_nhds) (fun n => ?_)
        simp only [Function.comp]
        rw [hgd]; exact hxf _
      have hLne : L ≠ g x0 := by
        intro h; rw [h, dist_self] at hdist; linarith
      have hSg : IsClosed {μ : ProbabilityMeasure X | ∫ x, g x ∂(μ : Measure X) = 0} := by
        have : {μ : ProbabilityMeasure X | ∫ x, g x ∂(μ : Measure X) = 0} =
            {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} := by
          ext μ; exact hgS μ
        rw [this]; exact hS
      exact OMA.key_304896 g hx' hψL hLne (fun n => hφp (ψ n)) hy hSg
    have hfreq : (∃ᶠ n in atTop, 0 ≤ f (x n)) ∨ (∃ᶠ n in atTop, f (x n) ≤ 0) := by
      by_contra h
      rw [not_or, not_frequently, not_frequently] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
      exact hn1 (le_of_lt (lt_of_not_ge hn2))
    rcases hfreq with h | h
    · exact finish f (fun μ => Iff.rfl) hB (fun z => rfl) h ⟨y1, hy1⟩
    · refine finish (fun z => -f z) (fun μ => by rw [integral_neg, neg_eq_zero])
        (fun z => by rw [abs_neg]; exact hB z) (fun z => by rw [dist_neg_neg])
        (h.mono fun n hn => by linarith) ⟨y2, by linarith⟩
  · rintro (hfc | ⟨hsign, hZ⟩)
    · exact hcont f hfc
    · rcases hsign with hnn | hnp
      · exact nonneg_case f hnn hint hZ
      · have hset : {μ : ProbabilityMeasure X | ∫ x, f x ∂(μ : Measure X) = 0} =
            {μ : ProbabilityMeasure X | ∫ x, (fun z => -f z) x ∂(μ : Measure X) = 0} := by
          ext μ; simp only [Set.mem_setOf_eq]; rw [integral_neg, neg_eq_zero]
        rw [hset]
        refine nonneg_case _ (fun x => by linarith [hnp x]) (fun μ => (hint μ).neg) ?_
        have : {x | -f x = 0} = {x | f x = 0} := by ext x; simp
        show IsClosed {x | -f x = 0}
        rw [this]; exact hZ
