import OMAStatements.S_mo_255625

open MeasureTheory Set Filter Topology
open OMA.S_mo_255625

namespace D7Cond255625

noncomputable def numerator {d e : ℕ} (p : Space d × Space e → ℝ)
    (B : Set (Space d × Space e)) (t : Space d) : ℝ :=
  ∫ y : Space e, B.indicator p (t, y)

lemma whole : ∀ (d e : ℕ) (p : Space d × Space e → ℝ)
    (g : Space e → ℝ) (B : Set (Space d × Space e)),
    Continuous p → Integrable p (volume.prod volume) →
    (∫ z, p z ∂(volume.prod volume)) = 1 →
    (∀ t y, 0 ≤ p (t, y) ∧ p (t, y) ≤ g y) →
    Integrable g → (∀ t, 0 < marginal p t) → MeasurableSet B →
    (∀ t : Space d, ∀ᵐ y : Space e ∂volume, (t, y) ∉ frontier B) →
    ∃ q : Space d → ℝ, Continuous q ∧ (∀ t, q t ∈ Icc 0 1) ∧
      ∀ S : Set (Space d), MeasurableSet S →
        (∫ t in S, q t * marginal p t) =
          ∫ z in (S ×ˢ (univ : Set (Space e))) ∩ B, p z ∂(volume.prod volume) := by
  intro d e p g B hp hpint _hnorm hpg hg hpos hB hfront
  have hpm (t : Space d) : AEStronglyMeasurable (fun y : Space e => p (t, y)) volume :=
    (hp.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hbp : Measurable (B.indicator p) := hp.measurable.indicator hB
  have hnm (t : Space d) : AEStronglyMeasurable
      (fun y : Space e => B.indicator p (t, y)) volume :=
    (hbp.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hpb (t : Space d) (y : Space e) : ‖p (t, y)‖ ≤ g y := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hpg t y).1]
    exact (hpg t y).2
  have hnb (t : Space d) (y : Space e) :
      0 ≤ B.indicator p (t, y) ∧ B.indicator p (t, y) ≤ p (t, y) := by
    by_cases hz : (t, y) ∈ B
    · simp only [indicator_of_mem hz]
      exact ⟨(hpg t y).1, le_rfl⟩
    · simp only [indicator_of_notMem hz]
      exact ⟨le_rfl, (hpg t y).1⟩
  have hn_bound (t : Space d) (y : Space e) : ‖B.indicator p (t, y)‖ ≤ g y := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnb t y).1]
    exact (hnb t y).2.trans (hpg t y).2
  have hpi (t : Space d) : Integrable (fun y : Space e => p (t, y)) volume :=
    hg.mono' (hpm t) (Eventually.of_forall (hpb t))
  have hni (t : Space d) : Integrable (fun y : Space e => B.indicator p (t, y)) volume :=
    hg.mono' (hnm t) (Eventually.of_forall (hn_bound t))
  have hM : Continuous (marginal p) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply continuousAt_of_dominated (bound := g)
      (Eventually.of_forall hpm) (Eventually.of_forall (fun t => Eventually.of_forall (hpb t))) hg
    exact Eventually.of_forall fun y => (hp.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hN : Continuous (numerator p B) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply continuousAt_of_dominated (bound := g)
      (Eventually.of_forall hnm) (Eventually.of_forall (fun t => Eventually.of_forall (hn_bound t))) hg
    filter_upwards [hfront t] with y hy
    have hi : ContinuousAt (B.indicator p) (t, y) := hp.continuousOn.continuousAt_indicator hy
    simpa only [Function.comp_def] using
      hi.comp (f := fun s : Space d => (s, y)) (x := t)
        (continuous_id.prodMk continuous_const).continuousAt
  have hN0 (t : Space d) : 0 ≤ numerator p B t :=
    integral_nonneg fun y => (hnb t y).1
  have hNM (t : Space d) : numerator p B t ≤ marginal p t :=
    integral_mono (hni t) (hpi t) fun y => (hnb t y).2
  let q : Space d → ℝ := fun t => numerator p B t / marginal p t
  have hq : Continuous q := hN.div hM fun t => (hpos t).ne'
  have hqM (t : Space d) : q t * marginal p t = numerator p B t :=
    div_mul_cancel₀ _ (hpos t).ne'
  refine ⟨q, hq, ?_, ?_⟩
  · intro t
    exact ⟨div_nonneg (hN0 t) (hpos t).le, (div_le_one (hpos t)).mpr (hNM t)⟩
  · intro S _hS
    calc
      (∫ t in S, q t * marginal p t) = ∫ t in S, numerator p B t :=
        integral_congr_ae (Eventually.of_forall hqM)
      _ = ∫ z in S ×ˢ (univ : Set (Space e)), B.indicator p z ∂(volume.prod volume) := by
        have hF := setIntegral_prod (μ := (volume : Measure (Space d)))
          (ν := (volume : Measure (Space e))) (B.indicator p)
          (s := S) (t := (univ : Set (Space e))) (hpint.indicator hB).integrableOn
        simpa only [numerator, Measure.restrict_univ] using hF.symm
      _ = ∫ z in (S ×ˢ (univ : Set (Space e))) ∩ B, p z ∂(volume.prod volume) :=
        setIntegral_indicator hB

end D7Cond255625

theorem OMA.solution : type_of% @OMA.S_mo_255625.main := D7Cond255625.whole
