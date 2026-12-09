import OMAStatements.S_mo_413149
import Mathlib

open MeasureTheory Set
open scoped NNReal ENNReal

namespace OMA.P_mo_413149

open OMA.S_mo_413149

private theorem trajectoryBound {n : ℕ} {a a' : ℝ → Space n} {g : ℝ → ℝ}
    (ha : ∀ s, HasDerivAt a (a' s) s) (ha' : Continuous a') (ha₀ : a 0 = 0)
    (hg : Continuous g) (hg₀ : ∀ s, 0 ≤ g s) {L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hbound : ∀ s, ‖a' s‖ ≤ L * ‖a s‖ + g s) :
    ‖a t‖ ≤ Real.exp (L * t) * (∫ s in 0..t, g s) := by
  let f : ℝ → ℝ := fun s ↦ L * ‖a s‖ + g s
  have hf : Continuous f := (continuous_const.mul (continuous_iff_continuousAt.mpr
    fun s ↦ (ha s).continuousAt).norm).add hg
  let F : ℝ → ℝ := fun s ↦ ∫ r in 0..s, f r
  let A : ℝ → ℝ := fun s ↦ ∫ r in 0..s, g r
  have ha_le (s : ℝ) (hs : 0 ≤ s) : ‖a s‖ ≤ F s := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ ha r) (ha'.intervalIntegrable 0 s)
    rw [ha₀, sub_zero] at hFTC
    rw [← hFTC]
    exact (intervalIntegral.norm_integral_le_integral_norm hs).trans
      (intervalIntegral.integral_mono_on hs (ha'.norm.intervalIntegrable 0 s)
        (hf.intervalIntegrable 0 s) (fun r _ ↦ hbound r))
  have hF (s : ℝ) : HasDerivAt F (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
      (hf.stronglyMeasurable.stronglyMeasurableAtFilter) hf.continuousAt
  have hA (s : ℝ) : HasDerivAt A (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
      (hg.stronglyMeasurable.stronglyMeasurableAtFilter) hg.continuousAt
  let D : ℝ → ℝ := fun s ↦ A s - Real.exp (-L * s) * F s
  have hD (s : ℝ) : HasDerivAt D
      (g s - (Real.exp (-L * s) * (-L) * F s + Real.exp (-L * s) * f s)) s := by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-L * r)) (Real.exp (-L * s) * (-L)) s := by
      simpa using (((hasDerivAt_id s).const_mul (-L)).exp)
    exact (hA s).sub (he.mul (hF s))
  have hmono : MonotoneOn D (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s _ ↦ (hD s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hD s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have hs₀ : 0 ≤ s := (interior_subset hs).1
    have he := Real.exp_pos (-L * s)
    have he₁ : Real.exp (-L * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [(hD s).deriv]
    calc
      0 ≤ (1 - Real.exp (-L * s)) * g s + Real.exp (-L * s) * (L * (F s - ‖a s‖)) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr he₁) (hg₀ s))
          (mul_nonneg he.le (mul_nonneg hL (sub_nonneg.mpr (ha_le s hs₀))))
      _ = _ := by dsimp [f]; ring
  have hD₀ : D 0 = 0 := by simp [D, A, F]
  have hD_t := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  rw [hD₀] at hD_t
  have hweighted : Real.exp (-L * t) * F t ≤ A t := sub_nonneg.mp hD_t
  calc
    ‖a t‖ ≤ F t := ha_le t ht
    _ = Real.exp (L * t) * (Real.exp (-L * t) * F t) := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    _ ≤ Real.exp (L * t) * A t := mul_le_mul_of_nonneg_left hweighted (Real.exp_pos _).le

private theorem couplingBound {n : ℕ} {μ : Measure (Space n)} {f g : Space n → Space n}
    (hf : Measurable f) (hg : Measurable g) :
    wassersteinOne (μ.map f) (μ.map g) ≤ ∫⁻ x, ENNReal.ofReal ‖f x - g x‖ ∂μ := by
  let fg : Space n → Space n × Space n := fun x ↦ (f x, g x)
  have hfg : Measurable fg := hf.prodMk hg
  have hfst : (μ.map fg).map Prod.fst = μ.map f :=
    Measure.map_map measurable_fst hfg
  have hsnd : (μ.map fg).map Prod.snd = μ.map g :=
    Measure.map_map measurable_snd hfg
  unfold wassersteinOne
  refine (iInf_le _ ⟨μ.map fg, hfst, hsnd⟩).trans ?_
  rw [lintegral_map (show Measurable (fun xy : Space n × Space n ↦ edist xy.1 xy.2) by fun_prop) hfg]
  simp only [fg, edist_dist, dist_eq_norm]
  exact le_rfl

private theorem invariantFlowBound {n : ℕ} (μ : Measure (Space n)) [IsProbabilityMeasure μ]
    {v u : Space n → Space n} {Lv Lu : ℝ≥0}
    (hv : LipschitzWith Lv v) (hu : LipschitzWith Lu u)
    {p q : ℝ → Space n → Space n} (hp : IsFlow p v) (hq : IsFlow q (v + u))
    {t : ℝ} (ht : 0 ≤ t) (hinv : ∀ s ∈ Icc 0 t, μ.map (p s) = μ) :
    wassersteinOne (μ.map (q t)) μ ≤
      ENNReal.ofReal (t * Real.exp (((Lv + Lu : ℝ≥0) : ℝ) * t)) *
        (∫⁻ x, ENNReal.ofReal ‖u x‖ ∂μ) := by
  let L : ℝ≥0 := Lv + Lu
  let e : ℝ := Real.exp ((L : ℝ) * t)
  let g : ℝ → Space n → ℝ := fun s x ↦ ‖u (p s x)‖
  let c : Space n → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ‖u x‖
  have hu_c : Continuous u := hu.continuous
  have hc : Measurable c := (hu_c.norm.measurable).ennreal_ofReal
  have hp_time (x : Space n) : Continuous (fun s ↦ p s x) :=
    hp.1.comp (continuous_id.prodMk continuous_const)
  have hq_time (x : Space n) : Continuous (fun s ↦ q s x) :=
    hq.1.comp (continuous_id.prodMk continuous_const)
  have hp_space (s : ℝ) : Continuous (p s) := hp.1.comp (continuous_const.prodMk continuous_id)
  have hq_space (s : ℝ) : Continuous (q s) := hq.1.comp (continuous_const.prodMk continuous_id)
  have hg (x : Space n) : Continuous (fun s ↦ g s x) := (hu_c.comp (hp_time x)).norm
  have hmeas : Measurable (Function.uncurry (fun x s ↦ ENNReal.ofReal (g s x))) := by
    exact hc.comp (hp.1.measurable.comp measurable_swap)
  have hLip : LipschitzWith L (v + u) := hv.add hu
  have htraj (x : Space n) : ‖q t x - p t x‖ ≤ e * (∫ s in 0..t, g s x) := by
    let a : ℝ → Space n := fun s ↦ q s x - p s x
    let a' : ℝ → Space n := fun s ↦ (v + u) (q s x) - v (p s x)
    refine trajectoryBound (a := a) (a' := a')
      (fun s ↦ (hq.2.2 s x).sub (hp.2.2 s x))
      ((hLip.continuous.comp (hq_time x)).sub (hv.continuous.comp (hp_time x)))
      (by simp [a, hq.2.1 x, hp.2.1 x]) (hg x) (fun s ↦ norm_nonneg _) L.coe_nonneg ht ?_
    intro s
    have hLip' := hLip.dist_le_mul (q s x) (p s x)
    rw [dist_eq_norm, dist_eq_norm] at hLip'
    have ha'_eq : a' s = ((v + u) (q s x) - (v + u) (p s x)) + u (p s x) := by
      simp only [a', Pi.add_apply]; abel
    rw [ha'_eq]
    exact (norm_add_le _ _).trans (add_le_add_left hLip' _)
  have hconst (s : ℝ) (hs : s ∈ Ioc 0 t) :
      (∫⁻ x, ENNReal.ofReal (g s x) ∂μ) = ∫⁻ x, c x ∂μ := by
    change (∫⁻ x, c (p s x) ∂μ) = _
    rw [← lintegral_map hc (hp_space s).measurable, hinv s (Ioc_subset_Icc_self hs)]
  have hpush : μ.map (p t) = μ := hinv t (right_mem_Icc.mpr ht)
  calc
    wassersteinOne (μ.map (q t)) μ = wassersteinOne (μ.map (q t)) (μ.map (p t)) := by rw [hpush]
    _ ≤ ∫⁻ x, ENNReal.ofReal ‖q t x - p t x‖ ∂μ :=
      couplingBound (hq_space t).measurable (hp_space t).measurable
    _ ≤ ∫⁻ x, ENNReal.ofReal e * (∫⁻ s in Ioc 0 t, ENNReal.ofReal (g s x)) ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      refine (ENNReal.ofReal_le_ofReal (htraj x)).trans_eq ?_
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, intervalIntegral.integral_of_le ht,
        ofReal_integral_eq_lintegral_ofReal ((hg x).intervalIntegrable 0 t).1]
      exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
    _ = ENNReal.ofReal e * (∫⁻ x, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (g s x) ∂volume ∂μ) := by
      exact lintegral_const_mul _ hmeas.lintegral_prod_right
    _ = ENNReal.ofReal e * (∫⁻ s in Ioc 0 t, ∫⁻ x, ENNReal.ofReal (g s x) ∂μ) := by
      rw [lintegral_lintegral_swap hmeas.aemeasurable]
    _ = ENNReal.ofReal (t * Real.exp ((L : ℝ) * t)) * (∫⁻ x, c x ∂μ) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc hconst, setLIntegral_const,
        Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul ht]
      dsimp only [e]
      ac_rfl

end OMA.P_mo_413149

open OMA.S_mo_413149 OMA.P_mo_413149

theorem OMA.solution : type_of% @OMA.S_mo_413149.main := by
  intro n μ inst hac hcompact Lv Lu B t ht
  dsimp only
  let C := ENNReal.ofReal (t * Real.exp (((Lv + Lu : ℝ≥0) : ℝ) * t))
  change (_ ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧
    ∀ ω : Set (Space n), MeasurableSet ω → volume ω < δ → C * (B : ℝ≥0∞) * μ ω < ε)
  constructor
  · intro v u hv hu p q hp hq hinv
    have h := invariantFlowBound μ hv hu hp hq ht hinv
    refine ⟨h, ?_⟩
    intro ω hω hB
    have hmean : (∫⁻ x, ENNReal.ofReal ‖u x‖ ∂μ) ≤ (B : ℝ≥0∞) * μ ω := by
      refine (lintegral_mono_ae (f := fun x ↦ ENNReal.ofReal ‖u x‖)
          (g := ω.indicator (fun _ ↦ (B : ℝ≥0∞))) ?_).trans
        (lintegral_indicator_const_le ω _)
      filter_upwards [μ.support_mem_ae] with x hx
      by_cases hxω : x ∈ ω
      · simpa [hxω] using ENNReal.ofReal_le_ofReal (hB x hx)
      · have hzero : u x = 0 := by
          by_contra hu₀
          exact hxω (hω (subset_tsupport u hu₀))
        simp [hxω, hzero]
    refine h.trans ?_
    rw [mul_assoc]
    gcongr
  · intro ε hε
    let K := C * (B : ℝ≥0∞)
    by_cases hK : K = 0
    · exact ⟨1, zero_lt_one, fun ω _ _ ↦ by simpa [← show K = C * (B : ℝ≥0∞) by rfl, hK] using hε⟩
    have hKtop : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
    have hdiv : ε / K ≠ 0 := (ENNReal.div_pos hε.ne' hKtop).ne'
    obtain ⟨δ, hδ, hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt
      (Measure.lintegral_rnDeriv_lt_top μ volume).ne hdiv
    refine ⟨δ, hδ, fun ω hω hv ↦ ?_⟩
    have hμ : μ ω < ε / K := by
      rw [← Measure.setLIntegral_rnDeriv' hac hω]
      exact hsmall ω hv
    calc
      K * μ ω < K * (ε / K) := by
        simpa only [mul_comm] using ENNReal.mul_lt_mul_left hK hKtop hμ
      _ = ε := ENNReal.mul_div_cancel hK hKtop
