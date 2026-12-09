import OMAReductions.R_mo_501693_R1
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.LevyConvergence

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator

namespace MO501693

noncomputable def gauss {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  ⟨multivariateGaussian 0 S, inferInstance⟩

theorem weak_gaussian {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {T : ℕ → Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (hT : ∀ n, (T n).PosSemidef)
    (h : ∀ i j, Tendsto (fun n => T n i j) atTop (𝓝 (S i j))) :
    Tendsto (fun n => gauss (T n)) atTop (𝓝 (gauss S)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro x
  have eq (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef) :
      charFun (gauss A : Measure (EuclideanSpace ℝ (Fin d))) x =
        Complex.exp (-((∑ i : Fin d, x i * ∑ j : Fin d, A i j * x j : ℝ) : ℂ) / 2) := by
    change charFun (multivariateGaussian 0 A) x = _
    rw [charFun_multivariateGaussian hA]
    simp [dotProduct, Matrix.mulVec, neg_div]
  simp_rw [eq _ (hT _), eq _ hS]
  have hs : Tendsto (fun n => ∑ i : Fin d, x i * ∑ j : Fin d, T n i j * x j)
      atTop (𝓝 (∑ i : Fin d, x i * ∑ j : Fin d, S i j * x j)) := by
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
    exact tendsto_finsetSum _ fun j _ => (h i j).mul_const _
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto).comp hs
  exact Complex.continuous_exp.continuousAt.tendsto.comp (hc.neg.div_const _)

end MO501693


open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators Matrix.Norms.L2Operator

namespace MO501693

noncomputable def maxAbs {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |x i|

theorem continuous_maxAbs {d : ℕ} [NeZero d] :
    Continuous (maxAbs : EuclideanSpace ℝ (Fin d) → ℝ) := by
  apply Continuous.finset_sup'_apply
  intro i _
  fun_prop

theorem measure_level_zero {d : ℕ} [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hd : ∀ i, S i i = 1) (t : ℝ) :
    multivariateGaussian 0 S (maxAbs ⁻¹' {t}) = 0 := by
  let μ := multivariateGaussian 0 S
  let E (i : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹' ({t} ∪ {-t})
  have he (i : Fin d) : μ (E i) = 0 := by
    have hp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) => x i) μ (gaussianReal 0 1) := by
      simpa [μ, hd i] using
        (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d))) hS (i := i))
    exact hp.quasiMeasurePreserving.preimage_null
      (gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_union_null (by simp) (by simp)))
  have hsub : maxAbs ⁻¹' {t} ⊆ ⋃ i, E i := by
    intro x hx
    have hxt : maxAbs x = t := hx
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
      (fun i : Fin d => |x i|)
    have heq : |x i| = t := hi.symm.trans hxt
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change x i = t ∨ x i = -t
    rcases le_or_gt 0 (x i) with h | h
    · exact Or.inl ((abs_of_nonneg h).symm.trans heq)
    · exact Or.inr (by rw [abs_of_neg h] at heq; linarith)
  exact measure_mono_null hsub (measure_iUnion_null_iff.mpr he)

theorem measure_frontier_zero {d : ℕ} [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hd : ∀ i, S i i = 1) (t : ℝ) :
    multivariateGaussian 0 S (frontier (maxAbs ⁻¹' Iic t)) = 0 :=
  measure_mono_null
    ((continuous_maxAbs.frontier_preimage_subset _).trans (preimage_mono (frontier_Iic_subset t)))
    (measure_level_zero hS hd t)

end MO501693

open Filter Set MeasureTheory ProbabilityTheory Function
open scoped Topology BigOperators Matrix.Norms.L2Operator

namespace MO501693

noncomputable def maxLaw {d : ℕ} [NeZero d] (S : Matrix (Fin d) (Fin d) ℝ) : Measure ℝ :=
  (multivariateGaussian 0 S).map maxAbs

local instance {d : ℕ} [NeZero d] (S : Matrix (Fin d) (Fin d) ℝ) :
    IsProbabilityMeasure (maxLaw S) :=
  Measure.isProbabilityMeasure_map continuous_maxAbs.measurable.aemeasurable

theorem cdf_cont {d : ℕ} [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hd : ∀ i, S i i = 1) : Continuous (cdf (maxLaw S)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hz : (maxLaw S) {x} = 0 := by
    rw [maxLaw, Measure.map_apply continuous_maxAbs.measurable (measurableSet_singleton x)]
    exact measure_level_zero hS hd x
  have h : ENNReal.ofReal (cdf (maxLaw S) x - leftLim (cdf (maxLaw S)) x) = 0 := by
    rw [← StieltjesFunction.measure_singleton, measure_cdf, hz]
  have heq : leftLim (cdf (maxLaw S)) x = cdf (maxLaw S) x := by
    exact le_antisymm (Monotone.leftLim_le (monotone_cdf _) le_rfl)
      (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h))
  exact continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp ((monotone_cdf _).continuousWithinAt_Iio_iff_leftLim_eq.mpr heq),
      (cdf (maxLaw S)).right_continuous x⟩

theorem pointwise_cdf {d : ℕ} [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    {T : ℕ → Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hd : ∀ i, S i i = 1)
    (hT : ∀ n, (T n).PosSemidef)
    (h : ∀ i j, Tendsto (fun n => T n i j) atTop (𝓝 (S i j))) (t : ℝ) :
    Tendsto (fun n => cdf (maxLaw (T n)) t) atTop (𝓝 (cdf (maxLaw S) t)) := by
  have hweak := weak_gaussian hS hT h
  have hz : (gauss S : Measure (EuclideanSpace ℝ (Fin d))) (frontier (maxAbs ⁻¹' Iic t)) = 0 :=
    measure_frontier_zero hS hd t
  have hmass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hz
  have hfin : (gauss S : Measure (EuclideanSpace ℝ (Fin d))) (maxAbs ⁻¹' Iic t) ≠ ⊤ :=
    measure_ne_top _ _
  simp_rw [cdf_eq_real _ _, measureReal_def, maxLaw, Measure.map_apply continuous_maxAbs.measurable measurableSet_Iic]
  exact (ENNReal.tendsto_toReal hfin).comp hmass

end MO501693


open Filter Set
open scoped Topology

namespace MO501693

theorem uniform_mono {F : ℝ → ℝ} {G : ℕ → ℝ → ℝ}
    (hc : Continuous F) (hm : Monotone F) (hg : ∀ n, Monotone (G n))
    (hlo : ∀ n x, 0 ≤ G n x) (hhi : ∀ n x, G n x ≤ 1)
    (hflo : ∀ x, 0 ≤ F x) (hfhi : ∀ x, F x ≤ 1)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    (hp : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (F x)))
    {e : ℝ} (he : 0 < e) : ∀ᶠ n in atTop, ∀ x, |G n x - F x| < e := by
  have he3 : 0 < e / 3 := by positivity
  have point (x : ℝ) : ∀ᶠ n in atTop, |G n x - F x| < e / 3 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (hp x) _ he3)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, F a < e / 3 := (hbot.eventually (gt_mem_nhds he3)).exists
  obtain ⟨b, hb⟩ : ∃ b : ℝ, 1 - e / 3 < F b :=
    (htop.eventually (lt_mem_nhds (by linarith : 1 - e / 3 < 1))).exists
  have loc (z : ℝ) : ∃ δ > 0, ∀ y, |y - z| < δ → |F y - F z| < e / 3 := by
    simpa [Real.dist_eq] using Metric.continuousAt_iff.mp (hc.continuousAt (x := z)) _ he3
  choose δ hδ hloc using loc
  let l (z : ℝ) := z - δ z / 2
  let u (z : ℝ) := z + δ z / 2
  have self (z : ℝ) : z ∈ Ioo (l z) (u z) := by
    have := hδ z
    constructor <;> dsimp [l, u] <;> linarith
  have closeL (z : ℝ) : |F (l z) - F z| < e / 3 := by
    apply hloc
    have := hδ z
    rw [abs_lt]
    dsimp [l]
    constructor <;> linarith
  have closeU (z : ℝ) : |F (u z) - F z| < e / 3 := by
    apply hloc
    have := hδ z
    rw [abs_lt]
    dsimp [u]
    constructor <;> linarith
  obtain ⟨s, hs⟩ := (isCompact_Icc (a := a) (b := b)).elim_finite_subcover
      (fun z : ℝ => Ioo (l z) (u z)) (fun _ => isOpen_Ioo)
      (fun z _ => mem_iUnion.mpr ⟨z, self z⟩)
  have anchors : ∀ᶠ n in atTop, ∀ z ∈ s,
      |G n (l z) - F (l z)| < e / 3 ∧ |G n (u z) - F (u z)| < e / 3 :=
    s.eventually_all.mpr fun z _ => (point (l z)).and (point (u z))
  filter_upwards [point a, point b, anchors] with n hna hnb hn x
  rw [abs_lt] at hna hnb ⊢
  by_cases hxa : x ≤ a
  · have g := hg n hxa
    have f := hm hxa
    constructor <;> linarith [hlo n x, hflo x]
  by_cases hbx : b ≤ x
  · have g := hg n hbx
    have f := hm hbx
    constructor <;> linarith [hhi n x, hfhi x]
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hs ⟨(lt_of_not_ge hxa).le, (lt_of_not_ge hbx).le⟩)
  obtain ⟨hzs, hx⟩ := mem_iUnion.mp hz
  have hz1 := (abs_lt.mp (hn z hzs).1)
  have hz2 := (abs_lt.mp (hn z hzs).2)
  have hl := abs_lt.mp (closeL z)
  have hu := abs_lt.mp (closeU z)
  have fl := hm hx.1.le
  have fu := hm hx.2.le
  have gl := hg n hx.1.le
  have gu := hg n hx.2.le
  constructor <;> linarith

end MO501693

open MeasureTheory ProbabilityTheory
open MO501693

/-- Weak convergence gives convergence at every threshold since the limiting maximum has no
atoms. Monotonicity and continuity of the limiting CDF give the uniform bound. -/
theorem OMA.solution : OMA.R_mo_501693_R1.H2 := by
  intro d hd0 S T hS hd hT h e he
  letI (U : Matrix (Fin d) (Fin d) ℝ) : IsProbabilityMeasure (maxLaw U) :=
    Measure.isProbabilityMeasure_map continuous_maxAbs.measurable.aemeasurable
  change (∀ᶠ n in Filter.atTop, ∀ t, |cdf (maxLaw (T n)) t - cdf (maxLaw S) t| < e)
  exact uniform_mono (cdf_cont hS hd) (monotone_cdf _) (fun _ => monotone_cdf _)
    (fun _ => cdf_nonneg _) (fun _ => cdf_le_one _) (cdf_nonneg _) (cdf_le_one _)
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) (pointwise_cdf hS hd hT h) he
