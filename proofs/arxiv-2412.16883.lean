import OMAStatements.S_arxiv_2412_16883
import Mathlib

namespace OMA.P_arxiv_2412_16883

open MeasureTheory Filter
open scoped Topology
open OMA.S_arxiv_2412_16883

lemma gauss_lip (t s : ℝ) :
    |Real.exp (-(t ^ 2) / 4) - Real.exp (-(s ^ 2) / 4)| ≤ |t - s| := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 4))
      (Real.exp (-(x ^ 2) / 4) * (-(2 * x) / 4)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 4) (-(2 * x) / 4) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 4
      simpa using this
    exact h1.exp
  have hL : LipschitzWith 1 (fun t : ℝ => Real.exp (-(t ^ 2) / 4)) := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    simp only [NNReal.coe_one]
    have he : 0 < Real.exp (-(x ^ 2) / 4) := Real.exp_pos _
    have h2 : |x| / 2 ≤ Real.exp (x ^ 2 / 4) := by
      have := Real.add_one_le_exp (x ^ 2 / 4)
      have hx : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      nlinarith [sq_nonneg (|x| - 2), abs_nonneg x]
    have h3 : Real.exp (-(x ^ 2) / 4) * Real.exp (x ^ 2 / 4) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    rw [abs_mul, abs_of_pos he, abs_div, abs_neg, abs_mul]
    norm_num
    nlinarith [abs_nonneg x]
  have := hL.dist_le_mul t s
  simpa [Real.dist_eq] using this

lemma sqrt_lik {X : Type} {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (G : X → EuclideanSpace ℝ (Fin d)) (w : X) :
    Real.sqrt (likelihood y G w) = Real.exp (-(‖y - G w‖ ^ 2) / 4) := by
  unfold likelihood
  rw [← Real.exp_half]
  congr 1
  ring

lemma lik_pos {X : Type} {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (G : X → EuclideanSpace ℝ (Fin d)) (w : X) : 0 < likelihood y G w :=
  Real.exp_pos _

lemma lik_le_one {X : Type} {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (G : X → EuclideanSpace ℝ (Fin d)) (w : X) : likelihood y G w ≤ 1 := by
  unfold likelihood
  rw [Real.exp_le_one_iff]
  have := sq_nonneg ‖y - G w‖
  linarith

lemma sqrt_lik_sub {X : Type} {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (G H : X → EuclideanSpace ℝ (Fin d)) (w : X) :
    |Real.sqrt (likelihood y G w) - Real.sqrt (likelihood y H w)| ≤ ‖H w - G w‖ := by
  rw [sqrt_lik, sqrt_lik]
  refine (gauss_lip _ _).trans ?_
  have := abs_norm_sub_norm_le (y - G w) (y - H w)
  have e : y - G w - (y - H w) = H w - G w := by abel
  rw [e] at this
  exact this

lemma lik_sub {X : Type} {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (G H : X → EuclideanSpace ℝ (Fin d)) (w : X) :
    |likelihood y G w - likelihood y H w| ≤ 2 * ‖H w - G w‖ := by
  have hG := Real.sq_sqrt (lik_pos y G w).le
  have hH := Real.sq_sqrt (lik_pos y H w).le
  have s1 := Real.sqrt_le_one.mpr (lik_le_one y G w)
  have s2 := Real.sqrt_le_one.mpr (lik_le_one y H w)
  have n1 := Real.sqrt_nonneg (likelihood y G w)
  have n2 := Real.sqrt_nonneg (likelihood y H w)
  have hb := sqrt_lik_sub y G H w
  set a := Real.sqrt (likelihood y G w)
  set b := Real.sqrt (likelihood y H w)
  have e : likelihood y G w - likelihood y H w = (a - b) * (a + b) := by
    rw [← hG, ← hH]; ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a + b)]
  have := abs_nonneg (a - b)
  nlinarith

lemma lik_meas {X : Type} [MeasurableSpace X] {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (G : X → EuclideanSpace ℝ (Fin d)) (hG : Measurable G) :
    Measurable (likelihood y G) := by
  unfold likelihood
  exact Real.measurable_exp.comp ((((hG.const_sub y).norm).pow_const 2).neg.div_const 2)

lemma lik_int {X : Type} [MeasurableSpace X] {d : ℕ} (μ : Measure X) [IsFiniteMeasure μ]
    (y : EuclideanSpace ℝ (Fin d))
    (G : X → EuclideanSpace ℝ (Fin d)) (hG : Measurable G) :
    Integrable (likelihood y G) μ := by
  refine Integrable.of_bound (lik_meas y G hG).aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (lik_pos y G w)]
  exact lik_le_one y G w

lemma evidence_pos {X : Type} [MeasurableSpace X] {d : ℕ} (μ : Measure X)
    [IsProbabilityMeasure μ] (y : EuclideanSpace ℝ (Fin d))
    (G : X → EuclideanSpace ℝ (Fin d)) (hG : Measurable G) : 0 < evidence μ y G := by
  unfold evidence
  rw [integral_pos_iff_support_of_nonneg (fun w => (lik_pos y G w).le) (lik_int μ y G hG)]
  have : Function.support (likelihood y G) = Set.univ := by
    ext w; simp [(lik_pos y G w).ne']
  rw [this]
  simp

lemma l2_bound {X : Type} [MeasurableSpace X] {d : ℕ} (μ : Measure X)
    (f : X → EuclideanSpace ℝ (Fin d)) (hf : Measurable f) (ε : ℝ) (hε : 0 < ε)
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal ε) :
    MemLp f 2 μ ∧ ∫ w, ‖f w‖ ^ 2 ∂μ ≤ ε ^ 2 := by
  have hm : MemLp f 2 μ := ⟨hf.aestronglyMeasurable, lt_of_le_of_lt h ENNReal.ofReal_lt_top⟩
  refine ⟨hm, ?_⟩
  have e := hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [e] at h
  have h2 : ((2 : ENNReal)).toReal = 2 := by norm_num
  simp only [h2] at h
  have hI : 0 ≤ ∫ w, ‖f w‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun w => by positivity
  rw [ENNReal.ofReal_le_ofReal_iff hε.le] at h
  have e2 : (fun w => ‖f w‖ ^ (2 : ℝ)) = fun w => ‖f w‖ ^ 2 := by
    funext w; exact Real.rpow_two _
  rw [e2] at h hI
  have hs : (∫ w, ‖f w‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ = Real.sqrt (∫ w, ‖f w‖ ^ 2 ∂μ) := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rw [hs] at h
  have := Real.sq_sqrt hI
  nlinarith [Real.sqrt_nonneg (∫ w, ‖f w‖ ^ 2 ∂μ)]

lemma evidence_diff {X : Type} [MeasurableSpace X] {d : ℕ} (μ : Measure X)
    [IsProbabilityMeasure μ] (y : EuclideanSpace ℝ (Fin d))
    (G H : X → EuclideanSpace ℝ (Fin d)) (hG : Measurable G) (hH : Measurable H)
    (hm : MemLp (H - G) 2 μ) (ε : ℝ) (hε : 0 < ε)
    (hI : ∫ w, ‖(H - G) w‖ ^ 2 ∂μ ≤ ε ^ 2) :
    |evidence μ y G - evidence μ y H| ≤ 2 * ε := by
  unfold evidence
  rw [← integral_sub (lik_int μ y G hG) (lik_int μ y H hH)]
  have hsq : Integrable (fun w => ‖(H - G) w‖ ^ 2) μ := hm.integrable_norm_pow' (p := 2)
  have hbi : Integrable (fun w => ε + ‖(H - G) w‖ ^ 2 / ε) μ :=
    (integrable_const ε).add (hsq.div_const ε)
  calc |∫ w, (likelihood y G w - likelihood y H w) ∂μ|
      ≤ ∫ w, |likelihood y G w - likelihood y H w| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ w, (ε + ‖(H - G) w‖ ^ 2 / ε) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun w => abs_nonneg _) hbi
          (ae_of_all _ fun w => ?_)
        have h1 := lik_sub y G H w
        have h2 : 2 * ‖(H - G) w‖ ≤ ε + ‖(H - G) w‖ ^ 2 / ε := by
          have h3 : 2 * ‖(H - G) w‖ - ε ≤ ‖(H - G) w‖ ^ 2 / ε := by
            rw [le_div_iff₀ hε]
            nlinarith [sq_nonneg (‖(H - G) w‖ - ε)]
          linarith
        simp only [Pi.sub_apply] at h2 ⊢
        linarith
    _ = ε + (∫ w, ‖(H - G) w‖ ^ 2 ∂μ) / ε := by
        rw [integral_add (integrable_const ε) (hsq.div_const ε), integral_const,
          integral_div]
        simp
    _ ≤ 2 * ε := by
        have : (∫ w, ‖(H - G) w‖ ^ 2 ∂μ) / ε ≤ ε := by
          rw [div_le_iff₀ hε]; nlinarith
        linarith

lemma hell_bound {X : Type} [MeasurableSpace X] {d : ℕ} (μ : Measure X)
    [IsProbabilityMeasure μ] (y : EuclideanSpace ℝ (Fin d))
    (G H : X → EuclideanSpace ℝ (Fin d)) (hG : Measurable G)
    (hm : MemLp (H - G) 2 μ) :
    ∫ w, (Real.sqrt (likelihood y G w / evidence μ y G) -
          Real.sqrt (likelihood y H w / evidence μ y H)) ^ 2 ∂μ ≤
      2 / evidence μ y G * ∫ w, ‖(H - G) w‖ ^ 2 ∂μ +
        2 * (1 / Real.sqrt (evidence μ y G) - 1 / Real.sqrt (evidence μ y H)) ^ 2 := by
  have ha := evidence_pos μ y G hG
  set a := evidence μ y G
  set b := evidence μ y H
  set D := 1 / Real.sqrt a - 1 / Real.sqrt b
  have hsq : Integrable (fun w => ‖(H - G) w‖ ^ 2) μ := hm.integrable_norm_pow' (p := 2)
  have hbi : Integrable (fun w => 2 / a * ‖(H - G) w‖ ^ 2 + 2 * D ^ 2) μ :=
    (hsq.const_mul (2 / a)).add (integrable_const _)
  calc _ ≤ ∫ w, (2 / a * ‖(H - G) w‖ ^ 2 + 2 * D ^ 2) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) hbi
          (ae_of_all _ fun w => ?_)
        have hsa := Real.sqrt_pos.mpr ha
        dsimp only
        rw [Real.sqrt_div (lik_pos y G w).le, Real.sqrt_div (lik_pos y H w).le]
        have hb1 := sqrt_lik_sub y G H w
        have s2 := Real.sqrt_le_one.mpr (lik_le_one y H w)
        have n2 := Real.sqrt_nonneg (likelihood y H w)
        have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
        set sG := Real.sqrt (likelihood y G w)
        set sH := Real.sqrt (likelihood y H w)
        have e : sG / Real.sqrt a - sH / Real.sqrt b = (sG - sH) / Real.sqrt a + sH * D := by
          simp only [D]; field_simp; ring
        have hx : ((sG - sH) / Real.sqrt a) ^ 2 ≤ 2 / a * ‖(H - G) w‖ ^ 2 / 2 := by
          rw [div_pow, hsqa]
          have : (sG - sH) ^ 2 ≤ ‖(H - G) w‖ ^ 2 := by
            simp only [Pi.sub_apply]
            exact sq_le_sq' (abs_le.mp hb1).1 (abs_le.mp hb1).2
          rw [div_le_iff₀ ha]
          have e2 : 2 / a * ‖(H - G) w‖ ^ 2 / 2 * a = ‖(H - G) w‖ ^ 2 := by
            field_simp
          rw [e2]; exact this
        have hy : (sH * D) ^ 2 ≤ D ^ 2 := by
          rw [mul_pow]
          have : sH ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg D]
        rw [e]
        nlinarith [sq_nonneg ((sG - sH) / Real.sqrt a - sH * D)]
    _ = _ := by
        rw [integral_add (hsq.const_mul (2 / a)) (integrable_const _), integral_const,
          integral_const_mul]
        simp

theorem solution_main : type_of% @OMA.S_arxiv_2412_16883.main := by
  intro X _ μ _ d y G Gε hG hGε hL
  have ha := evidence_pos μ y G hG
  set a := evidence μ y G with ha_def
  have hbound : ∀ ε > 0, hellinger μ y G (Gε ε) ≤
      Real.sqrt ((2 / a * ε ^ 2 +
        2 * (1 / Real.sqrt a - 1 / Real.sqrt (evidence μ y (Gε ε))) ^ 2) / 2) := by
    intro ε hε
    obtain ⟨hm, hI⟩ := l2_bound μ (Gε ε - G) ((hGε ε).sub hG) ε hε (hL ε hε)
    unfold hellinger
    apply Real.sqrt_le_sqrt
    have h1 := hell_bound μ y G (Gε ε) hG hm
    have h2a : 0 ≤ 2 / a := by positivity
    have h3 := mul_le_mul_of_nonneg_left hI h2a
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hb : Tendsto (fun ε => evidence μ y (Gε ε)) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 (0 : ℝ)) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun ε hε => ?_) h2
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨hm, hI⟩ := l2_bound μ (Gε ε - G) ((hGε ε).sub hG) ε hε' (hL ε hε')
    have := evidence_diff μ y G (Gε ε) hG (hGε ε) hm ε hε' hI
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact this
  have hε0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsb : Tendsto (fun ε => 1 / Real.sqrt (evidence μ y (Gε ε))) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / Real.sqrt a)) := tendsto_const_nhds.div hb.sqrt hsa
  have full := ((((hε0.pow 2).const_mul (2 / a)).add
    (((tendsto_const_nhds (x := 1 / Real.sqrt a)).sub hsb).pow 2 |>.const_mul 2)).div_const 2).sqrt
  have hlim : Real.sqrt ((2 / a * (0 : ℝ) ^ 2 +
      2 * (1 / Real.sqrt a - 1 / Real.sqrt a) ^ 2) / 2) = 0 := by simp
  rw [hlim] at full
  exact squeeze_zero' (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε) full

end OMA.P_arxiv_2412_16883

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16883.main :=
  OMA.P_arxiv_2412_16883.solution_main
