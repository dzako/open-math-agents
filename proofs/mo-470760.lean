import OMAStatements.S_mo_470760
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff

namespace OMA.Mollification470760

open OMA.S_mo_470760

private noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def rho : ℝ → ℝ := bump.normed volume

private theorem rho_supp : Function.support rho = Ioo (-1 : ℝ) 1 := by
  rw [rho, bump.support_normed_eq, Real.ball_eq_Ioo]
  norm_num [bump]

private theorem rho_mollifier : IsMollifier rho := by
  refine ⟨bump.contDiff_normed, bump.hasCompactSupport_normed, bump.nonneg_normed,
    bump.normed_neg, ?_, bump.integral_normed⟩
  exact rho_supp ▸ Ioo_subset_Icc_self

private theorem rho_integrable (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable (fun z => rho z * f z) := by
  have hρ := rho_mollifier.1.continuous
  exact (hρ.mul hf).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_right (f' := f) rho_mollifier.2.1)

private noncomputable def amplitude (δ : ℝ) : ℝ := ∫ z, rho z * Real.cos (δ * z)

private theorem amplitude_abs_le_one (δ : ℝ) : |amplitude δ| ≤ 1 := by
  have hρ := bump.integrable_normed (μ := volume)
  change Integrable rho at hρ
  have hmass := rho_mollifier.2.2.2.2.2
  have h := norm_integral_le_of_norm_le (f := fun z => rho z * Real.cos (δ * z)) hρ
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rho_mollifier.2.2.1 z)]
      exact mul_le_of_le_one_right (rho_mollifier.2.2.1 z) (Real.abs_cos_le_one _))
  simpa only [Real.norm_eq_abs, hmass, amplitude] using h

private theorem mollify_cos (δ x : ℝ) :
    mollify rho Real.cos δ x = amplitude δ * Real.cos x := by
  let f : ℝ → ℝ := fun z => rho z * Real.sin (δ * z)
  have hodd : (∫ z, f z) = 0 := by
    have h := integral_neg_eq_self f (volume : Measure ℝ)
    have heq : (fun z => f (-z)) = fun z => -(f z) := by
      funext z
      simp only [f, rho_mollifier.2.2.2.1, mul_neg, Real.sin_neg]
    rw [heq, integral_neg] at h
    linarith
  have hc := rho_integrable (fun z => Real.cos (δ * z)) (by fun_prop)
  have hs : Integrable f := rho_integrable (fun z => Real.sin (δ * z)) (by fun_prop)
  unfold mollify
  simp_rw [Real.cos_sub, mul_add]
  have heq (z : ℝ) : rho z * (Real.cos x * Real.cos (δ * z)) +
      rho z * (Real.sin x * Real.sin (δ * z)) =
      Real.cos x * (rho z * Real.cos (δ * z)) + Real.sin x * f z := by
    dsimp [f]
    ring
  simp_rw [heq]
  rw [integral_add (hc.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul,
    hodd, mul_zero, add_zero, mul_comm]
  rfl

private theorem moment_pos : 0 < ∫ z, rho z * z ^ 2 := by
  have hρ := rho_mollifier.1.continuous
  refine integral_pos_of_integrable_nonneg_nonzero (x := (1 / 2 : ℝ))
    (hρ.mul (by fun_prop)) (rho_integrable (fun z => z ^ 2) (by fun_prop))
    (fun z => mul_nonneg (rho_mollifier.2.2.1 z) (sq_nonneg z)) ?_
  have hz : (1 / 2 : ℝ) ∈ Function.support rho := by
    rw [rho_supp]
    norm_num
  exact mul_ne_zero (Function.mem_support.mp hz) (by norm_num)

private theorem amplitude_gap (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    (2 / Real.pi ^ 2 * (∫ z, rho z * z ^ 2)) * δ ^ 2 ≤ 1 - amplitude δ := by
  have hρ := bump.integrable_normed (μ := volume)
  change Integrable rho at hρ
  have hc := rho_integrable (fun z => Real.cos (δ * z)) (by fun_prop)
  have hs := rho_integrable (fun z => z ^ 2) (by fun_prop)
  have hmass := rho_mollifier.2.2.2.2.2
  calc
    _ = ∫ z, (2 / Real.pi ^ 2 * δ ^ 2) * (rho z * z ^ 2) := by
      rw [integral_const_mul]
      ring
    _ ≤ ∫ z, rho z - rho z * Real.cos (δ * z) := by
      apply integral_mono (hs.const_mul _) (hρ.sub hc)
      intro z
      by_cases hz : z ∈ Function.support rho
      · have hzr : |z| ≤ 1 := by
          rw [rho_supp] at hz
          exact abs_le.mpr ⟨hz.1.le, hz.2.le⟩
        have harg : |δ * z| ≤ Real.pi := by
          rw [abs_mul, abs_of_nonneg hδ]
          calc
            δ * |z| ≤ 1 * 1 := mul_le_mul hδ₁ hzr (abs_nonneg _) zero_le_one
            _ ≤ Real.pi := by linarith [Real.pi_gt_three]
        have h := Real.cos_le_one_sub_mul_cos_sq harg
        calc
          _ = rho z * ((2 / Real.pi ^ 2) * (δ * z) ^ 2) := by ring
          _ ≤ rho z * (1 - Real.cos (δ * z)) :=
            mul_le_mul_of_nonneg_left (by linarith) (rho_mollifier.2.2.1 z)
          _ = _ := by change _ = rho z - rho z * Real.cos (δ * z); ring
      · have hz0 : rho z = 0 := by simpa only [Function.mem_support, not_not] using hz
        simp [hz0]
    _ = _ := by rw [integral_sub hρ hc, hmass, amplitude]

private theorem gaussian_cos :
    (∫ y, Real.cos y ∂gaussianReal 0 2) = Real.exp (-1) := by
  have h := congrArg Complex.re (charFun_gaussianReal (μ := 0) (v := 2) 1)
  rw [charFun_apply_real] at h
  have hint : Integrable (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I))
      (gaussianReal 0 2) := by
    apply Integrable.of_bound (by fun_prop) 1
    exact Filter.Eventually.of_forall fun y => (Complex.norm_exp_ofReal_mul_I y).le
  have hre := integral_re hint
  change (∫ y, (Complex.exp ((y : ℂ) * Complex.I)).re ∂gaussianReal 0 2) =
    (∫ y, Complex.exp ((y : ℂ) * Complex.I) ∂gaussianReal 0 2).re at hre
  simp only [Complex.ofReal_one, one_mul] at h
  change (∫ y, Complex.exp ((y : ℂ) * Complex.I) ∂gaussianReal 0 2).re = _ at h
  rw [← hre] at h
  simpa [Complex.exp_ofReal_mul_I_re, Complex.exp_re] using h

private theorem heatValues_upper (k : ℕ) (u : ℝ → ℝ) {M : ℝ} (hM : ∀ x, |u x| ≤ M) :
    M ∈ upperBounds (heatValues k u) := by
  rintro a ⟨t, x, ht, ht₁, rfl⟩
  have hheat : |heat u t x| ≤ M := by
    have h := norm_integral_le_of_norm_le_const
      (μ := gaussianReal 0 (2 * t.toNNReal)) (f := fun y => u (x + y))
      (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hM (x + y))
    simpa [heat, Real.norm_eq_abs, Measure.real] using h
  calc
    t ^ k * |heat u t x| ≤ 1 * |heat u t x| :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht₁) (abs_nonneg _)
    _ ≤ M := by rwa [one_mul]

private theorem cos_error_bdd (δ : ℝ) :
    BddAbove (heatValues 3 (fun x => Real.cos x - mollify rho Real.cos δ x)) := by
  refine ⟨2, heatValues_upper _ _ fun x => ?_⟩
  rw [mollify_cos, ← one_sub_mul, abs_mul]
  have ha : |1 - amplitude δ| ≤ 2 := by
    calc
      |1 - amplitude δ| ≤ |(1 : ℝ)| + |amplitude δ| := abs_sub _ _
      _ ≤ 2 := by simp only [abs_one]; linarith [amplitude_abs_le_one δ]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)).trans ha

private theorem cos_error_lower (δ : ℝ) :
    Real.exp (-1) * (1 - amplitude δ) ≤
      heatNorm 3 (fun x => Real.cos x - mollify rho Real.cos δ x) := by
  have hheat : heat (fun x => Real.cos x - mollify rho Real.cos δ x) 1 0 =
      Real.exp (-1) * (1 - amplitude δ) := by
    unfold heat
    simp_rw [zero_add, mollify_cos, ← one_sub_mul]
    rw [integral_const_mul, mul_comm]
    norm_num [gaussian_cos]
  have hmem : |Real.exp (-1) * (1 - amplitude δ)| ∈
      heatValues 3 (fun x => Real.cos x - mollify rho Real.cos δ x) :=
    ⟨1, 0, zero_lt_one, le_rfl, by rw [hheat, one_pow, one_mul]⟩
  exact (le_abs_self _).trans (le_csSup (cos_error_bdd δ) hmem)

end OMA.Mollification470760

open OMA.S_mo_470760 OMA.Mollification470760 in
theorem OMA.solution : type_of% @OMA.S_mo_470760.main := by
  have hcos := heatValues_upper 1 Real.cos Real.abs_cos_le_one
  refine ⟨rho, Real.cos, rho_mollifier, Real.contDiff_cos, Real.abs_cos_le_one,
    ⟨1, hcos⟩, fun δ _ => cos_error_bdd δ, ?_⟩
  have hnorm : heatNorm 1 Real.cos ≤ 1 := by
    exact csSup_le ⟨_, 1, 0, zero_lt_one, le_rfl, rfl⟩ hcos
  intro C η hC hη
  let K := Real.exp (-1) * (2 / Real.pi ^ 2 * (∫ z, rho z * z ^ 2))
  have hK : 0 < K := by
    dsimp [K]
    have h := moment_pos
    positivity
  let δ := min (η / 2) (min 1 (K / (2 * C)))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδη : δ ≤ η / 2 := min_le_left _ _
  have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδK : δ ≤ K / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hCδ : C * δ < K := by
    have h := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp hδK
    linarith
  have hδsq : δ ^ 2 ≤ δ := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
  refine ⟨δ, hδ, by linarith, ?_⟩
  calc
    C * δ ^ 4 * heatNorm 1 Real.cos ≤ C * δ ^ 4 :=
      mul_le_of_le_one_right (by positivity) hnorm
    _ = (C * δ ^ 2) * δ ^ 2 := by ring
    _ < K * δ ^ 2 :=
      mul_lt_mul_of_pos_right
        ((mul_le_mul_of_nonneg_left hδsq hC.le).trans_lt hCδ) (by positivity)
    _ ≤ Real.exp (-1) * (1 - amplitude δ) := by
      dsimp [K]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (amplitude_gap δ hδ.le hδ₁) (Real.exp_pos _).le
    _ ≤ _ := cos_error_lower δ
