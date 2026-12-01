import OMAStatements.S_mo_470760
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace OMA.Mollification
open OMA.S_mo_470760 MeasureTheory ProbabilityTheory Set
open scoped ContDiff

private noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

private noncomputable def ρ := bump.normed volume

private theorem standard : IsMollifier ρ := by
  refine ⟨bump.contDiff_normed, bump.hasCompactSupport_normed, bump.nonneg_normed,
    bump.normed_neg, ?_, bump.integral_normed⟩
  rw [ρ,bump.support_normed_eq]
  intro z hz
  change dist z 0 < 1 at hz
  rw [Real.dist_eq,sub_zero,abs_lt] at hz
  exact ⟨hz.1.le,hz.2.le⟩

private theorem int_product {v : ℝ → ℝ} (h : Continuous v) :
    Integrable (fun z => ρ z * v z) := by
  exact ((bump.continuous_normed (μ := volume)).mul h).integrable_of_hasCompactSupport
    (bump.hasCompactSupport_normed.mul_right)

private noncomputable def moment := ∫ z : ℝ, ρ z*z^2

private theorem moment_pos : 0 < moment := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1/4:ℝ))
    ((bump.continuous_normed (μ := volume)).mul (continuous_id.pow 2))
    (bump.hasCompactSupport_normed.mul_right)
  · intro z; exact mul_nonneg (bump.nonneg_normed z) (sq_nonneg z)
  · have hh : (1/4:ℝ) ∈ Function.support ρ := by
      rw [ρ,bump.support_normed_eq]
      change dist (1/4:ℝ) 0 < 1
      norm_num [Real.dist_eq]
    exact mul_ne_zero hh (by norm_num)

private noncomputable def coeff (δ : ℝ) := ∫ z : ℝ, ρ z * Real.cos (δ*z)

private theorem loss_lower (δ : ℝ) (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    (2/Real.pi^2 * moment)*δ^2 ≤ 1-coeff δ := by
  have h (z : ℝ) : (2/Real.pi^2*δ^2)*(ρ z*z^2) ≤ ρ z - ρ z*Real.cos (δ*z) := by
    by_cases hz : z ∈ Function.support ρ
    · have hi := standard.2.2.2.2.1 hz
      have hle : |δ*z| ≤ Real.pi := by
        rw [abs_mul,abs_of_nonneg hδ]
        exact (mul_le_one₀ hd (abs_nonneg _) (abs_le.mpr hi)).trans (by linarith [Real.pi_gt_three])
      have hcos := Real.cos_le_one_sub_mul_cos_sq hle
      have hpos : 0 ≤ ρ z := bump.nonneg_normed z
      nlinarith only [mul_nonneg hpos (sub_nonneg.mpr hcos)]
    · have hzero : ρ z = 0 := Function.notMem_support.mp hz
      simp [hzero]
  have hρ : Integrable ρ := bump.integrable_normed
  have hm := int_product (continuous_id.pow 2)
  have hc := int_product (v := fun z : ℝ => Real.cos (δ*z)) (by fun_prop)
  have hi := integral_mono (hm.const_mul (2/Real.pi^2*δ^2)) (hρ.sub hc) h
  simp only [Pi.sub_apply] at hi
  rw [integral_const_mul,integral_sub hρ hc,standard.2.2.2.2.2] at hi
  change (2/Real.pi^2*δ^2)*moment ≤ 1-coeff δ at hi
  linarith only [hi,show (2/Real.pi^2*moment)*δ^2=(2/Real.pi^2*δ^2)*moment by ring]

private theorem moll_cos (δ x : ℝ) : mollify ρ Real.cos δ x = coeff δ * Real.cos x := by
  let s := fun z : ℝ => ρ z * Real.sin (δ*z)
  have he (z : ℝ) : s (-z) = -s z := by
    dsimp [s]
    rw [standard.2.2.2.1,mul_neg,Real.sin_neg,mul_neg]
  have hz : (∫ z, s z) = 0 := by
    have h := integral_neg_eq_self s volume
    simp_rw [he] at h
    rw [integral_neg] at h
    linarith
  have hc := int_product (v := fun z : ℝ => Real.cos (δ*z)) (by fun_prop)
  have hs := int_product (v := fun z : ℝ => Real.sin (δ*z)) (by fun_prop)
  unfold mollify
  calc
    _ = ∫ z : ℝ, (ρ z * Real.cos (δ*z))*Real.cos x + s z*Real.sin x := by
      congr 1
      funext z
      rw [Real.cos_sub]
      dsimp [s]
      ring
    _ = _ := by
      rw [integral_add (hc.mul_const _) (hs.mul_const _), integral_mul_const, integral_mul_const,hz]
      simp [coeff]

private theorem gauss_cos : (∫ y : ℝ, Real.cos y ∂gaussianReal 0 2) = Real.exp (-1) := by
  let μ := gaussianReal 0 2
  let g := fun y : ℝ => Complex.exp ((y:ℂ)*Complex.I)
  have hg : Integrable g μ :=
    (integrable_const (μ := μ) (1:ℝ)).mono' (by dsimp [g]; fun_prop) (by
      filter_upwards with y
      simp [g,Complex.norm_exp])
  have h := charFun_gaussianReal (μ := (0:ℝ)) (v := (2:NNReal)) (1:ℝ)
  rw [charFun_apply_real] at h
  have eq : (∫ y, g y ∂μ) = (Real.exp (-1) : ℂ) := by
    rw [Complex.ofReal_exp]
    simpa [g,μ] using h
  have hh := congrArg Complex.re eq
  rw [show (∫ y, g y ∂μ).re = ∫ y, (g y).re ∂μ from (integral_re hg).symm] at hh
  rw [Complex.ofReal_re] at hh
  simpa only [g,μ,Complex.exp_ofReal_mul_I_re] using hh

private theorem heat_abs {u : ℝ → ℝ} {M : ℝ} (hu : ∀ y, |u y| ≤ M) (t x : ℝ) :
    |heat u t x| ≤ M := by
  unfold heat
  calc
    _ ≤ ∫ y, |u (x+y)| ∂gaussianReal 0 (2*t.toNNReal) := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun y => u (x+y))
        (μ := gaussianReal 0 (2*t.toNNReal)))
    _ ≤ ∫ _ : ℝ, M ∂gaussianReal 0 (2*t.toNNReal) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_const M) (Filter.Eventually.of_forall fun y => hu (x+y))
    _ = _ := by simp

private theorem heat_values_le {u : ℝ → ℝ} {M : ℝ} (hu : ∀ y, |u y| ≤ M) (k : ℕ) :
    ∀ a ∈ heatValues k u, a ≤ M := by
  rintro _ ⟨t,x,ht,ht',rfl⟩
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.le ht')).trans (heat_abs hu t x)

private theorem values_nonempty (u : ℝ → ℝ) (k : ℕ) : (heatValues k u).Nonempty :=
  ⟨_,1,0,zero_lt_one,le_rfl,rfl⟩

private theorem error_eq (δ : ℝ) : (fun x => Real.cos x - mollify ρ Real.cos δ x) =
    fun x => (1-coeff δ)*Real.cos x := by
  funext x
  rw [moll_cos]
  ring

private theorem bounded_wave (a : ℝ) (k : ℕ) : BddAbove (heatValues k (fun x => a*Real.cos x)) :=
  ⟨|a|,heat_values_le (fun y => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one y)) k⟩

private theorem wave_lb (a : ℝ) (k : ℕ) :
    a * Real.exp (-1) ≤ heatNorm k (fun x => a * Real.cos x) := by
  have hb := bounded_wave a k
  have h : |a*Real.exp (-1)| ∈ heatValues k (fun x => a*Real.cos x) := by
    refine ⟨1,0,zero_lt_one,le_rfl,?_⟩
    simp [heat,integral_const_mul,gauss_cos]
  exact (le_abs_self _).trans (le_csSup hb h)

theorem result : type_of% @OMA.S_mo_470760.main := by
  refine ⟨ρ,Real.cos,standard,Real.contDiff_cos,Real.abs_cos_le_one,
    ⟨1,heat_values_le Real.abs_cos_le_one 1⟩,?_,?_⟩
  · intro δ _
    rw [error_eq]
    exact bounded_wave _ _
  intro C η hC hη
  let b := (2/Real.pi^2*moment)*Real.exp (-1)
  have hb : 0 < b := by dsimp [b]; positivity [moment_pos,Real.pi_pos]
  let m := min η (min 1 (b/(C+1)))
  have hm : 0 < m := lt_min hη (lt_min zero_lt_one (div_pos hb (by linarith)))
  obtain ⟨δ,hδ,hd⟩ := exists_between hm
  have hη' := hd.trans_le (min_le_left η _)
  have hsmall := hd.trans_le (min_le_right η _)
  have h₁ : δ < 1 := hsmall.trans_le (min_le_left _ _)
  have h₂ : δ < b/(C+1) := hsmall.trans_le (min_le_right _ _)
  have h₃ := (lt_div_iff₀ (by linarith : 0 < C+1)).mp h₂
  have h₄ : C*δ^2 < b := by
    nlinarith only [h₃,hδ,mul_nonneg (mul_nonneg hC.le hδ.le) (sub_nonneg.mpr h₁.le)]
  have hcos : heatNorm 1 Real.cos ≤ 1 := csSup_le (values_nonempty _ _) (heat_values_le Real.abs_cos_le_one _)
  refine ⟨δ,hδ,hη',?_⟩
  rw [error_eq]
  calc
    C*δ^4*heatNorm 1 Real.cos ≤ C*δ^4 := mul_le_of_le_one_right (by positivity) hcos
    _ < b*δ^2 := by nlinarith only [mul_lt_mul_of_pos_right h₄ (sq_pos_of_pos hδ)]
    _ ≤ (1-coeff δ)*Real.exp (-1) := by
      dsimp [b]
      nlinarith only [mul_le_mul_of_nonneg_right (loss_lower δ hδ.le h₁.le) (Real.exp_pos (-1)).le]
    _ ≤ _ := wave_lb _ _

end OMA.Mollification

theorem OMA.solution : type_of% @OMA.S_mo_470760.main := OMA.Mollification.result
