import OMAStatements.S_mo_480883
import Mathlib

namespace MO480883Proof

open MeasureTheory FourierTransform Real
open scoped ContDiff

/-! ### Section 1: Elementary trigonometric and logarithmic inequalities -/

private noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

private lemma eChar_continuous : Continuous eChar := by
  unfold eChar
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]

private lemma eChar_mul (a b : ℝ) : eChar a * eChar b = eChar (a + b) := by
  simp only [eChar, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eChar_norm (t : ℝ) : ‖eChar t‖ = 1 := by
  unfold eChar
  have h : (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma fourierChar_coe_eq_eChar (t : ℝ) : (𝐞 t : ℂ) = eChar t := by
  rw [Real.fourierChar_apply, eChar]
  congr 1
  push_cast
  ring

private lemma norm_eChar_sub_one_sq (t : ℝ) :
    ‖eChar t - 1‖ ^ 2 = 4 * Real.sin (Real.pi * t) ^ 2 := by
  have h1 : eChar t - 1 =
      Complex.ofReal (Real.cos (2 * Real.pi * t) - 1) +
        Complex.ofReal (Real.sin (2 * Real.pi * t)) * Complex.I := by
    unfold eChar
    have he : (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [he, Complex.exp_mul_I]
    push_cast
    ring
  rw [h1, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  have hcos : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
    have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
    rw [h2, Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
    linarith
  have hsin : Real.sin (2 * Real.pi * t) = 2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
    have h2 : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
    rw [h2, Real.sin_two_mul]
  rw [hcos, hsin]
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
  nlinarith [sq_nonneg (Real.sin (Real.pi * t))]

private lemma norm_eChar_sub_one_sq_le_four (t : ℝ) :
    ‖eChar t - 1‖ ^ 2 ≤ 4 := by
  rw [norm_eChar_sub_one_sq]
  have h : Real.sin (Real.pi * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  linarith

private lemma norm_eChar_sub_one_sq_le_sq (t : ℝ) :
    ‖eChar t - 1‖ ^ 2 ≤ 4 * Real.pi ^ 2 * t ^ 2 := by
  rw [norm_eChar_sub_one_sq]
  have h : |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
  have hsq : Real.sin (Real.pi * t) ^ 2 ≤ (Real.pi * t) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (Real.pi * t)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith

private lemma lintegral_inv_sq_Ioc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ h in Set.Ioc a b, ENNReal.ofReal (h⁻¹ ^ 2) = ENNReal.ofReal (a⁻¹ - b⁻¹) := by
  have hint : IntegrableOn (fun h : ℝ => h⁻¹ ^ 2) (Set.Ioc a b) volume := by
    have hcont : ContinuousOn (fun h : ℝ => h⁻¹ ^ 2) (Set.Icc a b) := by
      refine ContinuousOn.pow ?_ 2
      refine ContinuousOn.inv₀ continuousOn_id fun x hx => ne_of_gt (lt_of_lt_of_le ha hx.1)
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  congr 1
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => -t⁻¹) (x⁻¹ ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    have hd : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0
    have hd2 : HasDerivAt (fun t : ℝ => -t⁻¹) (-(-(x ^ 2)⁻¹)) x := hd.neg
    convert hd2 using 1
    rw [neg_neg, inv_pow]
  have hint' : IntervalIntegrable (fun h : ℝ => h⁻¹ ^ 2) volume a b := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint']
  ring

private lemma lintegral_inv_Ioc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ x in Set.Ioc a b, ENNReal.ofReal x⁻¹ = ENNReal.ofReal (Real.log b - Real.log a) := by
  have hint : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc a b) volume := by
    have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Icc a b) :=
      ContinuousOn.inv₀ continuousOn_id fun x hx => ne_of_gt (lt_of_lt_of_le ha hx.1)
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => inv_nonneg.mpr (lt_trans ha hx.1).le)]
  congr 1
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt Real.log x⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le ha hx.1))
  have hint' : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b := by
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint'

private lemma lintegral_inv_sq_mul_eChar_le (ξ : ℝ) :
    ∫⁻ h in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2) ≤
      ENNReal.ofReal ((4 * Real.pi ^ 2 + 4) * |ξ|) := by
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : ∀ h : ℝ, h⁻¹ ^ 2 * ‖eChar (h * 0) - 1‖ ^ 2 = 0 := fun h => by
      rw [mul_zero, eChar_zero, sub_self, norm_zero]
      ring
    simp_rw [h0]
    simp
  have hξpos : 0 < |ξ| := abs_pos.mpr hξ
  by_cases hle : |ξ| ≤ 1
  · calc
      ∫⁻ h in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2)
          ≤ ∫⁻ _h in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * Real.pi ^ 2 * ξ ^ 2) := by
        refine setLIntegral_mono' measurableSet_Ioo fun h hh => ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos : h ≠ 0 := ne_of_gt hh.1
        have hbd := norm_eChar_sub_one_sq_le_sq (h * ξ)
        have h1 : h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2 ≤
            h⁻¹ ^ 2 * (4 * Real.pi ^ 2 * (h * ξ) ^ 2) :=
          mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
        have h2 : h⁻¹ ^ 2 * (4 * Real.pi ^ 2 * (h * ξ) ^ 2) = 4 * Real.pi ^ 2 * ξ ^ 2 := by
          field_simp [hpos]
        linarith
      _ = ENNReal.ofReal (4 * Real.pi ^ 2 * ξ ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ioo]
        simp
      _ ≤ ENNReal.ofReal ((4 * Real.pi ^ 2 + 4) * |ξ|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : ξ ^ 2 ≤ |ξ| := by
          rw [← sq_abs ξ]
          nlinarith
        nlinarith [sq_nonneg Real.pi]
  · have hgt : 1 < |ξ| := lt_of_not_ge hle
    let c : ℝ := |ξ|⁻¹
    have hcpos : 0 < c := inv_pos.mpr hξpos
    have hclt : c < 1 := inv_lt_one_of_one_lt₀ hgt
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioc 0 c ∪ Set.Ioc c 1 := fun x hx => by
      by_cases hxc : x ≤ c
      · exact Or.inl ⟨hx.1, hxc⟩
      · exact Or.inr ⟨lt_of_not_ge hxc, hx.2.le⟩
    have h1 : ∫⁻ h in Set.Ioc (0 : ℝ) c,
        ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2) ≤
        ENNReal.ofReal (4 * Real.pi ^ 2 * |ξ|) := by
      calc
        ∫⁻ h in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2)
            ≤ ∫⁻ _h in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (4 * Real.pi ^ 2 * ξ ^ 2) := by
          refine setLIntegral_mono' measurableSet_Ioc fun h hh => ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have hpos : h ≠ 0 := ne_of_gt hh.1
          have hbd := norm_eChar_sub_one_sq_le_sq (h * ξ)
          have ha := mul_le_mul_of_nonneg_left hbd (sq_nonneg h⁻¹)
          have hb : h⁻¹ ^ 2 * (4 * Real.pi ^ 2 * (h * ξ) ^ 2) = 4 * Real.pi ^ 2 * ξ ^ 2 := by
            field_simp [hpos]
          linarith
        _ = ENNReal.ofReal (4 * Real.pi ^ 2 * ξ ^ 2) * ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        _ = ENNReal.ofReal (4 * Real.pi ^ 2 * |ξ|) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have : ξ ^ 2 * |ξ|⁻¹ = |ξ| := by
            rw [← sq_abs ξ]
            field_simp [ne_of_gt hξpos]
          dsimp [c]
          nlinarith
    have h2 : ∫⁻ h in Set.Ioc c 1,
        ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2) ≤
        ENNReal.ofReal (4 * |ξ|) := by
      calc
        ∫⁻ h in Set.Ioc c 1, ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2)
            ≤ ∫⁻ h in Set.Ioc c 1, ENNReal.ofReal (4 * h⁻¹ ^ 2) := by
          refine setLIntegral_mono' measurableSet_Ioc fun h _ => ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have hbd := norm_eChar_sub_one_sq_le_four (h * ξ)
          nlinarith [sq_nonneg h⁻¹]
        _ = ENNReal.ofReal 4 * ∫⁻ h in Set.Ioc c 1, ENNReal.ofReal (h⁻¹ ^ 2) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioc fun h _ => ?_
          rw [ENNReal.ofReal_mul (by norm_num)]
        _ = ENNReal.ofReal 4 * ENNReal.ofReal (c⁻¹ - 1⁻¹) := by
          rw [lintegral_inv_sq_Ioc c 1 hcpos hclt.le]
        _ ≤ ENNReal.ofReal (4 * |ξ|) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [c]
          rw [inv_inv]
          linarith
    calc
      ∫⁻ h in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2)
          ≤ ∫⁻ h in Set.Ioc 0 c ∪ Set.Ioc c 1,
              ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2) :=
        lintegral_mono_set hsub
      _ ≤ (∫⁻ h in Set.Ioc 0 c, ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2)) +
          (∫⁻ h in Set.Ioc c 1, ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2)) :=
        lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (4 * Real.pi ^ 2 * |ξ|) + ENNReal.ofReal (4 * |ξ|) := add_le_add h1 h2
      _ = ENNReal.ofReal ((4 * Real.pi ^ 2 + 4) * |ξ|) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

private lemma lintegral_inv_sq_mul_eChar_ge (m : ℤ) :
    ENNReal.ofReal |(m : ℝ)| ≤
      ∫⁻ h in Set.Ioo (0 : ℝ) (1 / 4),
        ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * (m : ℝ)) - 1‖ ^ 2) := by
  by_cases hm : m = 0
  · subst hm
    simp
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
    exact_mod_cast this
  have hmpos : (0 : ℝ) < |(m : ℝ)| := lt_of_lt_of_le zero_lt_one hm1
  let a : ℝ := (6 * |(m : ℝ)|)⁻¹
  let b : ℝ := (4 * |(m : ℝ)|)⁻¹
  have ha_pos : 0 < a := by positivity
  have hab : a < b := by
    dsimp [a, b]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  have hb_le : b ≤ 1 / 4 := by
    dsimp [b]
    rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) (1 / 4) := fun h hh =>
    ⟨lt_trans ha_pos hh.1, lt_of_lt_of_le hh.2 hb_le⟩
  have hpt : ∀ h ∈ Set.Ioo a b,
      ENNReal.ofReal (16 * |(m : ℝ)| ^ 2) ≤
        ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * (m : ℝ)) - 1‖ ^ 2) := by
    intro h hh
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_eChar_sub_one_sq]
    have hsin_eq : Real.sin (Real.pi * (h * (m : ℝ))) ^ 2 =
        Real.sin (Real.pi * h * |(m : ℝ)|) ^ 2 := by
      rcases le_or_gt 0 (m : ℝ) with hmp | hmn
      · rw [abs_of_nonneg hmp, mul_assoc]
      · rw [abs_of_neg hmn]
        have : Real.pi * h * -(m : ℝ) = -(Real.pi * (h * (m : ℝ))) := by ring
        rw [this, Real.sin_neg, neg_sq]
    rw [hsin_eq]
    have hu_lo : Real.pi / 6 ≤ Real.pi * h * |(m : ℝ)| := by
      have hh1 : (6 * |(m : ℝ)|)⁻¹ < h := hh.1
      have h1 : 1 / 6 < h * |(m : ℝ)| := by
        have := mul_lt_mul_of_pos_right hh1 hmpos
        field_simp [ne_of_gt hmpos] at this ⊢
        linarith
      nlinarith [Real.pi_pos]
    have hu_hi : Real.pi * h * |(m : ℝ)| ≤ Real.pi / 2 := by
      have hh2 : h < (4 * |(m : ℝ)|)⁻¹ := hh.2
      have h1 : h * |(m : ℝ)| < 1 / 4 := by
        have := mul_lt_mul_of_pos_right hh2 hmpos
        field_simp [ne_of_gt hmpos] at this ⊢
        linarith
      nlinarith [Real.pi_pos]
    have hsin_ge : (1 / 2 : ℝ) ≤ Real.sin (Real.pi * h * |(m : ℝ)|) := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu_hi hu_lo
    have h4sin : 1 ≤ 4 * Real.sin (Real.pi * h * |(m : ℝ)|) ^ 2 := by nlinarith
    have hinv_ge : 4 * |(m : ℝ)| ≤ h⁻¹ := by
      have hhpos : 0 < h := lt_trans ha_pos hh.1
      have hh2 : h ≤ (4 * |(m : ℝ)|)⁻¹ := hh.2.le
      have := inv_anti₀ hhpos hh2
      rwa [inv_inv] at this
    have hinv_sq : 16 * |(m : ℝ)| ^ 2 ≤ h⁻¹ ^ 2 := by nlinarith
    nlinarith
  calc
    ENNReal.ofReal |(m : ℝ)|
        ≤ ENNReal.ofReal (16 * |(m : ℝ)| ^ 2 * (b - a)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [a, b]
      have hba : (4 * |(m : ℝ)|)⁻¹ - (6 * |(m : ℝ)|)⁻¹ = (12 * |(m : ℝ)|)⁻¹ := by
        field_simp [ne_of_gt hmpos]
        ring
      rw [hba]
      have hcalc : 16 * |(m : ℝ)| ^ 2 * (12 * |(m : ℝ)|)⁻¹ = (4 / 3) * |(m : ℝ)| := by
        field_simp [ne_of_gt hmpos]
        ring
      rw [hcalc]
      linarith
    _ = ∫⁻ _h in Set.Ioo a b, ENNReal.ofReal (16 * |(m : ℝ)| ^ 2) := by
      rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ h in Set.Ioo a b,
        ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * (m : ℝ)) - 1‖ ^ 2) :=
      setLIntegral_mono' measurableSet_Ioo hpt
    _ ≤ ∫⁻ h in Set.Ioo (0 : ℝ) (1 / 4),
        ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * (m : ℝ)) - 1‖ ^ 2) :=
      lintegral_mono_set hsub

private lemma log_one_add_le_four_rpow (u : ℝ) (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ 4 * u ^ (1 / 4 : ℝ) := by
  let w : ℝ := u ^ (1 / 4 : ℝ)
  have hw : 0 ≤ w := Real.rpow_nonneg hu _
  have hw4 : w ^ 4 = u := by
    dsimp [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu]
    norm_num
  have h1 : 1 + u ≤ (1 + w) ^ 4 := by
    rw [← hw4]
    have : (1 + w) ^ 4 - (1 + w ^ 4) = 4 * w + 6 * w ^ 2 + 4 * w ^ 3 := by ring
    nlinarith [sq_nonneg w, pow_nonneg hw 3]
  have hlog1 : Real.log (1 + u) ≤ Real.log ((1 + w) ^ 4) :=
    Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at hlog1
  have hlog2 : Real.log (1 + w) ≤ w := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + w)
    linarith
  push_cast at hlog1
  linarith

private lemma lintegral_log_sq_div_sq_le (r : ℝ) (hr : 0 < r) :
    ∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.log (1 + h / r) ^ 2 * h⁻¹ ^ 2) ≤
      ENNReal.ofReal (33 / r) := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 r ∪ Set.Ioi r := fun h hh => by
    by_cases hle : h ≤ r
    · exact Or.inl ⟨hh, hle⟩
    · exact Or.inr (lt_of_not_ge hle)
  have h1 : ∫⁻ h in Set.Ioc (0 : ℝ) r,
      ENNReal.ofReal (Real.log (1 + h / r) ^ 2 * h⁻¹ ^ 2) ≤ ENNReal.ofReal (1 / r) := by
    calc
      ∫⁻ h in Set.Ioc (0 : ℝ) r, ENNReal.ofReal (Real.log (1 + h / r) ^ 2 * h⁻¹ ^ 2)
          ≤ ∫⁻ _h in Set.Ioc (0 : ℝ) r, ENNReal.ofReal (r⁻¹ ^ 2) := by
        refine setLIntegral_mono' measurableSet_Ioc fun h hh => ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos : 0 < h := hh.1
        have hlog0 : 0 ≤ Real.log (1 + h / r) :=
          Real.log_nonneg (by linarith [div_nonneg hpos.le hr.le])
        have hlog : Real.log (1 + h / r) ≤ h / r := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + h / r)
          linarith
        have hsq : Real.log (1 + h / r) ^ 2 ≤ (h / r) ^ 2 :=
          pow_le_pow_left₀ hlog0 hlog 2
        have hmul : (h / r) ^ 2 * h⁻¹ ^ 2 = r⁻¹ ^ 2 := by
          field_simp [ne_of_gt hpos, ne_of_gt hr]
        nlinarith [sq_nonneg h⁻¹]
      _ = ENNReal.ofReal (r⁻¹ ^ 2) * ENNReal.ofReal r := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (1 / r) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        field_simp [ne_of_gt hr]
  have h2 : ∫⁻ h in Set.Ioi r,
      ENNReal.ofReal (Real.log (1 + h / r) ^ 2 * h⁻¹ ^ 2) ≤ ENNReal.ofReal (32 / r) := by
    have hrpow_int : IntegrableOn (fun h : ℝ => h ^ (-(3 / 2 : ℝ))) (Set.Ioi r) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hr
    have hrpow_val : ∫ h in Set.Ioi r, h ^ (-(3 / 2 : ℝ)) = 2 * r ^ (-(1 / 2 : ℝ)) := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) hr]
      norm_num
      ring
    calc
      ∫⁻ h in Set.Ioi r, ENNReal.ofReal (Real.log (1 + h / r) ^ 2 * h⁻¹ ^ 2)
          ≤ ∫⁻ h in Set.Ioi r,
              ENNReal.ofReal (16 * r ^ (-(1 / 2 : ℝ)) * h ^ (-(3 / 2 : ℝ))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun h hh => ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hpos : 0 < h := lt_trans hr hh
        have hdiv : 0 ≤ h / r := div_nonneg hpos.le hr.le
        have hlog0 : 0 ≤ Real.log (1 + h / r) := Real.log_nonneg (by linarith)
        have hlog := log_one_add_le_four_rpow (h / r) hdiv
        have hsq : Real.log (1 + h / r) ^ 2 ≤ (4 * (h / r) ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog0 hlog 2
        have hpow : (4 * (h / r) ^ (1 / 4 : ℝ)) ^ 2 * h⁻¹ ^ 2 =
            16 * r ^ (-(1 / 2 : ℝ)) * h ^ (-(3 / 2 : ℝ)) := by
          have hA : ((h / r) ^ (1 / 4 : ℝ)) ^ 2 = h ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hdiv]
            norm_num
            rw [Real.div_rpow hpos.le hr.le, div_eq_mul_inv, ← Real.rpow_neg hr.le]
          have hB : h ^ (1 / 2 : ℝ) * h⁻¹ ^ 2 = h ^ (-(3 / 2 : ℝ)) := by
            have hinv2 : h⁻¹ ^ 2 = h ^ (-2 : ℝ) := by
              rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hpos.le]
              norm_num
            rw [hinv2, ← Real.rpow_add hpos]
            norm_num
          calc
            (4 * (h / r) ^ (1 / 4 : ℝ)) ^ 2 * h⁻¹ ^ 2
                = 16 * ((h / r) ^ (1 / 4 : ℝ)) ^ 2 * h⁻¹ ^ 2 := by ring
            _ = 16 * (h ^ (1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ))) * h⁻¹ ^ 2 := by rw [hA]
            _ = 16 * r ^ (-(1 / 2 : ℝ)) * (h ^ (1 / 2 : ℝ) * h⁻¹ ^ 2) := by ring
            _ = 16 * r ^ (-(1 / 2 : ℝ)) * h ^ (-(3 / 2 : ℝ)) := by rw [hB]
        nlinarith [sq_nonneg h⁻¹]
      _ = ENNReal.ofReal (16 * r ^ (-(1 / 2 : ℝ))) *
          ∫⁻ h in Set.Ioi r, ENNReal.ofReal (h ^ (-(3 / 2 : ℝ))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioi fun h _ => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (16 * r ^ (-(1 / 2 : ℝ))) *
          ENNReal.ofReal (2 * r ^ (-(1 / 2 : ℝ))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hrpow_int
          (ae_restrict_of_forall_mem measurableSet_Ioi fun h hh =>
            Real.rpow_nonneg (lt_trans hr hh).le _), hrpow_val]
      _ = ENNReal.ofReal (32 / r) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hr2 : r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
          rw [← Real.rpow_add hr]
          norm_num
          exact Real.rpow_neg_one r
        calc
          16 * r ^ (-(1 / 2 : ℝ)) * (2 * r ^ (-(1 / 2 : ℝ)))
              = 32 * (r ^ (-(1 / 2 : ℝ)) * r ^ (-(1 / 2 : ℝ))) := by ring
          _ = 32 * r⁻¹ := by rw [hr2]
          _ = 32 / r := by rw [div_eq_mul_inv]
  calc
    ∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.log (1 + h / r) ^ 2 * h⁻¹ ^ 2)
        ≤ ∫⁻ h in Set.Ioc 0 r ∪ Set.Ioi r,
            ENNReal.ofReal (Real.log (1 + h / r) ^ 2 * h⁻¹ ^ 2) := lintegral_mono_set hsub
    _ ≤ (∫⁻ h in Set.Ioc 0 r, ENNReal.ofReal (Real.log (1 + h / r) ^ 2 * h⁻¹ ^ 2)) +
        (∫⁻ h in Set.Ioi r, ENNReal.ofReal (Real.log (1 + h / r) ^ 2 * h⁻¹ ^ 2)) :=
      lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (1 / r) + ENNReal.ofReal (32 / r) := add_le_add h1 h2
    _ = ENNReal.ofReal (33 / r) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-! ### Section 2: 1D Gagliardo-Plancherel lower bound on R -/

private lemma fourier_eq_eChar (g : ℝ → ℂ) (ξ : ℝ) :
    𝓕 g ξ = ∫ x : ℝ, eChar (-(x * ξ)) * g x := by
  rw [Real.fourier_eq]
  congr 1 with x
  rw [Circle.smul_def, smul_eq_mul, fourierChar_coe_eq_eChar, RCLike.inner_apply, conj_trivial,
    mul_comm ξ x]

private lemma fourier_shift_sub {g : ℝ → ℂ} (hg : Integrable g) (h ξ : ℝ) :
    𝓕 (fun x => g (x + h) - g x) ξ = (eChar (h * ξ) - 1) * 𝓕 g ξ := by
  have hg_shift : Integrable (fun x => g (x + h)) := hg.comp_add_right h
  rw [fourier_eq_eChar, fourier_eq_eChar]
  simp_rw [mul_sub]
  have hint1 : Integrable (fun x : ℝ => eChar (-(x * ξ)) * g (x + h)) := by
    refine hg_shift.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((eChar_continuous.comp
        (continuous_id.mul continuous_const).neg).aestronglyMeasurable.mul
        hg_shift.aestronglyMeasurable)
    · rw [norm_mul, eChar_norm, one_mul]
  have hint2 : Integrable (fun x : ℝ => eChar (-(x * ξ)) * g x) := by
    refine hg.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((eChar_continuous.comp
        (continuous_id.mul continuous_const).neg).aestronglyMeasurable.mul
        hg.aestronglyMeasurable)
    · rw [norm_mul, eChar_norm, one_mul]
  rw [integral_sub hint1 hint2]
  have hshift : ∫ x : ℝ, eChar (-(x * ξ)) * g (x + h) =
      eChar (h * ξ) * ∫ u : ℝ, eChar (-(u * ξ)) * g u := by
    have hch := integral_add_right_eq_self (μ := volume)
      (fun u : ℝ => eChar (-((u - h) * ξ)) * g u) h
    simp only [add_sub_cancel_right] at hch
    rw [hch, ← integral_const_mul]
    congr 1 with u
    rw [← mul_assoc, eChar_mul]
    congr 2
    ring
  rw [hshift]
  ring

private lemma plancherel_shift_sub {g : ℝ → ℂ} (hdiff : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) (h : ℝ) :
    ∫ ξ : ℝ, ‖eChar (h * ξ) - 1‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2 =
      ∫ x : ℝ, ‖g (x + h) - g x‖ ^ 2 := by
  have hg_int : Integrable g := hdiff.continuous.integrable_of_hasCompactSupport hsupp
  let g_h : ℝ → ℂ := fun x => g (x + h) - g x
  have hdiff_h : ContDiff ℝ ∞ g_h :=
    (hdiff.comp (contDiff_id.add contDiff_const)).sub hdiff
  have hsupp_h : HasCompactSupport g_h := by
    have h1 : HasCompactSupport (fun x => g (x + h)) :=
      hsupp.comp_homeomorph (Homeomorph.addRight h)
    exact h1.sub hsupp
  let S : SchwartzMap ℝ ℂ := hsupp_h.toSchwartzMap hdiff_h
  have hpl := SchwartzMap.integral_norm_sq_fourier S
  have hcoe : (S : ℝ → ℂ) = g_h := rfl
  rw [hcoe] at hpl
  rw [← hpl]
  congr 1 with ξ
  rw [SchwartzMap.fourier_coe, hcoe, fourier_shift_sub hg_int h ξ, norm_mul, mul_pow]

private lemma integrable_one_add_abs_mul_fourier_sq {g : ℝ → ℂ} (hdiff : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) :
    Integrable (fun ξ : ℝ => (1 + |ξ|) * ‖𝓕 g ξ‖ ^ 2) := by
  let S : SchwartzMap ℝ ℂ := hsupp.toSchwartzMap hdiff
  let FS : SchwartzMap ℝ ℂ := 𝓕 S
  have hFS : (FS : ℝ → ℂ) = 𝓕 g := SchwartzMap.fourier_coe S
  have hbdd : ∃ C : ℝ, ∀ ξ : ℝ, ‖FS ξ‖ ≤ C :=
    ⟨‖FS.toBoundedContinuousFunction‖, fun ξ => FS.toBoundedContinuousFunction.norm_coe_le_norm ξ⟩
  rcases hbdd with ⟨C, hC⟩
  have hint0 : Integrable (fun ξ : ℝ => ‖FS ξ‖) := by
    simpa using FS.integrable_pow_mul volume 0
  have hint1 : Integrable (fun ξ : ℝ => ‖ξ‖ * ‖FS ξ‖) := by
    simpa using FS.integrable_pow_mul volume 1
  have hdom : Integrable (fun ξ : ℝ => C * (‖FS ξ‖ + ‖ξ‖ * ‖FS ξ‖)) :=
    (hint0.add hint1).const_mul C
  rw [← hFS]
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact ((continuous_const.add continuous_abs).mul
      (FS.continuous.norm.pow 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    have h1 := hC ξ
    have hsq : ‖FS ξ‖ ^ 2 ≤ C * ‖FS ξ‖ := by nlinarith [norm_nonneg (FS ξ)]
    have hmul : (1 + |ξ|) * ‖FS ξ‖ ^ 2 ≤ (1 + |ξ|) * (C * ‖FS ξ‖) :=
      mul_le_mul_of_nonneg_left hsq (by linarith [abs_nonneg ξ])
    linarith

private lemma gagliardo_le_sobolevRn {g : ℝ → ℂ} (hdiff : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) :
    ∫⁻ h in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (h⁻¹ ^ 2) * ∫⁻ x : ℝ, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) ≤
      ENNReal.ofReal ((4 * Real.pi ^ 2 + 4) * ∫ ξ : ℝ, (1 + |ξ|) * ‖𝓕 g ξ‖ ^ 2) := by
  have hint_sob := integrable_one_add_abs_mul_fourier_sq hdiff hsupp
  have hcont_g : Continuous g := hdiff.continuous
  let S : SchwartzMap ℝ ℂ := hsupp.toSchwartzMap hdiff
  let FS : SchwartzMap ℝ ℂ := 𝓕 S
  have hFS : (FS : ℝ → ℂ) = 𝓕 g := SchwartzMap.fourier_coe S
  have hcont_Fg : Continuous (𝓕 g) := by
    rw [← hFS]
    exact FS.continuous
  have hpl_enn : ∀ h : ℝ,
      ∫⁻ x : ℝ, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) =
        ∫⁻ ξ : ℝ, ENNReal.ofReal (‖eChar (h * ξ) - 1‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2) := by
    intro h
    have hg_h_supp : HasCompactSupport (fun x => g (x + h) - g x) :=
      (hsupp.comp_homeomorph (Homeomorph.addRight h)).sub hsupp
    have hg_h_cont : Continuous (fun x => g (x + h) - g x) :=
      (hcont_g.comp (continuous_id.add continuous_const)).sub hcont_g
    have hg_h_sq_supp : HasCompactSupport (fun x : ℝ => ‖g (x + h) - g x‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact hg_h_supp.isCompact
        fun x hx => subset_closure fun h0 => hx (by simp [h0])
    have hint_x : Integrable (fun x : ℝ => ‖g (x + h) - g x‖ ^ 2) :=
      (hg_h_cont.norm.pow 2).integrable_of_hasCompactSupport hg_h_sq_supp
    have hint_ξ : Integrable (fun ξ : ℝ => ‖eChar (h * ξ) - 1‖ ^ 2 * ‖𝓕 g ξ‖ ^ 2) := by
      refine (hint_sob.const_mul 4).mono' ?_ (Filter.Eventually.of_forall fun ξ => ?_)
      · exact (((eChar_continuous.comp (continuous_const.mul continuous_id)).sub
          continuous_const).norm.pow 2 |>.mul (hcont_Fg.norm.pow 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hbd := norm_eChar_sub_one_sq_le_four (h * ξ)
        nlinarith [sq_nonneg ‖𝓕 g ξ‖, abs_nonneg ξ]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x (Filter.Eventually.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hint_ξ (Filter.Eventually.of_forall fun _ => by positivity),
      plancherel_shift_sub hdiff hsupp h]
  have hmeas : AEMeasurable
      (Function.uncurry fun h ξ : ℝ =>
        ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2) * ENNReal.ofReal (‖𝓕 g ξ‖ ^ 2))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) := by
    have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1⁻¹ ^ 2 * ‖eChar (p.1 * p.2) - 1‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((measurable_fst.inv.pow_const 2).mul
        (((eChar_continuous.comp (continuous_fst.mul continuous_snd)).sub
          continuous_const).norm.pow 2).measurable)
    have hm2 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (‖𝓕 g p.2‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((hcont_Fg.comp continuous_snd).norm.pow 2).measurable
    exact (hm1.mul hm2).aemeasurable
  have hrewrite :
      ∫⁻ h in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (h⁻¹ ^ 2) * ∫⁻ x : ℝ, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) =
      ∫⁻ h in Set.Ioo (0 : ℝ) 1,
          ∫⁻ ξ : ℝ, ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2) *
            ENNReal.ofReal (‖𝓕 g ξ‖ ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun h _ => ?_
    rw [hpl_enn h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ξ => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [hrewrite, lintegral_lintegral_swap hmeas]
  calc
    ∫⁻ ξ : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2) * ENNReal.ofReal (‖𝓕 g ξ‖ ^ 2)
        = ∫⁻ ξ : ℝ, (∫⁻ h in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * ξ) - 1‖ ^ 2)) *
            ENNReal.ofReal (‖𝓕 g ξ‖ ^ 2) := by
      refine lintegral_congr fun ξ => ?_
      exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∫⁻ ξ : ℝ, ENNReal.ofReal ((4 * Real.pi ^ 2 + 4) * |ξ|) *
          ENNReal.ofReal (‖𝓕 g ξ‖ ^ 2) := by
      refine lintegral_mono fun ξ => ?_
      exact mul_le_mul_left (lintegral_inv_sq_mul_eChar_le ξ) _
    _ ≤ ∫⁻ ξ : ℝ, ENNReal.ofReal ((4 * Real.pi ^ 2 + 4) * ((1 + |ξ|) * ‖𝓕 g ξ‖ ^ 2)) := by
      refine lintegral_mono fun ξ => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_nonneg ‖𝓕 g ξ‖, sq_nonneg Real.pi]
    _ = ENNReal.ofReal ((4 * Real.pi ^ 2 + 4) * ∫ ξ : ℝ, (1 + |ξ|) * ‖𝓕 g ξ‖ ^ 2) := by
      rw [← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal (hint_sob.const_mul _)
          (Filter.Eventually.of_forall fun ξ => by positivity)]

/-! ### Section 3: 1D Gagliardo-Parseval upper bound on T -/

private noncomputable def gPer (g : ℝ → ℂ) (x : ℝ) : ℂ := g (Int.fract x)

private lemma gPer_periodic (g : ℝ → ℂ) : Function.Periodic (gPer g) 1 := fun x => by
  simp [gPer, Int.fract_add_one]

private lemma gPer_eq_on_Icc {g : ℝ → ℂ} (h0 : g 0 = 0) (h1 : g 1 = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : gPer g x = g x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp [gPer, h0, h1]
  · simp [gPer, Int.fract_eq_self.mpr ⟨hx.1, hlt⟩]

private lemma gPer_continuous {g : ℝ → ℂ} (hcont : Continuous g) {δ : ℝ} (hδ : 0 < δ)
    (hvan : ∀ x : ℝ, x < δ ∨ 1 - δ < x → g x = 0) : Continuous (gPer g) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hfx : Int.fract x₀ = 0
  · let ε : ℝ := min (δ / 2) (1 / 4)
    have hε : 0 < ε := lt_min (by linarith) (by norm_num)
    have hzero : ∀ x : ℝ, |x - x₀| < ε → gPer g x = 0 := by
      intro x hx
      have hfloor : (⌊x₀⌋ : ℝ) = x₀ := by
        have := Int.fract_add_floor x₀
        linarith
      by_cases hge : x₀ ≤ x
      · have hfr : Int.fract x = x - x₀ := by
          have h1 : 0 ≤ x - x₀ := by linarith
          have h2 : x - x₀ < 1 := by
            have : x - x₀ < ε := lt_of_le_of_lt (le_abs_self _) hx
            linarith [min_le_right (δ / 2) (1 / 4)]
          have h3 : x = (x - x₀) + (⌊x₀⌋ : ℤ) := by linarith
          conv_lhs => rw [h3]
          rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h1, h2⟩]
        dsimp [gPer]
        rw [hfr]
        apply hvan
        left
        have : x - x₀ < ε := lt_of_le_of_lt (le_abs_self _) hx
        linarith [min_le_left (δ / 2) (1 / 4)]
      · have hlt : x < x₀ := lt_of_not_ge hge
        have hfr : Int.fract x = 1 + (x - x₀) := by
          have h1 : 0 ≤ 1 + (x - x₀) := by
            have : x₀ - x < ε := by
              rw [abs_sub_comm] at hx
              exact lt_of_le_of_lt (le_abs_self _) hx
            linarith [min_le_right (δ / 2) (1 / 4)]
          have h2 : 1 + (x - x₀) < 1 := by linarith
          have h3 : x = (1 + (x - x₀)) + ((⌊x₀⌋ - 1 : ℤ) : ℝ) := by push_cast; linarith
          conv_lhs => rw [h3]
          rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h1, h2⟩]
        dsimp [gPer]
        rw [hfr]
        apply hvan
        right
        have : x₀ - x < ε := by
          rw [abs_sub_comm] at hx
          exact lt_of_le_of_lt (le_abs_self _) hx
        linarith [min_le_left (δ / 2) (1 / 4)]
    have hev : gPer g =ᶠ[nhds x₀] fun _ => (0 : ℂ) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hε) fun x hx => ?_
      exact hzero x (by simpa [Real.dist_eq] using hx)
    exact continuousAt_const.congr hev.symm
  · have hfr_pos : 0 < Int.fract x₀ := lt_of_le_of_ne (Int.fract_nonneg x₀) (Ne.symm hfx)
    have hfr_lt : Int.fract x₀ < 1 := Int.fract_lt_one x₀
    let ε : ℝ := min (Int.fract x₀) (1 - Int.fract x₀)
    have hε : 0 < ε := lt_min hfr_pos (by linarith)
    have hev : gPer g =ᶠ[nhds x₀] fun x => g (x - (⌊x₀⌋ : ℝ)) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hε) fun x hx => ?_
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have h1 : 0 ≤ x - (⌊x₀⌋ : ℝ) := by
        have hax : x₀ - x < ε := by
          rw [abs_sub_comm] at hx
          exact lt_of_le_of_lt (le_abs_self _) hx
        have := min_le_left (Int.fract x₀) (1 - Int.fract x₀)
        have hdef := Int.fract_add_floor x₀
        linarith
      have h2 : x - (⌊x₀⌋ : ℝ) < 1 := by
        have hax : x - x₀ < ε := lt_of_le_of_lt (le_abs_self _) hx
        have := min_le_right (Int.fract x₀) (1 - Int.fract x₀)
        have hdef := Int.fract_add_floor x₀
        linarith
      have h3 : x = (x - (⌊x₀⌋ : ℝ)) + (⌊x₀⌋ : ℤ) := by ring
      dsimp [gPer]
      conv_lhs => rw [h3]
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h1, h2⟩]
    exact (hcont.comp (continuous_id.sub continuous_const)).continuousAt.congr hev.symm

private lemma memLp_two_Ioc_of_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Set.Ioc_subset_Icc_self hx)

private lemma fourier_addCircle_sub_zero (n : ℤ) (x : ℝ) :
    fourier (T := (1 : ℝ) - 0) n (x : AddCircle ((1 : ℝ) - 0)) = eChar ((n : ℝ) * x) := by
  have : Fact ((0 : ℝ) < (1 : ℝ) - 0) := ⟨by norm_num⟩
  rw [fourier_coe_apply, eChar]
  congr 1
  push_cast
  ring

private lemma fourierCoeffOn_shift_sub {g : ℝ → ℂ} (hcont : Continuous g)
    {δ : ℝ} (hδ : 0 < δ) (hvan : ∀ x : ℝ, x < δ ∨ 1 - δ < x → g x = 0)
    (h : ℝ) (m : ℤ) :
    fourierCoeffOn zero_lt_one (fun x => gPer g (x + h) - gPer g x) m =
      (eChar (h * (m : ℝ)) - 1) * fourierCoeffOn zero_lt_one g m := by
  have hcont_p : Continuous (gPer g) := gPer_continuous hcont hδ hvan
  have h0 : g 0 = 0 := hvan 0 (Or.inl hδ)
  have h1 : g 1 = 0 := hvan 1 (Or.inr (by linarith))
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  have hfn : ∀ x : ℝ,
      fourier (T := (1 : ℝ) - 0) (-m) (x : AddCircle ((1 : ℝ) - 0)) • (gPer g (x + h) - gPer g x) =
        eChar (-((m : ℝ) * x)) * gPer g (x + h) - eChar (-((m : ℝ) * x)) * gPer g x := by
    intro x
    rw [fourier_addCircle_sub_zero, Int.cast_neg, neg_mul, smul_eq_mul, mul_sub]
  simp_rw [hfn]
  have hint1 : IntervalIntegrable
      (fun x : ℝ => eChar (-((m : ℝ) * x)) * gPer g (x + h)) volume 0 1 :=
    ((eChar_continuous.comp (continuous_const.mul continuous_id).neg).mul
      (hcont_p.comp (continuous_id.add continuous_const))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun x : ℝ => eChar (-((m : ℝ) * x)) * gPer g x) volume 0 1 :=
    ((eChar_continuous.comp (continuous_const.mul continuous_id).neg).mul
      hcont_p).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hint1 hint2]
  have hper_int : Function.Periodic (fun u : ℝ => eChar (-((m : ℝ) * u)) * gPer g u) 1 := by
    intro u
    dsimp only
    rw [gPer_periodic g u]
    congr 1
    have hmul : -((m : ℝ) * (u + 1)) = -((m : ℝ) * u) + ((-m : ℤ) : ℝ) := by push_cast; ring
    rw [hmul, ← eChar_mul]
    have hZ : eChar ((-m : ℤ) : ℝ) = 1 := by
      unfold eChar
      have : (2 : ℂ) * Real.pi * Complex.I * (((-m : ℤ) : ℝ) : ℂ) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [hZ, mul_one]
  have hshift : ∫ x in (0 : ℝ)..1, eChar (-((m : ℝ) * x)) * gPer g (x + h) =
      eChar (h * (m : ℝ)) * ∫ u in (0 : ℝ)..1, eChar (-((m : ℝ) * u)) * gPer g u := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun u : ℝ => eChar (-((m : ℝ) * (u - h))) * gPer g u) (a := (0 : ℝ)) (b := 1) h
    have hsimp : (fun x : ℝ => eChar (-((m : ℝ) * (x + h - h))) * gPer g (x + h)) =
        (fun x : ℝ => eChar (-((m : ℝ) * x)) * gPer g (x + h)) := by
      ext x; rw [add_sub_cancel_right]
    rw [hsimp, zero_add, add_comm 1 h] at hcomp
    rw [hcomp]
    have hpull : ∀ u : ℝ, eChar (-((m : ℝ) * (u - h))) * gPer g u =
        eChar (h * (m : ℝ)) * (eChar (-((m : ℝ) * u)) * gPer g u) := by
      intro u
      rw [← mul_assoc, eChar_mul]
      congr 2
      ring
    simp_rw [hpull]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    simpa [zero_add] using hper_int.intervalIntegral_add_eq h 0
  rw [hshift]
  have heq_g : ∫ u in (0 : ℝ)..1, eChar (-((m : ℝ) * u)) * gPer g u =
      ∫ u in (0 : ℝ)..1, fourier (T := (1 : ℝ) - 0) (-m) (u : AddCircle ((1 : ℝ) - 0)) • g u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    rw [fourier_addCircle_sub_zero, Int.cast_neg, neg_mul, smul_eq_mul, gPer_eq_on_Icc h0 h1 hu]
  rw [heq_g]
  ring

private lemma parseval_shift_sub {g : ℝ → ℂ} (hcont : Continuous g)
    {δ : ℝ} (hδ : 0 < δ) (hvan : ∀ x : ℝ, x < δ ∨ 1 - δ < x → g x = 0) (h : ℝ) :
    HasSum (fun m : ℤ => ‖eChar (h * (m : ℝ)) - 1‖ ^ 2 * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2)
      (∫ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), ‖gPer g (x + h) - gPer g x‖ ^ 2) := by
  have hcont_p : Continuous (gPer g) := gPer_continuous hcont hδ hvan
  have hcont_diff : Continuous (fun x => gPer g (x + h) - gPer g x) :=
    (hcont_p.comp (continuous_id.add continuous_const)).sub hcont_p
  have hL2 : MemLp (fun x => gPer g (x + h) - gPer g x) 2 (volume.restrict (Set.Ioc 0 1)) :=
    memLp_two_Ioc_of_continuous hcont_diff
  have hps := hasSum_sq_fourierCoeffOn zero_lt_one hL2
  have hper_sq : Function.Periodic (fun x : ℝ => ‖gPer g (x + h) - gPer g x‖ ^ 2) 1 := by
    intro x
    dsimp only
    rw [show x + 1 + h = (x + h) + 1 by ring, gPer_periodic g (x + h), gPer_periodic g x]
  have hint_eq : ((1 : ℝ) - 0)⁻¹ • ∫ x in (0 : ℝ)..1, ‖gPer g (x + h) - gPer g x‖ ^ 2 =
      ∫ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), ‖gPer g (x + h) - gPer g x‖ ^ 2 := by
    simp only [sub_zero, inv_one, one_smul]
    have hshift := hper_sq.intervalIntegral_add_eq 0 (-1 / 2)
    rw [zero_add] at hshift
    rw [hshift, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
      intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
      integral_Ioc_eq_integral_Ioo]
  rw [hint_eq] at hps
  refine hps.congr_fun fun m => ?_
  rw [fourierCoeffOn_shift_sub hcont hδ hvan h m, norm_mul, mul_pow]

private lemma sobolevTn_le_gagliardo {g : ℝ → ℂ} (hcont : Continuous g)
    {δ : ℝ} (hδ : 0 < δ) (hvan : ∀ x : ℝ, x < δ ∨ 1 - δ < x → g x = 0)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∫⁻ h in Set.Ioo (0 : ℝ) (1 / 4),
        ENNReal.ofReal (h⁻¹ ^ 2) *
          ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), ENNReal.ofReal (‖gPer g (x + h) - gPer g x‖ ^ 2) ≤
        ENNReal.ofReal B) :
    ∑' m : ℤ, (1 + |(m : ℝ)|) * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2 ≤
      (∫ x in Set.Ioo (0 : ℝ) 1, ‖g x‖ ^ 2) + B := by
  have hcont_p : Continuous (gPer g) := gPer_continuous hcont hδ hvan
  have hL2_g : MemLp g 2 (volume.restrict (Set.Ioc 0 1)) := memLp_two_Ioc_of_continuous hcont
  have hps0 := hasSum_sq_fourierCoeffOn zero_lt_one hL2_g
  have hsum0 : Summable (fun m : ℤ => ‖fourierCoeffOn zero_lt_one g m‖ ^ 2) := hps0.summable
  have hval0 : ∑' m : ℤ, ‖fourierCoeffOn zero_lt_one g m‖ ^ 2 =
      ∫ x in Set.Ioo (0 : ℝ) 1, ‖g x‖ ^ 2 := by
    rw [hps0.tsum_eq]
    simp only [sub_zero, inv_one, one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have htsum_enn :
      ∑' m : ℤ, ENNReal.ofReal (|(m : ℝ)| * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2) ≤
        ENNReal.ofReal B := by
    have hparseval_enn : ∀ h : ℝ,
        ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2), ENNReal.ofReal (‖gPer g (x + h) - gPer g x‖ ^ 2) =
          ∑' m : ℤ, ENNReal.ofReal
            (‖eChar (h * (m : ℝ)) - 1‖ ^ 2 * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2) := by
      intro h
      have hps := parseval_shift_sub hcont hδ hvan h
      have hint_x : IntegrableOn (fun x : ℝ => ‖gPer g (x + h) - gPer g x‖ ^ 2)
          (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) volume :=
        (((hcont_p.comp (continuous_id.add continuous_const)).sub hcont_p).norm.pow
          2).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        ← hps.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hps.summable]
    have hswap :
        ∫⁻ h in Set.Ioo (0 : ℝ) (1 / 4),
            ENNReal.ofReal (h⁻¹ ^ 2) *
              ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
                ENNReal.ofReal (‖gPer g (x + h) - gPer g x‖ ^ 2) =
        ∑' m : ℤ, (∫⁻ h in Set.Ioo (0 : ℝ) (1 / 4),
            ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * (m : ℝ)) - 1‖ ^ 2)) *
            ENNReal.ofReal (‖fourierCoeffOn zero_lt_one g m‖ ^ 2) := by
      have h1 : ∀ h : ℝ,
          ENNReal.ofReal (h⁻¹ ^ 2) *
              ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
                ENNReal.ofReal (‖gPer g (x + h) - gPer g x‖ ^ 2) =
          ∑' m : ℤ, ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * (m : ℝ)) - 1‖ ^ 2) *
              ENNReal.ofReal (‖fourierCoeffOn zero_lt_one g m‖ ^ 2) := by
        intro h
        rw [hparseval_enn h, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      simp_rw [h1]
      rw [lintegral_tsum]
      · refine tsum_congr fun m => ?_
        exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      · intro m
        refine Measurable.aemeasurable ?_
        refine (ENNReal.measurable_ofReal.comp ?_).mul measurable_const
        exact (measurable_id.inv.pow_const 2).mul
          (((eChar_continuous.comp (continuous_id.mul continuous_const)).sub
            continuous_const).norm.pow 2).measurable
    calc
      ∑' m : ℤ, ENNReal.ofReal (|(m : ℝ)| * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2)
          = ∑' m : ℤ, ENNReal.ofReal |(m : ℝ)| *
              ENNReal.ofReal (‖fourierCoeffOn zero_lt_one g m‖ ^ 2) := by
        refine tsum_congr fun m => ENNReal.ofReal_mul (abs_nonneg _)
      _ ≤ ∑' m : ℤ, (∫⁻ h in Set.Ioo (0 : ℝ) (1 / 4),
              ENNReal.ofReal (h⁻¹ ^ 2 * ‖eChar (h * (m : ℝ)) - 1‖ ^ 2)) *
              ENNReal.ofReal (‖fourierCoeffOn zero_lt_one g m‖ ^ 2) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        exact mul_le_mul_left (lintegral_inv_sq_mul_eChar_ge m) _
      _ = ∫⁻ h in Set.Ioo (0 : ℝ) (1 / 4),
            ENNReal.ofReal (h⁻¹ ^ 2) *
              ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
                ENNReal.ofReal (‖gPer g (x + h) - gPer g x‖ ^ 2) := hswap.symm
      _ ≤ ENNReal.ofReal B := hbound
  have hfin_le : ∀ s : Finset ℤ,
      ∑ m ∈ s, |(m : ℝ)| * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2 ≤ B := by
    intro s
    rw [← ENNReal.ofReal_le_ofReal_iff hB,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    exact le_trans (ENNReal.sum_le_tsum s) htsum_enn
  have hsum1 : Summable (fun m : ℤ => |(m : ℝ)| * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2) :=
    summable_of_sum_le (fun _ => by positivity) hfin_le
  have hval1 : ∑' m : ℤ, |(m : ℝ)| * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2 ≤ B :=
    Real.tsum_le_of_sum_le (fun _ => by positivity) hfin_le
  have hsplit : (fun m : ℤ => (1 + |(m : ℝ)|) * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2) =
      fun m : ℤ => ‖fourierCoeffOn zero_lt_one g m‖ ^ 2 +
        |(m : ℝ)| * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2 := by
    ext m; ring
  rw [hsplit, hsum0.tsum_add hsum1, hval0]
  linarith

/-! ### Section 4: Explicit smooth cutoff family -/

private noncomputable def bump1 : ContDiffBump (1 : ℝ) where
  rIn := 1 / 4
  rOut := 3 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def stepPhi (t : ℝ) : ℝ :=
  if t ≤ 1 then bump1 t else 1

private lemma stepPhi_eq_zero {t : ℝ} (ht : t ≤ 1 / 4) : stepPhi t = 0 := by
  have h1 : t ≤ 1 := by linarith
  simp only [stepPhi, if_pos h1]
  apply bump1.zero_of_le_dist
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  change (3 / 4 : ℝ) ≤ -(t - 1)
  linarith

private lemma stepPhi_eq_one {t : ℝ} (ht : 3 / 4 ≤ t) : stepPhi t = 1 := by
  by_cases h1 : t ≤ 1
  · simp only [stepPhi, if_pos h1]
    apply bump1.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (by linarith)]
    change -(t - 1) ≤ (1 / 4 : ℝ)
    linarith
  · simp only [stepPhi, if_neg h1]

private lemma stepPhi_nonneg (t : ℝ) : 0 ≤ stepPhi t := by
  dsimp [stepPhi]
  split_ifs
  · exact bump1.nonneg
  · exact zero_le_one

private lemma stepPhi_le_one (t : ℝ) : stepPhi t ≤ 1 := by
  dsimp [stepPhi]
  split_ifs
  · exact bump1.le_one
  · exact le_rfl

private lemma stepPhi_contDiff : ContDiff ℝ ∞ stepPhi := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t < 5 / 4
  · have hev : stepPhi =ᶠ[nhds t] (bump1 : ℝ → ℝ) := by
      refine Filter.eventually_of_mem (Iio_mem_nhds ht) fun x hx => ?_
      by_cases h1 : x ≤ 1
      · simp [stepPhi, h1]
      · simp only [stepPhi, if_neg h1]
        symm
        apply bump1.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg (by linarith)]
        change x - 1 ≤ (1 / 4 : ℝ)
        linarith [Set.mem_Iio.mp hx]
    exact (bump1.contDiff (n := (⊤ : ℕ∞))).contDiffAt.congr_of_eventuallyEq hev
  · have ht' : (3 / 4 : ℝ) < t := by linarith
    have hev : stepPhi =ᶠ[nhds t] fun _ => (1 : ℝ) := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds ht') fun x hx => ?_
      exact stepPhi_eq_one (le_of_lt (Set.mem_Ioi.mp hx))
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma stepPhi_lipschitz :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x y : ℝ, |stepPhi y - stepPhi x| ≤ L * |y - x| := by
  have hcd1 : ContDiff ℝ 1 stepPhi := stepPhi_contDiff.of_le (by simp)
  have hcont_d : Continuous (deriv stepPhi) := hcd1.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hcont_d.continuousOn
  let L : ℝ := max 1 M
  refine ⟨L, le_max_left 1 M, fun x y => ?_⟩
  have hderiv_bd : ∀ t : ℝ, ‖deriv stepPhi t‖ ≤ L := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact le_trans (hM t ht) (le_max_right 1 M)
    · have h0 : deriv stepPhi t = 0 := by
        rcases lt_or_ge t 0 with hlt | hge
        · have hev : stepPhi =ᶠ[nhds t] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds (by linarith : t < 1 / 4)) fun u hu =>
              stepPhi_eq_zero (le_of_lt (Set.mem_Iio.mp hu))
          rw [hev.deriv_eq, deriv_const]
        · have hgt : 1 < t := lt_of_not_ge fun hle => ht ⟨hge, hle⟩
          have hev : stepPhi =ᶠ[nhds t] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (3 / 4 : ℝ) < t)) fun u hu =>
              stepPhi_eq_one (le_of_lt (Set.mem_Ioi.mp hu))
          rw [hev.deriv_eq, deriv_const]
      rw [h0, norm_zero]
      exact le_trans zero_le_one (le_max_left 1 M)
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ stepPhi t := fun t =>
    (hcd1.differentiable one_ne_zero).differentiableAt
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
      (fun t _ => hdiff t) (fun t _ => hderiv_bd t) convex_univ (Set.mem_univ x) (Set.mem_univ y)

private noncomputable def aCut (k : ℕ) : ℝ := Real.exp (-2 * (k : ℝ))
private noncomputable def bCut (k : ℕ) : ℝ := Real.exp (-(k : ℝ))
private noncomputable def rhoCut (k : ℕ) (x : ℝ) : ℝ := max (aCut k) (min (bCut k) |x|)
private noncomputable def psiCut (k : ℕ) (x : ℝ) : ℝ :=
  stepPhi ((Real.log (rhoCut k x) + 2 * (k : ℝ)) / (k : ℝ))

private noncomputable def gReal (k : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then psiCut k x * psiCut k (1 - x) else 0

private noncomputable def gFun (k : ℕ) (x : ℝ) : ℂ := (gReal k x : ℂ)

private lemma aCut_pos (k : ℕ) : 0 < aCut k := Real.exp_pos _
private lemma bCut_pos (k : ℕ) : 0 < bCut k := Real.exp_pos _

private lemma aCut_lt_bCut {k : ℕ} (hk : 1 ≤ k) : aCut k < bCut k := by
  dsimp [aCut, bCut]
  exact Real.exp_lt_exp.mpr (by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith)

private lemma bCut_lt_quarter {k : ℕ} (hk : 2 ≤ k) : bCut k < 1 / 4 := by
  dsimp [bCut]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : Real.exp (-(k : ℝ)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-2) < 1 / 4 := by
    rw [Real.exp_neg]
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (4 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) he2
  exact lt_of_le_of_lt h1 h2

private lemma rhoCut_pos (k : ℕ) (x : ℝ) : 0 < rhoCut k x :=
  lt_of_lt_of_le (aCut_pos k) (le_max_left _ _)

private lemma rhoCut_le_bCut {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : rhoCut k x ≤ bCut k :=
  max_le (aCut_lt_bCut hk).le (min_le_left _ _)

private lemma aCut_le_rhoCut (k : ℕ) (x : ℝ) : aCut k ≤ rhoCut k x := le_max_left _ _

private lemma abs_min_sub_min_le (c u v : ℝ) : |min c u - min c v| ≤ |u - v| := by
  rw [abs_le]
  constructor
  · rcases le_total c u with h1 | h1 <;> rcases le_total c v with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; linarith [abs_nonneg (u - v)]
    · rw [min_eq_left h1, min_eq_right h2]; linarith [abs_nonneg (u - v)]
    · rw [min_eq_right h1, min_eq_left h2]; linarith [neg_le_abs (u - v)]
    · rw [min_eq_right h1, min_eq_right h2]; linarith [neg_le_abs (u - v)]
  · rcases le_total c u with h1 | h1 <;> rcases le_total c v with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; linarith [abs_nonneg (u - v)]
    · rw [min_eq_left h1, min_eq_right h2]; linarith [le_abs_self (u - v)]
    · rw [min_eq_right h1, min_eq_left h2]; linarith [abs_nonneg (u - v)]
    · rw [min_eq_right h1, min_eq_right h2]; linarith [le_abs_self (u - v)]

private lemma abs_max_sub_max_le (c u v : ℝ) : |max c u - max c v| ≤ |u - v| := by
  rw [abs_le]
  constructor
  · rcases le_total c u with h1 | h1 <;> rcases le_total c v with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; linarith [neg_le_abs (u - v)]
    · rw [max_eq_right h1, max_eq_left h2]; linarith [abs_nonneg (u - v)]
    · rw [max_eq_left h1, max_eq_right h2]; linarith [neg_le_abs (u - v)]
    · rw [max_eq_left h1, max_eq_left h2]; linarith [abs_nonneg (u - v)]
  · rcases le_total c u with h1 | h1 <;> rcases le_total c v with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; linarith [le_abs_self (u - v)]
    · rw [max_eq_right h1, max_eq_left h2]; linarith [le_abs_self (u - v)]
    · rw [max_eq_left h1, max_eq_right h2]; linarith [abs_nonneg (u - v)]
    · rw [max_eq_left h1, max_eq_left h2]; linarith [abs_nonneg (u - v)]

private lemma rhoCut_lipschitz (k : ℕ) (x y : ℝ) : |rhoCut k y - rhoCut k x| ≤ |y - x| :=
  le_trans (abs_max_sub_max_le _ _ _)
    (le_trans (abs_min_sub_min_le _ _ _) (abs_abs_sub_abs_le_abs_sub y x))

private lemma psiCut_nonneg (k : ℕ) (x : ℝ) : 0 ≤ psiCut k x := stepPhi_nonneg _
private lemma psiCut_le_one (k : ℕ) (x : ℝ) : psiCut k x ≤ 1 := stepPhi_le_one _

private lemma psiCut_eq_zero_of_abs_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : |x| ≤ Real.exp (-(7 / 4 : ℝ) * (k : ℝ))) : psiCut k x = 0 := by
  dsimp [psiCut]
  apply stepPhi_eq_zero
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hrho : rhoCut k x ≤ Real.exp (-(7 / 4 : ℝ) * (k : ℝ)) := by
    refine max_le ?_ (le_trans (min_le_right _ _) hx)
    exact Real.exp_le_exp.mpr (by linarith)
  have hlog : Real.log (rhoCut k x) ≤ -(7 / 4 : ℝ) * (k : ℝ) := by
    rw [← Real.log_exp (-(7 / 4 : ℝ) * (k : ℝ))]
    exact Real.log_le_log (rhoCut_pos k x) hrho
  rw [div_le_iff₀ hkpos]
  linarith

private lemma psiCut_eq_one_of_abs_ge {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : Real.exp (-(5 / 4 : ℝ) * (k : ℝ)) ≤ |x|) : psiCut k x = 1 := by
  dsimp [psiCut]
  apply stepPhi_eq_one
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hrho : Real.exp (-(5 / 4 : ℝ) * (k : ℝ)) ≤ rhoCut k x := by
    refine le_trans ?_ (le_max_right _ _)
    refine le_min ?_ hx
    exact Real.exp_le_exp.mpr (by linarith)
  have hlog : -(5 / 4 : ℝ) * (k : ℝ) ≤ Real.log (rhoCut k x) := by
    rw [← Real.log_exp (-(5 / 4 : ℝ) * (k : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) hrho
  rw [le_div_iff₀ hkpos]
  linarith

private lemma psiCut_eq_one_of_bCut_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : bCut k ≤ |x|) : psiCut k x = 1 := by
  apply psiCut_eq_one_of_abs_ge hk
  refine le_trans ?_ hx
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  exact Real.exp_le_exp.mpr (by linarith)

private lemma psiCut_contDiff {k : ℕ} (hk : 1 ≤ k) : ContDiff ℝ ∞ (psiCut k) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases h1 : |x| < Real.exp (-(7 / 4 : ℝ) * (k : ℝ))
  · have hopen : IsOpen {t : ℝ | |t| < Real.exp (-(7 / 4 : ℝ) * (k : ℝ))} :=
      isOpen_lt continuous_abs continuous_const
    have hev : psiCut k =ᶠ[nhds x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds h1) fun t ht =>
        psiCut_eq_zero_of_abs_le hk (le_of_lt ht)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · by_cases h2 : Real.exp (-(5 / 4 : ℝ) * (k : ℝ)) < |x|
    · have hopen : IsOpen {t : ℝ | Real.exp (-(5 / 4 : ℝ) * (k : ℝ)) < |t|} :=
        isOpen_lt continuous_const continuous_abs
      have hev : psiCut k =ᶠ[nhds x] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds h2) fun t ht =>
          psiCut_eq_one_of_abs_ge hk (le_of_lt ht)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hlo : aCut k < |x| := by
        have hge : Real.exp (-(7 / 4 : ℝ) * (k : ℝ)) ≤ |x| := le_of_not_gt h1
        exact lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith)) hge
      have hhi : |x| < bCut k := by
        have hle : |x| ≤ Real.exp (-(5 / 4 : ℝ) * (k : ℝ)) := le_of_not_gt h2
        exact lt_of_le_of_lt hle (Real.exp_lt_exp.mpr (by linarith))
      have hopen : IsOpen {t : ℝ | aCut k < |t| ∧ |t| < bCut k} :=
        (isOpen_lt continuous_const continuous_abs).inter
          (isOpen_lt continuous_abs continuous_const)
      have hev : psiCut k =ᶠ[nhds x]
          fun t => stepPhi ((Real.log |t| + 2 * (k : ℝ)) / (k : ℝ)) := by
        refine Filter.eventually_of_mem (hopen.mem_nhds ⟨hlo, hhi⟩) fun t ht => ?_
        dsimp [psiCut, rhoCut]
        rw [min_eq_right ht.2.le, max_eq_right ht.1.le]
      have hx0 : x ≠ 0 := by
        intro h0; subst h0; simp at hlo; linarith [aCut_pos k]
      have habs_cd : ContDiffAt ℝ ∞ (fun t : ℝ => |t|) x := by
        rcases lt_or_gt_of_ne hx0 with hxn | hxp
        · exact contDiffAt_id.neg.congr_of_eventuallyEq
            (Filter.eventually_of_mem (Iio_mem_nhds hxn) fun t ht => abs_of_neg (Set.mem_Iio.mp ht))
        · exact contDiffAt_id.congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds hxp) fun t ht => abs_of_pos (Set.mem_Ioi.mp ht))
      have hlog_cd : ContDiffAt ℝ ∞ (fun t : ℝ => Real.log |t|) x :=
        (Real.contDiffAt_log.mpr (ne_of_gt (abs_pos.mpr hx0))).comp x habs_cd
      have hcomp : ContDiffAt ℝ ∞
          (fun t : ℝ => stepPhi ((Real.log |t| + 2 * (k : ℝ)) / (k : ℝ))) x :=
        stepPhi_contDiff.contDiffAt.comp x ((hlog_cd.add contDiffAt_const).div_const _)
      exact hcomp.congr_of_eventuallyEq hev

private lemma gReal_contDiff {k : ℕ} (hk : 2 ≤ k) : ContDiff ℝ ∞ (gReal k) := by
  have hk1 : 1 ≤ k := by omega
  let δ : ℝ := Real.exp (-(7 / 4 : ℝ) * (k : ℝ))
  have hδpos : 0 < δ := Real.exp_pos _
  have hδlt : δ < 1 / 4 := lt_trans (Real.exp_lt_exp.mpr (by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith)) (bCut_lt_quarter hk)
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h1 : x < δ
  · have hev : gReal k =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      refine Filter.eventually_of_mem (Iio_mem_nhds h1) fun t ht => ?_
      dsimp [gReal]
      split_ifs with hmem
      · rw [psiCut_eq_zero_of_abs_le hk1, zero_mul]
        rw [abs_of_nonneg hmem.1]
        exact le_of_lt (Set.mem_Iio.mp ht)
      · rfl
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · by_cases h2 : 1 - δ < x
    · have hev : gReal k =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        refine Filter.eventually_of_mem (Ioi_mem_nhds h2) fun t ht => ?_
        dsimp [gReal]
        split_ifs with hmem
        · rw [psiCut_eq_zero_of_abs_le hk1 (x := 1 - t), mul_zero]
          rw [abs_of_nonneg (by linarith [hmem.2])]
          linarith [Set.mem_Ioi.mp ht]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hxmem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hev : gReal k =ᶠ[nhds x] fun t => psiCut k t * psiCut k (1 - t) := by
        refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxmem) fun t ht => ?_
        dsimp [gReal]
        rw [if_pos ⟨ht.1.le, ht.2.le⟩]
      have hprod : ContDiffAt ℝ ∞ (fun t => psiCut k t * psiCut k (1 - t)) x :=
        (psiCut_contDiff hk1).contDiffAt.mul
          ((psiCut_contDiff hk1).contDiffAt.comp x (contDiffAt_const.sub contDiffAt_id))
      exact hprod.congr_of_eventuallyEq hev

private lemma gReal_vanish_near_bdry {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∀ x : ℝ, (x < δ ∨ 1 - δ < x) → gReal k x = 0 := by
  have hk1 : 1 ≤ k := by omega
  let δ : ℝ := Real.exp (-(7 / 4 : ℝ) * (k : ℝ))
  refine ⟨δ, Real.exp_pos _, lt_trans (Real.exp_lt_exp.mpr (by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith)) (bCut_lt_quarter hk), fun x hx => ?_⟩
  dsimp [gReal]
  split_ifs with hmem
  · rcases hx with hlt | hgt
    · rw [psiCut_eq_zero_of_abs_le hk1, zero_mul]
      rw [abs_of_nonneg hmem.1]
      exact hlt.le
    · rw [psiCut_eq_zero_of_abs_le hk1 (x := 1 - x), mul_zero]
      rw [abs_of_nonneg (by linarith [hmem.2])]
      linarith
  · rfl

private lemma gFun_contDiff {k : ℕ} (hk : 2 ≤ k) : ContDiff ℝ ∞ (gFun k) :=
  Complex.ofRealCLM.contDiff.comp (gReal_contDiff hk)

private lemma gFun_tsupport_subset {k : ℕ} (hk : 2 ≤ k) :
    tsupport (gFun k) ⊆ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨δ, hδpos, hδlt, hvan⟩ := gReal_vanish_near_bdry hk
  have hsub : Function.support (gFun k) ⊆ Set.Icc δ (1 - δ) := by
    intro x hx
    rw [Function.mem_support] at hx
    constructor
    · by_contra h
      apply hx
      simp [gFun, hvan x (Or.inl (lt_of_not_ge h))]
    · by_contra h
      apply hx
      simp [gFun, hvan x (Or.inr (lt_of_not_ge h))]
  exact (closure_minimal hsub isClosed_Icc).trans fun _ hx =>
    ⟨lt_of_lt_of_le hδpos hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩

private lemma gFun_hasCompactSupport {k : ℕ} (hk : 2 ≤ k) : HasCompactSupport (gFun k) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ hx => Set.Ioo_subset_Icc_self (gFun_tsupport_subset hk (subset_closure hx)))

private lemma gPer_gFun_eq_psiCut {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 4)) :
    gPer (gFun k) t = (psiCut k t : ℂ) := by
  have hk1 : 1 ≤ k := by omega
  have hb : bCut k < 1 / 4 := bCut_lt_quarter hk
  dsimp [gPer, gFun]
  congr 1
  by_cases ht0 : 0 ≤ t
  · have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht0, by linarith [ht.2]⟩
    rw [hfr]
    dsimp [gReal]
    rw [if_pos ⟨ht0, by linarith [ht.2]⟩]
    have h1 : psiCut k (1 - t) = 1 := by
      apply psiCut_eq_one_of_bCut_le hk1
      rw [abs_of_nonneg (by linarith [ht.2])]
      linarith [ht.2]
    rw [h1, mul_one]
  · have htneg : t < 0 := lt_of_not_ge ht0
    have hfr : Int.fract t = t + 1 := by
      have h1 : 0 ≤ t + 1 := by linarith [ht.1]
      have h2 : t + 1 < 1 := by linarith
      have h3 : t = (t + 1) + (-1 : ℤ) := by push_cast; ring
      conv_lhs => rw [h3]
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h1, h2⟩]
    rw [hfr]
    dsimp [gReal]
    rw [if_pos ⟨by linarith [ht.1], by linarith⟩]
    have h1 : psiCut k (t + 1) = 1 := by
      apply psiCut_eq_one_of_bCut_le hk1
      rw [abs_of_nonneg (by linarith [ht.1])]
      linarith [ht.1]
    have h2 : 1 - (t + 1) = -t := by ring
    rw [h1, one_mul, h2]
    dsimp [psiCut, rhoCut]
    rw [abs_neg]

private lemma psiCut_diff_sq_bound {k : ℕ} (hk : 1 ≤ k) {L : ℝ}
    (hLip : ∀ x y : ℝ, |stepPhi y - stepPhi x| ≤ L * |y - x|) (x h : ℝ) (hh : 0 < h) :
    ‖(psiCut k (x + h) : ℂ) - (psiCut k x : ℂ)‖ ^ 2 ≤
      (L / (k : ℝ)) ^ 2 *
        ((if |x| < bCut k then Real.log (1 + h / rhoCut k x) ^ 2 else 0) +
         (if |x + h| < bCut k then Real.log (1 + h / rhoCut k (x + h)) ^ 2 else 0)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hnorm : ‖(psiCut k (x + h) : ℂ) - (psiCut k x : ℂ)‖ = |psiCut k (x + h) - psiCut k x| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have h1 : |psiCut k (x + h) - psiCut k x| ≤
      (L / (k : ℝ)) * |Real.log (rhoCut k (x + h)) - Real.log (rhoCut k x)| := by
    have hstep := hLip ((Real.log (rhoCut k x) + 2 * (k : ℝ)) / (k : ℝ))
      ((Real.log (rhoCut k (x + h)) + 2 * (k : ℝ)) / (k : ℝ))
    have hsub : (Real.log (rhoCut k (x + h)) + 2 * (k : ℝ)) / (k : ℝ) -
        (Real.log (rhoCut k x) + 2 * (k : ℝ)) / (k : ℝ) =
        (Real.log (rhoCut k (x + h)) - Real.log (rhoCut k x)) / (k : ℝ) := by ring
    rw [hsub, abs_div, abs_of_pos hkpos] at hstep
    calc
      |psiCut k (x + h) - psiCut k x|
          ≤ L * (|Real.log (rhoCut k (x + h)) - Real.log (rhoCut k x)| / (k : ℝ)) := hstep
      _ = (L / (k : ℝ)) * |Real.log (rhoCut k (x + h)) - Real.log (rhoCut k x)| := by ring
  have hlip_rho : |rhoCut k (x + h) - rhoCut k x| ≤ h := by
    have := rhoCut_lipschitz k x (x + h)
    rwa [add_sub_cancel_left, abs_of_pos hh] at this
  have hsq1 : |psiCut k (x + h) - psiCut k x| ^ 2 ≤
      (L / (k : ℝ)) ^ 2 * |Real.log (rhoCut k (x + h)) - Real.log (rhoCut k x)| ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  refine le_trans hsq1 (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rcases lt_trichotomy (rhoCut k x) (rhoCut k (x + h)) with hlt | heq | hgt
  · have hxb : |x| < bCut k := by
      by_contra hge
      have hge' : bCut k ≤ |x| := le_of_not_gt hge
      have hrx : rhoCut k x = bCut k := by
        dsimp [rhoCut]
        rw [min_eq_left hge', max_eq_right (aCut_lt_bCut hk).le]
      linarith [rhoCut_le_bCut hk (x + h)]
    have hlog_le : |Real.log (rhoCut k (x + h)) - Real.log (rhoCut k x)| ≤
        Real.log (1 + h / rhoCut k x) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (rhoCut_pos k x) hlt.le)),
        ← Real.log_div (ne_of_gt (rhoCut_pos k (x + h))) (ne_of_gt (rhoCut_pos k x))]
      refine Real.log_le_log (div_pos (rhoCut_pos k (x + h)) (rhoCut_pos k x)) ?_
      have hdiff : rhoCut k (x + h) - rhoCut k x ≤ h :=
        le_trans (le_abs_self _) hlip_rho
      rw [div_le_iff₀ (rhoCut_pos k x)]
      have hcancel : (1 + h / rhoCut k x) * rhoCut k x = rhoCut k x + h := by
        field_simp [ne_of_gt (rhoCut_pos k x)]
      linarith
    have hsq : |Real.log (rhoCut k (x + h)) - Real.log (rhoCut k x)| ^ 2 ≤
        Real.log (1 + h / rhoCut k x) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hlog_le 2
    have hnonnegB : 0 ≤ (if |x + h| < bCut k then Real.log (1 + h / rhoCut k (x + h)) ^ 2 else 0) := by
      split_ifs <;> positivity
    rw [if_pos hxb]
    linarith
  · rw [heq, sub_self, abs_zero]
    have hA : 0 ≤ (if |x| < bCut k then Real.log (1 + h / rhoCut k (x + h)) ^ 2 else 0) := by
      split_ifs <;> positivity
    have hB : 0 ≤ (if |x + h| < bCut k then Real.log (1 + h / rhoCut k (x + h)) ^ 2 else 0) := by
      split_ifs <;> positivity
    norm_num
    linarith
  · have hxhb : |x + h| < bCut k := by
      by_contra hge
      have hge' : bCut k ≤ |x + h| := le_of_not_gt hge
      have hrxh : rhoCut k (x + h) = bCut k := by
        dsimp [rhoCut]
        rw [min_eq_left hge', max_eq_right (aCut_lt_bCut hk).le]
      linarith [rhoCut_le_bCut hk x]
    have hlog_le : |Real.log (rhoCut k (x + h)) - Real.log (rhoCut k x)| ≤
        Real.log (1 + h / rhoCut k (x + h)) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (rhoCut_pos k (x + h)) hgt.le)),
        ← Real.log_div (ne_of_gt (rhoCut_pos k x)) (ne_of_gt (rhoCut_pos k (x + h)))]
      refine Real.log_le_log (div_pos (rhoCut_pos k x) (rhoCut_pos k (x + h))) ?_
      have hdiff : rhoCut k x - rhoCut k (x + h) ≤ h := by
        rw [abs_sub_comm] at hlip_rho
        exact le_trans (le_abs_self _) hlip_rho
      rw [div_le_iff₀ (rhoCut_pos k (x + h))]
      have hcancel : (1 + h / rhoCut k (x + h)) * rhoCut k (x + h) = rhoCut k (x + h) + h := by
        field_simp [ne_of_gt (rhoCut_pos k (x + h))]
      linarith
    have hsq : |Real.log (rhoCut k (x + h)) - Real.log (rhoCut k x)| ^ 2 ≤
        Real.log (1 + h / rhoCut k (x + h)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hlog_le 2
    have hnonnegA : 0 ≤ (if |x| < bCut k then Real.log (1 + h / rhoCut k x) ^ 2 else 0) := by
      split_ifs <;> positivity
    rw [if_pos hxhb]
    linarith

private lemma lintegral_inv_rhoCut_le {k : ℕ} (hk : 1 ≤ k) :
    ∫⁻ x in Set.Ioo (-bCut k) (bCut k), ENNReal.ofReal (rhoCut k x)⁻¹ ≤
      ENNReal.ofReal (2 + 2 * (k : ℝ)) := by
  have ha_pos : 0 < aCut k := aCut_pos k
  have hab : aCut k < bCut k := aCut_lt_bCut hk
  have hsub : Set.Ioo (-bCut k) (bCut k) ⊆
      Set.Ioo (-bCut k) (-aCut k) ∪ (Set.Icc (-aCut k) (aCut k) ∪ Set.Ioc (aCut k) (bCut k)) := by
    intro x hx
    by_cases h1 : x < -aCut k
    · exact Or.inl ⟨hx.1, h1⟩
    · by_cases h2 : x ≤ aCut k
      · exact Or.inr (Or.inl ⟨le_of_not_gt h1, h2⟩)
      · exact Or.inr (Or.inr ⟨lt_of_not_ge h2, hx.2.le⟩)
  have hmid : ∫⁻ x in Set.Icc (-aCut k) (aCut k), ENNReal.ofReal (rhoCut k x)⁻¹ ≤
      ENNReal.ofReal 2 := by
    calc
      ∫⁻ x in Set.Icc (-aCut k) (aCut k), ENNReal.ofReal (rhoCut k x)⁻¹
          ≤ ∫⁻ _x in Set.Icc (-aCut k) (aCut k), ENNReal.ofReal (aCut k)⁻¹ := by
        refine setLIntegral_mono' measurableSet_Icc fun x _ => ?_
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ ha_pos (aCut_le_rhoCut k x))
      _ = ENNReal.ofReal (aCut k)⁻¹ * ENNReal.ofReal (aCut k - -aCut k) := by
        rw [setLIntegral_const, Real.volume_Icc]
      _ = ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha_pos.le)]
        congr 1
        field_simp [ne_of_gt ha_pos]
        ring
  have hright : ∫⁻ x in Set.Ioc (aCut k) (bCut k), ENNReal.ofReal (rhoCut k x)⁻¹ ≤
      ENNReal.ofReal (k : ℝ) := by
    have heq : ∀ x ∈ Set.Ioc (aCut k) (bCut k),
        ENNReal.ofReal (rhoCut k x)⁻¹ = ENNReal.ofReal x⁻¹ := fun x hx => by
      have hrx : rhoCut k x = x := by
        dsimp [rhoCut]
        rw [abs_of_pos (lt_trans ha_pos hx.1), min_eq_right hx.2, max_eq_right hx.1.le]
      rw [hrx]
    rw [setLIntegral_congr_fun measurableSet_Ioc heq, lintegral_inv_Ioc _ _ ha_pos hab.le]
    dsimp [aCut, bCut]
    rw [Real.log_exp, Real.log_exp]
    ring_nf
    exact le_rfl
  have hleft : ∫⁻ x in Set.Ioo (-bCut k) (-aCut k), ENNReal.ofReal (rhoCut k x)⁻¹ ≤
      ENNReal.ofReal (k : ℝ) := by
    have hmeas_neg : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
      Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (MeasurableEquiv.neg ℝ) ⁻¹' Set.Ioo (aCut k) (bCut k) =
        Set.Ioo (-bCut k) (-aCut k) := by
      ext x; simp [Set.mem_Ioo]
    have heven : ∀ x : ℝ, rhoCut k (-x) = rhoCut k x := fun x => by
      dsimp [rhoCut]; rw [abs_neg]
    have hchg : ∫⁻ x in Set.Ioo (-bCut k) (-aCut k), ENNReal.ofReal (rhoCut k x)⁻¹ =
        ∫⁻ x in Set.Ioo (aCut k) (bCut k), ENNReal.ofReal (rhoCut k x)⁻¹ := by
      rw [← hpre]
      have h1 := hmeas_neg.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun y : ℝ => ENNReal.ofReal (rhoCut k y)⁻¹) (Set.Ioo (aCut k) (bCut k))
      simpa [heven] using h1
    rw [hchg]
    exact le_trans (lintegral_mono_set Set.Ioo_subset_Ioc_self) hright
  calc
    ∫⁻ x in Set.Ioo (-bCut k) (bCut k), ENNReal.ofReal (rhoCut k x)⁻¹
        ≤ ∫⁻ x in Set.Ioo (-bCut k) (-aCut k) ∪
            (Set.Icc (-aCut k) (aCut k) ∪ Set.Ioc (aCut k) (bCut k)),
            ENNReal.ofReal (rhoCut k x)⁻¹ := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in Set.Ioo (-bCut k) (-aCut k), ENNReal.ofReal (rhoCut k x)⁻¹) +
        ((∫⁻ x in Set.Icc (-aCut k) (aCut k), ENNReal.ofReal (rhoCut k x)⁻¹) +
         (∫⁻ x in Set.Ioc (aCut k) (bCut k), ENNReal.ofReal (rhoCut k x)⁻¹)) :=
      le_trans (lintegral_union_le _ _ _) (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ ≤ ENNReal.ofReal (k : ℝ) + (ENNReal.ofReal 2 + ENNReal.ofReal (k : ℝ)) :=
      add_le_add hleft (add_le_add hmid hright)
    _ = ENNReal.ofReal (2 + 2 * (k : ℝ)) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

private lemma gagliardo_Tn_bound {k : ℕ} (hk : 2 ≤ k) {L : ℝ} (hL : 1 ≤ L)
    (hLip : ∀ x y : ℝ, |stepPhi y - stepPhi x| ≤ L * |y - x|) :
    ∫⁻ h in Set.Ioo (0 : ℝ) (1 / 4),
        ENNReal.ofReal (h⁻¹ ^ 2) *
          ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
            ENNReal.ofReal (‖gPer (gFun k) (x + h) - gPer (gFun k) x‖ ^ 2) ≤
      ENNReal.ofReal (264 * L ^ 2) := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  let F : ℝ → ℝ → ENNReal := fun h x =>
    ENNReal.ofReal (h⁻¹ ^ 2) *
      ENNReal.ofReal (if |x| < bCut k then Real.log (1 + h / rhoCut k x) ^ 2 else 0)
  have hF_meas : AEMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    refine Measurable.aemeasurable ?_
    refine (ENNReal.measurable_ofReal.comp (measurable_fst.inv.pow_const 2)).mul ?_
    refine ENNReal.measurable_ofReal.comp ?_
    refine Measurable.ite (measurableSet_lt measurable_snd.abs measurable_const) ?_ measurable_const
    have hrho_m : Measurable (fun p : ℝ × ℝ => rhoCut k p.2) :=
      measurable_const.max (measurable_const.min measurable_snd.abs)
    exact ((measurable_const.add (measurable_fst.div hrho_m)).log).pow_const 2
  have hI_F : ∫⁻ h in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ, F h x ≤
      ENNReal.ofReal (33 * (2 + 2 * (k : ℝ))) := by
    rw [lintegral_lintegral_swap hF_meas]
    have hzero_out : ∀ x : ℝ, ¬ (|x| < bCut k) → ∫⁻ h in Set.Ioi (0 : ℝ), F h x = 0 := by
      intro x hx
      have hpt : ∀ h : ℝ, F h x = 0 := fun h => by simp [F, hx]
      simp [hpt]
    have hsplit : ∫⁻ x : ℝ, ∫⁻ h in Set.Ioi (0 : ℝ), F h x =
        ∫⁻ x in Set.Ioo (-bCut k) (bCut k), ∫⁻ h in Set.Ioi (0 : ℝ), F h x := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Set.Ioo (-bCut k) (bCut k)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        exact hzero_out x fun habs => hx (abs_lt.mp habs)
    rw [hsplit]
    calc
      ∫⁻ x in Set.Ioo (-bCut k) (bCut k), ∫⁻ h in Set.Ioi (0 : ℝ), F h x
          ≤ ∫⁻ x in Set.Ioo (-bCut k) (bCut k), ENNReal.ofReal (33 / rhoCut k x) := by
        refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
        have habs : |x| < bCut k := abs_lt.mpr hx
        have hcongr : ∀ h : ℝ, F h x =
            ENNReal.ofReal (Real.log (1 + h / rhoCut k x) ^ 2 * h⁻¹ ^ 2) := fun h => by
          dsimp [F]
          rw [if_pos habs, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
        simp_rw [hcongr]
        exact lintegral_log_sq_div_sq_le (rhoCut k x) (rhoCut_pos k x)
      _ = ENNReal.ofReal 33 * ∫⁻ x in Set.Ioo (-bCut k) (bCut k),
            ENNReal.ofReal (rhoCut k x)⁻¹ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ENNReal.ofReal 33 * ENNReal.ofReal (2 + 2 * (k : ℝ)) :=
        mul_le_mul_right (lintegral_inv_rhoCut_le hk1) _
      _ = ENNReal.ofReal (33 * (2 + 2 * (k : ℝ))) :=
        (ENNReal.ofReal_mul (by norm_num)).symm
  have hinner : ∀ h ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ENNReal.ofReal (h⁻¹ ^ 2) *
          ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
            ENNReal.ofReal (‖gPer (gFun k) (x + h) - gPer (gFun k) x‖ ^ 2) ≤
        ENNReal.ofReal (2 * (L / (k : ℝ)) ^ 2) * ∫⁻ x : ℝ, F h x := by
    intro h hh
    have hpt : ∀ x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
        ENNReal.ofReal (h⁻¹ ^ 2) * ENNReal.ofReal (‖gPer (gFun k) (x + h) - gPer (gFun k) x‖ ^ 2) ≤
          ENNReal.ofReal ((L / (k : ℝ)) ^ 2) * (F h x + F h (x + h)) := by
      intro x hx
      rw [gPer_gFun_eq_psiCut hk ⟨by linarith [hx.1, hh.1], by linarith [hx.2, hh.2]⟩,
        gPer_gFun_eq_psiCut hk ⟨hx.1, by linarith [hx.2]⟩]
      have hbd := psiCut_diff_sq_bound hk1 hLip x h hh.1
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      calc
        ENNReal.ofReal (h⁻¹ ^ 2 * ‖(psiCut k (x + h) : ℂ) - (psiCut k x : ℂ)‖ ^ 2)
            ≤ ENNReal.ofReal (h⁻¹ ^ 2 * ((L / (k : ℝ)) ^ 2 *
                ((if |x| < bCut k then Real.log (1 + h / rhoCut k x) ^ 2 else 0) +
                 (if |x + h| < bCut k then Real.log (1 + h / rhoCut k (x + h)) ^ 2 else 0)))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbd (sq_nonneg _))
        _ = ENNReal.ofReal ((L / (k : ℝ)) ^ 2) * (F h x + F h (x + h)) := by
          dsimp [F]
          have hA : 0 ≤ (if |x| < bCut k then Real.log (1 + h / rhoCut k x) ^ 2 else 0) := by
            split_ifs <;> positivity
          have hB : 0 ≤ (if |x + h| < bCut k then Real.log (1 + h / rhoCut k (x + h)) ^ 2 else 0) := by
            split_ifs <;> positivity
          rw [← mul_add, ← ENNReal.ofReal_add hA hB, ← ENNReal.ofReal_mul (sq_nonneg _),
            ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          ring
    have hshift_F : ∫⁻ x : ℝ, F h (x + h) = ∫⁻ x : ℝ, F h x :=
      lintegral_add_right_eq_self (μ := volume) (fun x => F h x) h
    have hmeas_Fh : Measurable (fun x : ℝ => F h x) := by
      refine measurable_const.mul (ENNReal.measurable_ofReal.comp ?_)
      refine Measurable.ite (measurableSet_lt measurable_id.abs measurable_const) ?_ measurable_const
      have hrho_m : Measurable (rhoCut k) :=
        measurable_const.max (measurable_const.min measurable_id.abs)
      exact ((measurable_const.add (measurable_const.div hrho_m)).log).pow_const 2
    calc
      ENNReal.ofReal (h⁻¹ ^ 2) *
          ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
            ENNReal.ofReal (‖gPer (gFun k) (x + h) - gPer (gFun k) x‖ ^ 2)
          = ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
              ENNReal.ofReal (h⁻¹ ^ 2) *
                ENNReal.ofReal (‖gPer (gFun k) (x + h) - gPer (gFun k) x‖ ^ 2) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
            ENNReal.ofReal ((L / (k : ℝ)) ^ 2) * (F h x + F h (x + h)) :=
        setLIntegral_mono' measurableSet_Ioo hpt
      _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((L / (k : ℝ)) ^ 2) * (F h x + F h (x + h)) :=
        setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((L / (k : ℝ)) ^ 2) *
            ((∫⁻ x : ℝ, F h x) + (∫⁻ x : ℝ, F h (x + h))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hmeas_Fh]
      _ = ENNReal.ofReal (2 * (L / (k : ℝ)) ^ 2) * ∫⁻ x : ℝ, F h x := by
        rw [hshift_F, ← two_mul, ENNReal.ofReal_mul (by norm_num),
          show ENNReal.ofReal 2 = (2 : ENNReal) by norm_num]
        ring
  calc
    ∫⁻ h in Set.Ioo (0 : ℝ) (1 / 4),
        ENNReal.ofReal (h⁻¹ ^ 2) *
          ∫⁻ x in Set.Ioo (-1 / 2 : ℝ) (1 / 2),
            ENNReal.ofReal (‖gPer (gFun k) (x + h) - gPer (gFun k) x‖ ^ 2)
        ≤ ∫⁻ h in Set.Ioo (0 : ℝ) (1 / 4),
            ENNReal.ofReal (2 * (L / (k : ℝ)) ^ 2) * ∫⁻ x : ℝ, F h x :=
      setLIntegral_mono' measurableSet_Ioo hinner
    _ ≤ ∫⁻ h in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (2 * (L / (k : ℝ)) ^ 2) * ∫⁻ x : ℝ, F h x :=
      lintegral_mono_set (fun h hh => hh.1)
    _ = ENNReal.ofReal (2 * (L / (k : ℝ)) ^ 2) * ∫⁻ h in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ, F h x :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * (L / (k : ℝ)) ^ 2) * ENNReal.ofReal (33 * (2 + 2 * (k : ℝ))) :=
      mul_le_mul_right hI_F _
    _ ≤ ENNReal.ofReal (264 * L ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hcalc : 2 * (L / (k : ℝ)) ^ 2 * (33 * (2 + 2 * (k : ℝ))) =
          L ^ 2 * (132 * (1 + (k : ℝ)) / (k : ℝ) ^ 2) := by
        field_simp [ne_of_gt hkpos]
        ring
      rw [hcalc]
      have hfrac : 132 * (1 + (k : ℝ)) / (k : ℝ) ^ 2 ≤ 264 := by
        rw [div_le_iff₀ (sq_pos_of_pos hkpos)]
        nlinarith
      nlinarith [sq_nonneg L]

private lemma gagliardo_Rn_lower {k : ℕ} (hk : 3 ≤ k) :
    ENNReal.ofReal ((k : ℝ) - 3) ≤
      ∫⁻ h in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (h⁻¹ ^ 2) * ∫⁻ x : ℝ, ENNReal.ofReal (‖gFun k (x + h) - gFun k x‖ ^ 2) := by
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hb : bCut k < 1 / 4 := bCut_lt_quarter hk2
  have hcont_g : Continuous (gFun k) := (gFun_contDiff hk2).continuous
  have hshift_x : ∀ h : ℝ,
      ∫⁻ x : ℝ, ENNReal.ofReal (‖gFun k (x + h) - gFun k x‖ ^ 2) =
        ∫⁻ y : ℝ, ENNReal.ofReal (‖gFun k y - gFun k (y - h)‖ ^ 2) := by
    intro h
    have h1 := lintegral_add_right_eq_self (μ := volume)
      (fun y : ℝ => ENNReal.ofReal (‖gFun k y - gFun k (y - h)‖ ^ 2)) h
    simpa [add_sub_cancel_right] using h1
  have hmeas : AEMeasurable
      (Function.uncurry fun h y : ℝ =>
        ENNReal.ofReal (h⁻¹ ^ 2) * ENNReal.ofReal (‖gFun k y - gFun k (y - h)‖ ^ 2))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) := by
    refine Measurable.aemeasurable ?_
    refine (ENNReal.measurable_ofReal.comp (measurable_fst.inv.pow_const 2)).mul ?_
    exact ENNReal.measurable_ofReal.comp
      ((((hcont_g.comp continuous_snd).sub
        (hcont_g.comp (continuous_snd.sub continuous_fst))).norm.pow 2).measurable)
  have hswap :
      ∫⁻ h in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (h⁻¹ ^ 2) * ∫⁻ x : ℝ, ENNReal.ofReal (‖gFun k (x + h) - gFun k x‖ ^ 2) =
      ∫⁻ y : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (h⁻¹ ^ 2) * ENNReal.ofReal (‖gFun k y - gFun k (y - h)‖ ^ 2) := by
    calc
      ∫⁻ h in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (h⁻¹ ^ 2) * ∫⁻ x : ℝ, ENNReal.ofReal (‖gFun k (x + h) - gFun k x‖ ^ 2)
          = ∫⁻ h in Set.Ioo (0 : ℝ) 1,
              ∫⁻ y : ℝ, ENNReal.ofReal (h⁻¹ ^ 2) *
                ENNReal.ofReal (‖gFun k y - gFun k (y - h)‖ ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun h _ => ?_
        rw [hshift_x h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ y : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (h⁻¹ ^ 2) * ENNReal.ofReal (‖gFun k y - gFun k (y - h)‖ ^ 2) :=
        lintegral_lintegral_swap hmeas
  rw [hswap]
  have hinner : ∀ y ∈ Set.Ioc (bCut k) (1 / 2 : ℝ),
      ENNReal.ofReal (y⁻¹ - 4) ≤
        ∫⁻ h in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (h⁻¹ ^ 2) * ENNReal.ofReal (‖gFun k y - gFun k (y - h)‖ ^ 2) := by
    intro y hy
    have hypos : 0 < y := lt_trans (bCut_pos k) hy.1
    have hgy : gFun k y = 1 := by
      dsimp [gFun, gReal]
      rw [if_pos ⟨hypos.le, by linarith [hy.2]⟩]
      have h1 : psiCut k y = 1 := by
        apply psiCut_eq_one_of_bCut_le hk1
        rw [abs_of_pos hypos]
        exact hy.1.le
      have h2 : psiCut k (1 - y) = 1 := by
        apply psiCut_eq_one_of_bCut_le hk1
        rw [abs_of_nonneg (by linarith [hy.2])]
        linarith [hy.2]
      simp [h1, h2]
    have hsub : Set.Ioo y (y + 1 / 4) ⊆ Set.Ioo (0 : ℝ) 1 := fun h hh =>
      ⟨lt_trans hypos hh.1, by linarith [hh.2, hy.2]⟩
    have hpt : ∀ h ∈ Set.Ioo y (y + 1 / 4),
        ENNReal.ofReal (h⁻¹ ^ 2) =
          ENNReal.ofReal (h⁻¹ ^ 2) * ENNReal.ofReal (‖gFun k y - gFun k (y - h)‖ ^ 2) := by
      intro h hh
      have hgyh : gFun k (y - h) = 0 := by
        dsimp [gFun, gReal]
        rw [if_neg (fun hm => by linarith [hm.1, hh.1])]
        simp
      rw [hgy, hgyh]
      simp
    calc
      ENNReal.ofReal (y⁻¹ - 4)
          ≤ ENNReal.ofReal (y⁻¹ - (y + 1 / 4)⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hinv : (y + 1 / 4)⁻¹ ≤ 4 := by
          rw [show (4 : ℝ) = (1 / 4 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ (by norm_num) (by linarith)
        linarith
      _ = ∫⁻ h in Set.Ioc y (y + 1 / 4), ENNReal.ofReal (h⁻¹ ^ 2) :=
        (lintegral_inv_sq_Ioc y (y + 1 / 4) hypos (by linarith)).symm
      _ = ∫⁻ h in Set.Ioo y (y + 1 / 4), ENNReal.ofReal (h⁻¹ ^ 2) :=
        setLIntegral_congr Ioo_ae_eq_Ioc.symm
      _ = ∫⁻ h in Set.Ioo y (y + 1 / 4),
            ENNReal.ofReal (h⁻¹ ^ 2) * ENNReal.ofReal (‖gFun k y - gFun k (y - h)‖ ^ 2) :=
        setLIntegral_congr_fun measurableSet_Ioo hpt
      _ ≤ ∫⁻ h in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (h⁻¹ ^ 2) * ENNReal.ofReal (‖gFun k y - gFun k (y - h)‖ ^ 2) :=
        lintegral_mono_set hsub
  have hint_rhs :
      ENNReal.ofReal ((k : ℝ) - 3) ≤
        ∫⁻ y in Set.Ioc (bCut k) (1 / 2 : ℝ), ENNReal.ofReal (y⁻¹ - 4) := by
    have hcont_sub : ContinuousOn (fun y : ℝ => y⁻¹ - 4) (Set.Icc (bCut k) (1 / 2)) :=
      (ContinuousOn.inv₀ continuousOn_id fun y hy =>
        ne_of_gt (lt_of_lt_of_le (bCut_pos k) hy.1)).sub continuousOn_const
    have hint : IntegrableOn (fun y : ℝ => y⁻¹ - 4) (Set.Ioc (bCut k) (1 / 2)) volume :=
      hcont_sub.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hle_b : bCut k ≤ 1 / 2 := by linarith
    have hint_val : ∫ y in Set.Ioc (bCut k) (1 / 2 : ℝ), (y⁻¹ - 4) =
        Real.log (1 / 2) + (k : ℝ) - 4 * (1 / 2 - bCut k) := by
      rw [← intervalIntegral.integral_of_le hle_b]
      have hderiv : ∀ y ∈ Set.uIcc (bCut k) (1 / 2 : ℝ),
          HasDerivAt (fun t : ℝ => Real.log t - 4 * t) (y⁻¹ - 4) y := by
        intro y hy
        rw [Set.uIcc_of_le hle_b] at hy
        have hd1 := Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le (bCut_pos k) hy.1))
        have hd2 : HasDerivAt (fun t : ℝ => 4 * t) 4 y := by
          simpa using (hasDerivAt_id y).const_mul (4 : ℝ)
        exact hd1.sub hd2
      have hint' : IntervalIntegrable (fun y : ℝ => y⁻¹ - 4) volume (bCut k) (1 / 2) := by
        rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_b]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint']
      dsimp [bCut]
      rw [Real.log_exp]
      ring
    have hlog2 : -1 ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv]
      have : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      linarith
    have hval_ge : (k : ℝ) - 3 ≤ ∫ y in Set.Ioc (bCut k) (1 / 2 : ℝ), (y⁻¹ - 4) := by
      rw [hint_val]
      linarith [bCut_pos k]
    calc
      ENNReal.ofReal ((k : ℝ) - 3)
          ≤ ENNReal.ofReal (∫ y in Set.Ioc (bCut k) (1 / 2 : ℝ), (y⁻¹ - 4)) :=
        ENNReal.ofReal_le_ofReal hval_ge
      _ ≤ ∫⁻ y in Set.Ioc (bCut k) (1 / 2 : ℝ), ENNReal.ofReal (y⁻¹ - 4) := by
        have hle_max : ∀ y : ℝ, y⁻¹ - 4 ≤ max (y⁻¹ - 4) 0 := fun y => le_max_left _ _
        have hint_max : IntegrableOn (fun y : ℝ => max (y⁻¹ - 4) 0)
            (Set.Ioc (bCut k) (1 / 2)) volume := hint.sup (integrableOn_const (by simp))
        calc
          ENNReal.ofReal (∫ y in Set.Ioc (bCut k) (1 / 2 : ℝ), (y⁻¹ - 4))
              ≤ ENNReal.ofReal (∫ y in Set.Ioc (bCut k) (1 / 2 : ℝ), max (y⁻¹ - 4) 0) :=
            ENNReal.ofReal_le_ofReal (setIntegral_mono_on hint hint_max measurableSet_Ioc
              fun y _ => hle_max y)
          _ = ∫⁻ y in Set.Ioc (bCut k) (1 / 2 : ℝ), ENNReal.ofReal (max (y⁻¹ - 4) 0) :=
            ofReal_integral_eq_lintegral_ofReal hint_max
              (Filter.Eventually.of_forall fun _ => le_max_right _ _)
          _ = ∫⁻ y in Set.Ioc (bCut k) (1 / 2 : ℝ), ENNReal.ofReal (y⁻¹ - 4) := by
            refine setLIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
            by_cases h0 : 0 ≤ y⁻¹ - 4
            · rw [max_eq_left h0]
            · rw [max_eq_right (le_of_not_ge h0), ENNReal.ofReal_of_nonpos (le_of_not_ge h0),
                ENNReal.ofReal_zero]
  calc
    ENNReal.ofReal ((k : ℝ) - 3)
        ≤ ∫⁻ y in Set.Ioc (bCut k) (1 / 2 : ℝ), ENNReal.ofReal (y⁻¹ - 4) := hint_rhs
    _ ≤ ∫⁻ y in Set.Ioc (bCut k) (1 / 2 : ℝ),
          ∫⁻ h in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (h⁻¹ ^ 2) * ENNReal.ofReal (‖gFun k y - gFun k (y - h)‖ ^ 2) :=
      setLIntegral_mono' measurableSet_Ioc hinner
    _ ≤ ∫⁻ y : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (h⁻¹ ^ 2) * ENNReal.ofReal (‖gFun k y - gFun k (y - h)‖ ^ 2) :=
      setLIntegral_le_lintegral _ _

/-! ### Section 5: Lift 1D functions to `EuclideanSpace ℝ (Fin 1)` -/

private noncomputable def e1Equiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  { toFun := fun x => WithLp.toLp 2 (fun _ : Fin 1 => x)
    invFun := fun y => y 0
    left_inv := fun _ => rfl
    right_inv := fun y => by
      ext i
      fin_cases i
      rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    norm_map' := fun x => by
      change ‖WithLp.toLp 2 (fun _ : Fin 1 => x)‖ = ‖x‖
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs] }

private lemma e1Equiv_apply (x : ℝ) (i : Fin 1) : e1Equiv x i = x := rfl

private lemma e1Equiv_measurePreserving :
    MeasurePreserving e1Equiv volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have h2 : MeasurePreserving (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1))
      volume volume := PiLp.volume_preserving_toLp (Fin 1)
  exact h2.comp h1

private noncomputable def fLift (g : ℝ → ℂ) (y : EuclideanSpace ℝ (Fin 1)) : ℂ := g (y 0)

private lemma isSmoothCompactSupport_fLift {g : ℝ → ℂ} (hdiff : ContDiff ℝ ∞ g)
    (hsupp : HasCompactSupport g) (htsupp : tsupport g ⊆ Set.Ioo (0 : ℝ) 1) :
    OMA.S_mo_480883.IsSmoothCompactSupportUnitCube (fLift g) := by
  have hcd : ContDiff ℝ ∞ (fLift g) :=
    hdiff.comp e1Equiv.symm.toContinuousLinearMap.contDiff
  have hts : tsupport (fLift g) ⊆ e1Equiv.symm ⁻¹' tsupport g := by
    refine closure_minimal ?_ ((isClosed_tsupport g).preimage e1Equiv.symm.continuous)
    intro y hy
    exact subset_closure hy
  have hcs : HasCompactSupport (fLift g) := by
    have hcomp : IsCompact (e1Equiv '' tsupport g) := hsupp.isCompact.image e1Equiv.continuous
    have heq : e1Equiv.symm ⁻¹' tsupport g = e1Equiv '' tsupport g := by
      ext y
      constructor
      · intro hy
        exact ⟨y 0, hy, e1Equiv.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        exact hx
    rw [heq] at hts
    exact hcomp.of_isClosed_subset (isClosed_tsupport _) hts
  refine ⟨hcd, hcs, fun y hy i => ?_⟩
  fin_cases i
  exact htsupp (hts hy)

private lemma fourierHat_fLift (g : ℝ → ℂ) (ξ : ℝ) :
    OMA.S_mo_480883.fourierHat (fLift g) (e1Equiv ξ) = 𝓕 g (-ξ) := by
  dsimp [OMA.S_mo_480883.fourierHat, fLift]
  rw [← e1Equiv_measurePreserving.integral_comp e1Equiv.toHomeomorph.measurableEmbedding]
  rw [fourier_eq_eChar]
  congr 1 with x
  simp only [Fin.sum_univ_one, e1Equiv_apply, eChar]
  congr 2
  push_cast
  ring

private lemma sobolevRnSq_fLift (g : ℝ → ℂ) :
    OMA.S_mo_480883.sobolevRnSq (1 / 2) (fLift g) =
      ∫ ξ : ℝ, (1 + |ξ|) * ‖𝓕 g ξ‖ ^ 2 := by
  dsimp [OMA.S_mo_480883.sobolevRnSq]
  rw [← e1Equiv_measurePreserving.integral_comp e1Equiv.toHomeomorph.measurableEmbedding]
  have hsimp : (fun ξ : ℝ =>
      (1 + ‖e1Equiv ξ‖) ^ (2 * (1 / 2 : ℝ)) *
        ‖OMA.S_mo_480883.fourierHat (fLift g) (e1Equiv ξ)‖ ^ 2) =
      fun ξ : ℝ => (1 + |-ξ|) * ‖𝓕 g (-ξ)‖ ^ 2 := by
    ext ξ
    rw [e1Equiv.norm_map, Real.norm_eq_abs, abs_neg, fourierHat_fLift]
    norm_num
  rw [hsimp]
  exact integral_neg_eq_self (fun ξ : ℝ => (1 + |ξ|) * ‖𝓕 g ξ‖ ^ 2) volume

private lemma fourierSeriesCoeff_fLift (g : ℝ → ℂ) (m : ℤ) :
    OMA.S_mo_480883.fourierSeriesCoeff (fLift g) (fun _ => m) =
      fourierCoeffOn zero_lt_one g (-m) := by
  dsimp [OMA.S_mo_480883.fourierSeriesCoeff, fLift]
  have hpre : e1Equiv ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Icc (0 : ℝ) 1} =
      Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [Fin.forall_fin_one, e1Equiv_apply]
  rw [← e1Equiv_measurePreserving.setIntegral_preimage_emb
    e1Equiv.toHomeomorph.measurableEmbedding, hpre]
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  rw [fourier_addCircle_sub_zero, neg_neg, smul_eq_mul]
  simp only [Fin.sum_univ_one, e1Equiv_apply, eChar]

private lemma sobolevTnSq_fLift (g : ℝ → ℂ) :
    OMA.S_mo_480883.sobolevTnSq (1 / 2) (fLift g) =
      ∑' m : ℤ, (1 + |(m : ℝ)|) * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2 := by
  dsimp [OMA.S_mo_480883.sobolevTnSq]
  have h1 := (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq
    (fun τ : Fin 1 → ℤ =>
      (1 + ‖WithLp.toLp 2 (fun i : Fin 1 => (τ i : ℝ))‖) ^ (2 * (1 / 2 : ℝ)) *
        ‖OMA.S_mo_480883.fourierSeriesCoeff (fLift g) τ‖ ^ 2)
  rw [← h1]
  have h2 := (Equiv.neg ℤ).tsum_eq
    (fun m : ℤ => (1 + |(m : ℝ)|) * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2)
  rw [← h2]
  refine tsum_congr fun m => ?_
  change (1 + ‖e1Equiv (m : ℝ)‖) ^ (2 * (1 / 2 : ℝ)) *
      ‖OMA.S_mo_480883.fourierSeriesCoeff (fLift g) (fun _ => m)‖ ^ 2 =
    (1 + |((-m : ℤ) : ℝ)|) * ‖fourierCoeffOn zero_lt_one g (-m)‖ ^ 2
  rw [e1Equiv.norm_map, Real.norm_eq_abs, Int.cast_neg, abs_neg, fourierSeriesCoeff_fLift]
  norm_num

end MO480883Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480883.main) := by
  intro hmain
  obtain ⟨c, C, hc, hC, hbound⟩ := hmain 1 Nat.zero_lt_one (1 / 2) (by norm_num)
  obtain ⟨L, hL1, hLip⟩ := MO480883Proof.stepPhi_lipschitz
  let M : ℝ := 1 + 264 * L ^ 2
  let k : ℕ := max 3 (Nat.ceil ((4 * Real.pi ^ 2 + 4) * C * M) + 4)
  have hk3 : 3 ≤ k := le_max_left _ _
  have hk2 : 2 ≤ k := by omega
  let g := MO480883Proof.gFun k
  let f := MO480883Proof.fLift g
  have hf_mem : OMA.S_mo_480883.IsSmoothCompactSupportUnitCube f :=
    MO480883Proof.isSmoothCompactSupport_fLift
      (MO480883Proof.gFun_contDiff hk2)
      (MO480883Proof.gFun_hasCompactSupport hk2)
      (MO480883Proof.gFun_tsupport_subset hk2)
  have hC_ineq : OMA.S_mo_480883.sobolevRnSq (1 / 2) f ≤
      C * OMA.S_mo_480883.sobolevTnSq (1 / 2) f := (hbound f hf_mem).2
  rw [MO480883Proof.sobolevRnSq_fLift, MO480883Proof.sobolevTnSq_fLift] at hC_ineq
  have hRn_enn := le_trans (MO480883Proof.gagliardo_Rn_lower hk3)
    (MO480883Proof.gagliardo_le_sobolevRn
      (MO480883Proof.gFun_contDiff hk2) (MO480883Proof.gFun_hasCompactSupport hk2))
  have hRn_nonneg : 0 ≤ (4 * Real.pi ^ 2 + 4) *
      ∫ ξ : ℝ, (1 + |ξ|) * ‖FourierTransform.fourier g ξ‖ ^ 2 := by
    refine mul_nonneg (by positivity) ?_
    exact MeasureTheory.integral_nonneg fun ξ => by positivity
  have hRn_lo : (k : ℝ) - 3 ≤ (4 * Real.pi ^ 2 + 4) *
      ∫ ξ : ℝ, (1 + |ξ|) * ‖FourierTransform.fourier g ξ‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff hRn_nonneg).mp hRn_enn
  obtain ⟨δ, hδpos, _, hvan_real⟩ := MO480883Proof.gReal_vanish_near_bdry hk2
  have hvan : ∀ x : ℝ, x < δ ∨ 1 - δ < x → g x = 0 := fun x hx => by
    simp [g, MO480883Proof.gFun, hvan_real x hx]
  have hTn_hi : ∑' m : ℤ, (1 + |(m : ℝ)|) * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2 ≤ M := by
    have hstep := MO480883Proof.sobolevTn_le_gagliardo
      (MO480883Proof.gFun_contDiff hk2).continuous hδpos hvan (by positivity)
      (MO480883Proof.gagliardo_Tn_bound hk2 hL1 hLip)
    have hL2_le : ∫ x in Set.Ioo (0 : ℝ) 1, ‖g x‖ ^ 2 ≤ 1 := by
      have hint_g : MeasureTheory.IntegrableOn (fun x : ℝ => ‖g x‖ ^ 2)
          (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume :=
        ((MO480883Proof.gFun_contDiff hk2).continuous.norm.pow 2).continuousOn.integrableOn_Icc.mono_set
          Set.Ioo_subset_Icc_self
      calc
        ∫ x in Set.Ioo (0 : ℝ) 1, ‖g x‖ ^ 2
            ≤ ∫ _x in Set.Ioo (0 : ℝ) 1, (1 : ℝ) := by
          refine MeasureTheory.setIntegral_mono_on hint_g
            (MeasureTheory.integrableOn_const (by simp)) measurableSet_Ioo fun x _ => ?_
          dsimp [g, MO480883Proof.gFun, MO480883Proof.gReal]
          rw [Complex.norm_real, Real.norm_eq_abs]
          split_ifs
          · have h0 : 0 ≤ MO480883Proof.psiCut k x * MO480883Proof.psiCut k (1 - x) :=
              mul_nonneg (MO480883Proof.psiCut_nonneg k x) (MO480883Proof.psiCut_nonneg k (1 - x))
            have h1 : MO480883Proof.psiCut k x * MO480883Proof.psiCut k (1 - x) ≤ 1 := by
              nlinarith [MO480883Proof.psiCut_nonneg k x, MO480883Proof.psiCut_le_one k x,
                MO480883Proof.psiCut_nonneg k (1 - x), MO480883Proof.psiCut_le_one k (1 - x)]
            rw [abs_of_nonneg h0]
            nlinarith
          · simp
        _ = 1 := by
          rw [MeasureTheory.setIntegral_const]
          simp [MeasureTheory.Measure.real, Real.volume_Ioo]
    dsimp [M]
    linarith
  have hcontra : (k : ℝ) - 3 ≤ (4 * Real.pi ^ 2 + 4) * C * M := by
    have h1 : (4 * Real.pi ^ 2 + 4) *
        ∫ ξ : ℝ, (1 + |ξ|) * ‖FourierTransform.fourier g ξ‖ ^ 2 ≤
        (4 * Real.pi ^ 2 + 4) *
          (C * ∑' m : ℤ, (1 + |(m : ℝ)|) * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hC_ineq (by positivity)
    have h2 : (4 * Real.pi ^ 2 + 4) *
        (C * ∑' m : ℤ, (1 + |(m : ℝ)|) * ‖fourierCoeffOn zero_lt_one g m‖ ^ 2) ≤
        (4 * Real.pi ^ 2 + 4) * C * M := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTn_hi hC.le) (by positivity)
    linarith
  have hk_gt : (4 * Real.pi ^ 2 + 4) * C * M + 3 < (k : ℝ) := by
    have hceil : (4 * Real.pi ^ 2 + 4) * C * M ≤ (Nat.ceil ((4 * Real.pi ^ 2 + 4) * C * M) : ℝ) :=
      Nat.le_ceil _
    have hk_ge : ((Nat.ceil ((4 * Real.pi ^ 2 + 4) * C * M) + 4 : ℕ) : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (le_max_right 3 (Nat.ceil ((4 * Real.pi ^ 2 + 4) * C * M) + 4))
    push_cast at hk_ge
    linarith
  linarith
