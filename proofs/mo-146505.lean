import OMAStatements.S_mo_146505
import Mathlib

namespace MO146505Disproof

open OMA.S_mo_146505 MeasureTheory

private noncomputable def ω : ℝ := 5 * Real.pi / 4

private noncomputable def dk (k : ℕ) : ℝ := (1 / 10 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)

private noncomputable def cs (k : ℕ) (x : ℝ) : ℝ :=
  Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * x)

private noncomputable def sn (k : ℕ) (x : ℝ) : ℝ :=
  Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * x)

private noncomputable def u (x : ℝ) : ℝ := Real.cos (ω * x)

private noncomputable def v (x : ℝ) : ℝ := Real.sin (ω * x)

private noncomputable def K (t : ℝ) : ℝ :=
  2 + Real.cos (ω * t) +
    (1 / 10 : ℝ) * ((4 * Real.cos (Real.pi * t) - 1) / (17 - 8 * Real.cos (Real.pi * t)))

private noncomputable def c0 (f : ℝ → ℝ) : ℝ :=
  (1 / Real.sqrt 2) * ∫ x in (-1 : ℝ)..1, f x

private noncomputable def ck (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, f x * cs k x

private noncomputable def sk (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, f x * sn k x

private lemma continuous_u : Continuous u := by unfold u; fun_prop

private lemma continuous_v : Continuous v := by unfold v; fun_prop

private lemma continuous_cs (k : ℕ) : Continuous (cs k) := by unfold cs; fun_prop

private lemma continuous_sn (k : ℕ) : Continuous (sn k) := by unfold sn; fun_prop

private lemma int_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in (-1 : ℝ)..1, (f x + g x) = (∫ x in (-1 : ℝ)..1, f x) + ∫ x in (-1 : ℝ)..1, g x :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private lemma int_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in (-1 : ℝ)..1, (f x - g x) = (∫ x in (-1 : ℝ)..1, f x) - ∫ x in (-1 : ℝ)..1, g x :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private lemma denom_ge_nine (t : ℝ) : 9 ≤ 17 - 8 * Real.cos (Real.pi * t) := by
  have h := Real.cos_le_one (Real.pi * t)
  linarith

private lemma denom_pos (t : ℝ) : 0 < 17 - 8 * Real.cos (Real.pi * t) := by
  linarith [denom_ge_nine t]

private lemma K_contDiff : ContDiff ℝ ⊤ K := by
  unfold K
  have h1 : ContDiff ℝ ⊤ (fun t : ℝ => (2 : ℝ) + Real.cos (ω * t)) :=
    contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hnum : ContDiff ℝ ⊤ (fun t : ℝ => 4 * Real.cos (Real.pi * t) - 1) :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).sub
      contDiff_const
  have hden : ContDiff ℝ ⊤ (fun t : ℝ => 17 - 8 * Real.cos (Real.pi * t)) :=
    contDiff_const.sub
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  exact h1.add (contDiff_const.mul (hnum.div hden (fun t => (denom_pos t).ne')))

private lemma continuous_K : Continuous K := K_contDiff.continuous

private lemma K_even (t : ℝ) : K (-t) = K t := by
  unfold K
  simp [mul_neg, Real.cos_neg]

private lemma K_pos (t : ℝ) : 0 < K t := by
  unfold K
  have hc1 : -1 ≤ Real.cos (ω * t) := Real.neg_one_le_cos (ω * t)
  have hc2 : -1 ≤ Real.cos (Real.pi * t) := Real.neg_one_le_cos (Real.pi * t)
  have hden : 9 ≤ 17 - 8 * Real.cos (Real.pi * t) := denom_ge_nine t
  have hfrac : -(5 / 9 : ℝ) ≤ (4 * Real.cos (Real.pi * t) - 1) / (17 - 8 * Real.cos (Real.pi * t)) := by
    rw [le_div_iff₀ (by linarith : 0 < 17 - 8 * Real.cos (Real.pi * t))]
    nlinarith
  linarith

private lemma dk_pos (k : ℕ) : 0 < dk k := by
  unfold dk
  positivity

private lemma dk_le (k : ℕ) : dk k ≤ 1 / 40 := by
  unfold dk
  have hpow : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 4 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
  linarith

private lemma summable_dk : Summable dk := by
  unfold dk
  have h : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h1 : Summable (fun k : ℕ => (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) := h.mul_left _
  have h2 : Summable (fun k : ℕ => (1 / 10 : ℝ) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k)) := h1.mul_left _
  exact h2.congr (fun k => by ring)

private lemma hasSum_geom_cos (t : ℝ) :
    HasSum (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * t))
      ((4 * Real.cos (Real.pi * t) - 1) / (17 - 8 * Real.cos (Real.pi * t))) := by
  let θ : ℝ := Real.pi * t
  let z : ℂ := ((1 / 4 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hnorm : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    norm_num
  have hgeom : HasSum (fun k : ℕ => z ^ (k + 1)) (z * (1 - z)⁻¹) := by
    have h0 := (hasSum_geometric_of_norm_lt_one hnorm).mul_left z
    exact h0.congr_fun (fun k => by rw [pow_succ'])
  have hre := Complex.reCLM.hasSum hgeom
  have hfun : ∀ k : ℕ,
      (1 / 4 : ℝ) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * t) =
        Complex.reCLM (z ^ (k + 1)) := by
    intro k
    simp only [Complex.reCLM_apply, z, mul_pow, ← Complex.exp_nat_mul]
    have hexp : (((k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) =
        ((((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simp [θ, mul_assoc]
  have hsum : Complex.reCLM (z * (1 - z)⁻¹) =
      (4 * Real.cos (Real.pi * t) - 1) / (17 - 8 * Real.cos (Real.pi * t)) := by
    simp only [Complex.reCLM_apply]
    have h1z : (1 : ℂ) - z ≠ 0 := by
      intro h0
      have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
      rw [hz1, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    have hden_ne : ((17 - 8 * Real.cos θ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (denom_pos t).ne'
    have hval : z * (1 - z)⁻¹ =
        (((4 * Real.cos θ - 1 : ℝ) : ℂ) + ((4 * Real.sin θ : ℝ) : ℂ) * Complex.I) /
          ((17 - 8 * Real.cos θ : ℝ) : ℂ) := by
      rw [mul_inv_eq_iff_eq_mul₀ h1z, div_mul_eq_mul_div, eq_div_iff hden_ne]
      have hz_eq : z = ((1 / 4 : ℝ) : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
        simp [z, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [hz_eq]
      have hsc : Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 = 1 :=
        Complex.cos_sq_add_sin_sq (θ : ℂ)
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      linear_combination -hsc + Complex.sin (θ : ℂ) ^ 2 * hI
    rw [hval, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, div_eq_mul_inv, θ]
    ring
  rw [hsum] at hre
  exact hre.congr_fun hfun

private lemma K_hasSum (t : ℝ) :
    HasSum (fun k : ℕ => dk k * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * t))
      (K t - (2 + Real.cos (ω * t))) := by
  have h := (hasSum_geom_cos t).mul_left (1 / 10 : ℝ)
  have hsum : (1 / 10 : ℝ) * ((4 * Real.cos (Real.pi * t) - 1) / (17 - 8 * Real.cos (Real.pi * t))) =
      K t - (2 + Real.cos (ω * t)) := by
    unfold K; ring
  rw [hsum] at h
  exact h.congr_fun (fun k => by unfold dk; ring)

private lemma tsum_intervalIntegral_of_bound {g : ℕ → ℝ → ℝ} {b : ℕ → ℝ}
    (hg_cont : ∀ k, Continuous (g k))
    (hbound : ∀ k, ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g k x‖ ≤ b k)
    (hb : Summable b) :
    ∑' k : ℕ, ∫ x in (-1 : ℝ)..1, g k x = ∫ x in (-1 : ℝ)..1, ∑' k : ℕ, g k x := by
  let f : ℕ → C(ℝ, ℝ) := fun k => ⟨g k, hg_cont k⟩
  have hf_sum : Summable fun k : ℕ =>
      ‖(f k).restrict (⟨Set.uIcc (-1 : ℝ) 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hb
    rw [ContinuousMap.norm_le _ (by
      have h0 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
      exact le_trans (norm_nonneg _) (hbound k (-1) h0))]
    intro x
    have hx' : (x : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
      have hmem : (x : ℝ) ∈ Set.uIcc (-1 : ℝ) 1 := x.2
      exact (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)) ▸ hmem
    exact hbound k x hx'
  exact intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hf_sum

private lemma continuous_bound_Icc {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ M := by
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨x₀, _, hmax⟩ := hcomp.exists_isMaxOn hne (hf.abs.continuousOn)
  exact ⟨|f x₀|, abs_nonneg _, fun x hx => hmax hx⟩

private lemma integral_cos_mul_eq (a : ℝ) (ha : a ≠ 0) :
    ∫ x in (-1 : ℝ)..1, Real.cos (a * x) = 2 * Real.sin a / a := by
  have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t => Real.sin (a * t) / a) (Real.cos (a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun t => Real.sin (a * t)) (Real.cos (a * x) * a) x :=
      (Real.hasDerivAt_sin (a * x)).comp x h1
    have h3 : HasDerivAt (fun t => Real.sin (a * t) / a) (Real.cos (a * x) * a / a) x :=
      h2.div_const a
    rwa [mul_div_cancel_right₀ _ ha] at h3
  have hint : IntervalIntegrable (fun x => Real.cos (a * x)) volume (-1) 1 :=
    (by fun_prop : Continuous fun x => Real.cos (a * x)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [mul_one, mul_neg, Real.sin_neg]
  ring

private lemma integral_sin_mul_eq (a : ℝ) :
    ∫ x in (-1 : ℝ)..1, Real.sin (a * x) = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t => (-1 : ℝ) * Real.cos (a * t) / a) (Real.sin (a * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t => a * t) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      have h2 : HasDerivAt (fun t => Real.cos (a * t)) (-Real.sin (a * x) * a) x :=
        (Real.hasDerivAt_cos (a * x)).comp x h1
      have h3 : HasDerivAt (fun t => (-1 : ℝ) * Real.cos (a * t)) (Real.sin (a * x) * a) x := by
        have h2m := h2.const_mul (-1 : ℝ)
        have heq : (-1 : ℝ) * (-Real.sin (a * x) * a) = Real.sin (a * x) * a := by ring
        rwa [heq] at h2m
      have h4 : HasDerivAt (fun t => (-1 : ℝ) * Real.cos (a * t) / a) (Real.sin (a * x) * a / a) x :=
        h3.div_const a
      rwa [mul_div_cancel_right₀ _ ha] at h4
    have hint : IntervalIntegrable (fun x => Real.sin (a * x)) volume (-1) 1 :=
      (by fun_prop : Continuous fun x => Real.sin (a * x)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp [mul_neg, Real.cos_neg]

private lemma integral_odd_eq_zero {f : ℝ → ℝ} (hf : IsOddOn f) :
    ∫ x in (-1 : ℝ)..1, f x = 0 := by
  have h1 : ∫ x in (-1 : ℝ)..1, f (-x) = ∫ x in (-1 : ℝ)..1, f x := by
    simpa only [neg_neg] using intervalIntegral.integral_comp_neg f (a := (-1 : ℝ)) (b := 1)
  have h2 : ∫ x in (-1 : ℝ)..1, f (-x) = ∫ x in (-1 : ℝ)..1, -f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    exact hf x hx
  rw [intervalIntegral.integral_neg] at h2
  linarith

private lemma integral_cs (k : ℕ) : ∫ x in (-1 : ℝ)..1, cs k x = 0 := by
  unfold cs
  have ha : (((k + 1 : ℕ) : ℝ) * Real.pi) ≠ 0 := by positivity
  rw [integral_cos_mul_eq _ ha, Real.sin_nat_mul_pi]
  ring

private lemma integral_sn (k : ℕ) : ∫ x in (-1 : ℝ)..1, sn k x = 0 := by
  unfold sn
  exact integral_sin_mul_eq _

private lemma integral_cs_mul_cs (k j : ℕ) :
    ∫ x in (-1 : ℝ)..1, cs k x * cs j x = if k = j then 1 else 0 := by
  have htrig : ∀ x : ℝ, cs k x * cs j x =
      (Real.cos ((((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * Real.pi * x) +
       Real.cos ((((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi * x)) / 2 := by
    intro x
    unfold cs
    have h1 := Real.cos_sub (((k + 1 : ℕ) : ℝ) * Real.pi * x) (((j + 1 : ℕ) : ℝ) * Real.pi * x)
    have h2 := Real.cos_add (((k + 1 : ℕ) : ℝ) * Real.pi * x) (((j + 1 : ℕ) : ℝ) * Real.pi * x)
    have e1 : (((k + 1 : ℕ) : ℝ) * Real.pi * x - ((j + 1 : ℕ) : ℝ) * Real.pi * x) =
        (((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * Real.pi * x := by ring
    have e2 : (((k + 1 : ℕ) : ℝ) * Real.pi * x + ((j + 1 : ℕ) : ℝ) * Real.pi * x) =
        (((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi * x := by ring
    rw [e1] at h1
    rw [e2] at h2
    linarith
  simp_rw [htrig]
  rw [intervalIntegral.integral_div,
    int_add (by fun_prop) (by fun_prop)]
  have hplus_ne : ((((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi) ≠ 0 := by positivity
  have hplus : ∫ x in (-1 : ℝ)..1,
      Real.cos ((((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi * x) = 0 := by
    rw [integral_cos_mul_eq _ hplus_ne]
    have : (((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi =
        (((k + 1 + (j + 1) : ℕ) : ℝ) * Real.pi) := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
    ring
  rw [hplus, add_zero]
  by_cases hkj : k = j
  · subst hkj
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, ↓reduceIte]
    norm_num
  · simp only [hkj, ↓reduceIte]
    have hdiff_ne : ((((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * Real.pi) ≠ 0 := by
      apply mul_ne_zero _ Real.pi_ne_zero
      rw [sub_ne_zero]
      exact_mod_cast (show k + 1 ≠ j + 1 by omega)
    rw [integral_cos_mul_eq _ hdiff_ne]
    have hsin : Real.sin ((((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * Real.pi) = 0 := by
      have heq : ((((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * Real.pi) =
          ((((k + 1 : ℤ) - (j + 1 : ℤ) : ℤ) : ℝ) * Real.pi) := by push_cast; ring
      rw [heq]
      exact Real.sin_int_mul_pi ((k + 1 : ℤ) - (j + 1 : ℤ))
    rw [hsin]
    ring

private lemma integral_sn_mul_sn (k j : ℕ) :
    ∫ x in (-1 : ℝ)..1, sn k x * sn j x = if k = j then 1 else 0 := by
  have htrig : ∀ x : ℝ, sn k x * sn j x =
      (Real.cos ((((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * Real.pi * x) -
       Real.cos ((((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi * x)) / 2 := by
    intro x
    unfold sn
    have h1 := Real.cos_sub (((k + 1 : ℕ) : ℝ) * Real.pi * x) (((j + 1 : ℕ) : ℝ) * Real.pi * x)
    have h2 := Real.cos_add (((k + 1 : ℕ) : ℝ) * Real.pi * x) (((j + 1 : ℕ) : ℝ) * Real.pi * x)
    have e1 : (((k + 1 : ℕ) : ℝ) * Real.pi * x - ((j + 1 : ℕ) : ℝ) * Real.pi * x) =
        (((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * Real.pi * x := by ring
    have e2 : (((k + 1 : ℕ) : ℝ) * Real.pi * x + ((j + 1 : ℕ) : ℝ) * Real.pi * x) =
        (((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi * x := by ring
    rw [e1] at h1
    rw [e2] at h2
    linarith
  simp_rw [htrig]
  rw [intervalIntegral.integral_div,
    int_sub (by fun_prop) (by fun_prop)]
  have hplus_ne : ((((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi) ≠ 0 := by positivity
  have hplus : ∫ x in (-1 : ℝ)..1,
      Real.cos ((((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi * x) = 0 := by
    rw [integral_cos_mul_eq _ hplus_ne]
    have : (((k + 1 : ℕ) : ℝ) + ((j + 1 : ℕ) : ℝ)) * Real.pi =
        (((k + 1 + (j + 1) : ℕ) : ℝ) * Real.pi) := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
    ring
  rw [hplus, sub_zero]
  by_cases hkj : k = j
  · subst hkj
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
      smul_eq_mul, ↓reduceIte]
    norm_num
  · simp only [hkj, ↓reduceIte]
    have hdiff_ne : ((((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * Real.pi) ≠ 0 := by
      apply mul_ne_zero _ Real.pi_ne_zero
      rw [sub_ne_zero]
      exact_mod_cast (show k + 1 ≠ j + 1 by omega)
    rw [integral_cos_mul_eq _ hdiff_ne]
    have hsin : Real.sin ((((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * Real.pi) = 0 := by
      have heq : ((((k + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * Real.pi) =
          ((((k + 1 : ℤ) - (j + 1 : ℤ) : ℤ) : ℝ) * Real.pi) := by push_cast; ring
      rw [heq]
      exact Real.sin_int_mul_pi ((k + 1 : ℤ) - (j + 1 : ℤ))
    rw [hsin]
    ring

private lemma fourierCoeffOn_real_zero (f : ℝ → ℝ) :
    ‖fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x => (f x : ℂ)) 0‖ ^ 2 =
      (1 / 2 : ℝ) * c0 f ^ 2 := by
  rw [fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, one_smul]
  have hint : ∫ x in (-1 : ℝ)..1, (f x : ℂ) = ((∫ x in (-1 : ℝ)..1, f x : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hint, Complex.real_smul]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold c0
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith

private lemma fourierCoeffOn_real_pos {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ) :
    ‖fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x => (f x : ℂ)) (k + 1 : ℤ)‖ ^ 2 =
      (1 / 4 : ℝ) * (ck f k ^ 2 + sk f k ^ 2) := by
  rw [fourierCoeffOn_eq_integral]
  have hsub : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
  have hf_eq : ∀ x : ℝ,
      fourier (-(k + 1 : ℤ)) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • (f x : ℂ) =
        ((f x * cs k x : ℝ) : ℂ) + (((-(f x * sn k x) : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [smul_eq_mul, fourier_coe_apply]
    have hexp : 2 * ↑Real.pi * Complex.I * ↑(-(k + 1 : ℤ)) * ↑x / ↑((1 : ℝ) - (-1 : ℝ)) =
        ((-(((k + 1 : ℕ) : ℝ) * Real.pi * x) : ℝ) : ℂ) * Complex.I := by
      rw [hsub]
      push_cast
      ring
    rw [hexp, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, cs, sn]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  simp_rw [hf_eq]
  have hint1 : IntervalIntegrable (fun x => ((f x * cs k x : ℝ) : ℂ)) volume (-1) 1 :=
    (Complex.continuous_ofReal.comp (hf.mul (continuous_cs k))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x => ((-(f x * sn k x) : ℝ) : ℂ) * Complex.I) volume (-1) 1 :=
    ((Complex.continuous_ofReal.comp (hf.mul (continuous_sn k)).neg).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_neg]
  rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_sq : ‖((ck f k : ℝ) : ℂ) + ((-(sk f k) : ℝ) : ℂ) * Complex.I‖ ^ 2 =
      ck f k ^ 2 + sk f k ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [show (∫ x in (-1 : ℝ)..1, f x * cs k x) = ck f k from rfl,
    show (∫ x in (-1 : ℝ)..1, f x * sn k x) = sk f k from rfl, hnorm_sq, hsub]
  norm_num

private lemma fourierCoeffOn_real_neg {f : ℝ → ℝ} (hf : Continuous f) (k : ℕ) :
    ‖fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x => (f x : ℂ)) (-(k + 1 : ℤ))‖ ^ 2 =
      (1 / 4 : ℝ) * (ck f k ^ 2 + sk f k ^ 2) := by
  rw [fourierCoeffOn_eq_integral]
  have hsub : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
  have hf_eq : ∀ x : ℝ,
      fourier (-(-(k + 1 : ℤ))) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • (f x : ℂ) =
        ((f x * cs k x : ℝ) : ℂ) + (((f x * sn k x : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [smul_eq_mul, fourier_coe_apply]
    have hexp : 2 * ↑Real.pi * Complex.I * ↑(-(-(k + 1 : ℤ))) * ↑x / ↑((1 : ℝ) - (-1 : ℝ)) =
        ((((k + 1 : ℕ) : ℝ) * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      rw [hsub]
      push_cast
      ring
    rw [hexp, Complex.exp_mul_I]
    simp only [cs, sn]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  simp_rw [hf_eq]
  have hint1 : IntervalIntegrable (fun x => ((f x * cs k x : ℝ) : ℂ)) volume (-1) 1 :=
    (Complex.continuous_ofReal.comp (hf.mul (continuous_cs k))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x => ((f x * sn k x : ℝ) : ℂ) * Complex.I) volume (-1) 1 :=
    ((Complex.continuous_ofReal.comp (hf.mul (continuous_sn k))).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  rw [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_sq : ‖((ck f k : ℝ) : ℂ) + ((sk f k : ℝ) : ℂ) * Complex.I‖ ^ 2 =
      ck f k ^ 2 + sk f k ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [show (∫ x in (-1 : ℝ)..1, f x * cs k x) = ck f k from rfl,
    show (∫ x in (-1 : ℝ)..1, f x * sn k x) = sk f k from rfl, hnorm_sq, hsub]
  norm_num

private lemma parseval_real {f : ℝ → ℝ} (hf : Continuous f) :
    HasSum (fun k : ℕ => ck f k ^ 2 + sk f k ^ 2) ((∫ x in (-1 : ℝ)..1, f x ^ 2) - c0 f ^ 2) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  obtain ⟨M, _, hM⟩ := continuous_bound_Icc hf
  have hL2 : MemLp (fun x => (f x : ℂ)) 2 (volume.restrict (Set.Ioc (-1 : ℝ) 1)) := by
    apply MemLp.of_bound (Complex.continuous_ofReal.comp hf).aestronglyMeasurable M
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa [Complex.norm_real, Real.norm_eq_abs] using hM x ⟨hx.1.le, hx.2⟩
  have hP := hasSum_sq_fourierCoeffOn hab hL2
  have hsum_int : ((1 : ℝ) - (-1 : ℝ))⁻¹ • ∫ x in (-1 : ℝ)..1, ‖(f x : ℂ)‖ ^ 2 =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, f x ^ 2 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul]
    norm_num
  rw [hsum_int] at hP
  have hP_summable : Summable (fun i : ℤ => ‖fourierCoeffOn hab (fun x => (f x : ℂ)) i‖ ^ 2) :=
    hP.summable
  have hpos_sum : Summable (fun k : ℕ => ‖fourierCoeffOn hab (fun x => (f x : ℂ)) (k + 1 : ℤ)‖ ^ 2) := by
    refine hP_summable.comp_injective (fun a b h => ?_)
    omega
  have hsplit : ∑' i : ℤ, ‖fourierCoeffOn hab (fun x => (f x : ℂ)) i‖ ^ 2 =
      ‖fourierCoeffOn hab (fun x => (f x : ℂ)) 0‖ ^ 2 +
      ∑' k : ℕ, ‖fourierCoeffOn hab (fun x => (f x : ℂ)) (k + 1 : ℤ)‖ ^ 2 +
      ∑' k : ℕ, ‖fourierCoeffOn hab (fun x => (f x : ℂ)) (-(k + 1 : ℤ))‖ ^ 2 := by
    rw [tsum_int_eq_zero_add_tsum_pnat hP_summable]
    have hp1 : (∑' n : ℕ+, ‖fourierCoeffOn hab (fun x => (f x : ℂ)) (n : ℤ)‖ ^ 2) =
        ∑' k : ℕ, ‖fourierCoeffOn hab (fun x => (f x : ℂ)) (k + 1 : ℤ)‖ ^ 2 := by
      rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => ‖fourierCoeffOn hab (fun x => (f x : ℂ)) (n : ℤ)‖ ^ 2)]
      congr 1
    have hp2 : (∑' n : ℕ+, ‖fourierCoeffOn hab (fun x => (f x : ℂ)) (-(n : ℤ))‖ ^ 2) =
        ∑' k : ℕ, ‖fourierCoeffOn hab (fun x => (f x : ℂ)) (-(k + 1 : ℤ))‖ ^ 2 := by
      rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => ‖fourierCoeffOn hab (fun x => (f x : ℂ)) (-(n : ℤ))‖ ^ 2)]
      congr 1
    rw [hp1, hp2]
  rw [hP.tsum_eq, fourierCoeffOn_real_zero f] at hsplit
  simp_rw [fourierCoeffOn_real_pos hf, fourierCoeffOn_real_neg hf] at hsplit hpos_sum
  have hcs_sum : Summable (fun k : ℕ => ck f k ^ 2 + sk f k ^ 2) := by
    have := hpos_sum.mul_left (4 : ℝ)
    exact this.congr (fun k => by ring)
  have htsum_eq : ∑' k : ℕ, (ck f k ^ 2 + sk f k ^ 2) =
      (∫ x in (-1 : ℝ)..1, f x ^ 2) - c0 f ^ 2 := by
    rw [tsum_mul_left] at hsplit
    linarith
  rw [← htsum_eq]
  exact hcs_sum.hasSum

private lemma parseval_inner {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun k : ℕ => ck f k * ck g k + sk f k * sk g k)
      ((∫ x in (-1 : ℝ)..1, f x * g x) - c0 f * c0 g) := by
  have hadd := parseval_real (hf.add hg)
  have hsub := parseval_real (hf.sub hg)
  have hdiff := (hadd.sub hsub).mul_left (1 / 4 : ℝ)
  have hc0_add : c0 (f + g) = c0 f + c0 g := by
    unfold c0
    rw [show (fun x => (f + g) x) = (fun x => f x + g x) from rfl, int_add hf hg]
    ring
  have hc0_sub : c0 (f - g) = c0 f - c0 g := by
    unfold c0
    rw [show (fun x => (f - g) x) = (fun x => f x - g x) from rfl, int_sub hf hg]
    ring
  have hck_add : ∀ k, ck (f + g) k = ck f k + ck g k := fun k => by
    unfold ck
    simp_rw [Pi.add_apply, add_mul]
    exact int_add (hf.mul (continuous_cs k)) (hg.mul (continuous_cs k))
  have hck_sub : ∀ k, ck (f - g) k = ck f k - ck g k := fun k => by
    unfold ck
    simp_rw [Pi.sub_apply, sub_mul]
    exact int_sub (hf.mul (continuous_cs k)) (hg.mul (continuous_cs k))
  have hsk_add : ∀ k, sk (f + g) k = sk f k + sk g k := fun k => by
    unfold sk
    simp_rw [Pi.add_apply, add_mul]
    exact int_add (hf.mul (continuous_sn k)) (hg.mul (continuous_sn k))
  have hsk_sub : ∀ k, sk (f - g) k = sk f k - sk g k := fun k => by
    unfold sk
    simp_rw [Pi.sub_apply, sub_mul]
    exact int_sub (hf.mul (continuous_sn k)) (hg.mul (continuous_sn k))
  have hsum_eq : (1 / 4 : ℝ) * (((∫ x in (-1 : ℝ)..1, (f + g) x ^ 2) - c0 (f + g) ^ 2) -
      ((∫ x in (-1 : ℝ)..1, (f - g) x ^ 2) - c0 (f - g) ^ 2)) =
      (∫ x in (-1 : ℝ)..1, f x * g x) - c0 f * c0 g := by
    rw [hc0_add, hc0_sub]
    have hint : (∫ x in (-1 : ℝ)..1, (f + g) x ^ 2) - (∫ x in (-1 : ℝ)..1, (f - g) x ^ 2) =
        4 * ∫ x in (-1 : ℝ)..1, f x * g x := by
      rw [← int_sub (f := fun x => (f + g) x ^ 2) (g := fun x => (f - g) x ^ 2)
        ((hf.add hg).pow 2) ((hf.sub hg).pow 2), ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    linarith
  rw [hsum_eq] at hdiff
  exact hdiff.congr_fun (fun k => by rw [hck_add, hck_sub, hsk_add, hsk_sub]; ring)

private lemma integral_sq_pos_of_nonzero {f : ℝ → ℝ} (hf : Continuous f)
    (hne : ∃ x ∈ Set.Icc (-1 : ℝ) 1, f x ≠ 0) :
    0 < ∫ x in (-1 : ℝ)..1, f x ^ 2 := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  have hpos_x₀ : 0 < f x₀ ^ 2 := sq_pos_of_ne_zero hfx₀
  have hcont_sq : Continuous (fun x => f x ^ 2) := hf.pow 2
  have hnhds : ∀ᶠ x in nhds x₀, f x₀ ^ 2 / 2 < f x ^ 2 :=
    (hcont_sq.continuousAt.eventually (lt_mem_nhds (by linarith)))
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
  let a := max (-1 : ℝ) (x₀ - δ / 2)
  let b := min (1 : ℝ) (x₀ + δ / 2)
  have hab : a < b := by
    have hx1 : -1 ≤ x₀ := hx₀.1
    have hx2 : x₀ ≤ 1 := hx₀.2
    simp only [a, b, max_lt_iff, lt_min_iff]
    constructor <;> constructor <;> linarith
  have ha1 : -1 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hsub1 : ∫ x in (-1 : ℝ)..a, f x ^ 2 ≥ 0 :=
    intervalIntegral.integral_nonneg ha1 (fun x _ => sq_nonneg _)
  have hsub2 : ∫ x in b..1, f x ^ 2 ≥ 0 :=
    intervalIntegral.integral_nonneg hb1 (fun x _ => sq_nonneg _)
  have hmid : (b - a) * (f x₀ ^ 2 / 2) ≤ ∫ x in a..b, f x ^ 2 := by
    have hconst : ∫ _x in a..b, (f x₀ ^ 2 / 2) = (b - a) * (f x₀ ^ 2 / 2) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    apply intervalIntegral.integral_mono_on hab.le
      intervalIntegrable_const (hcont_sq.intervalIntegrable _ _)
    intro x hx
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : x₀ - δ / 2 ≤ x := le_trans (le_max_right _ _) hx.1
      have h2 : x ≤ x₀ + δ / 2 := le_trans hx.2 (min_le_right _ _)
      constructor <;> linarith
    exact (hδ hdist).le
  have hsplit1 : (∫ x in (-1 : ℝ)..a, f x ^ 2) + (∫ x in a..b, f x ^ 2) =
      ∫ x in (-1 : ℝ)..b, f x ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (-1) a) (hcont_sq.intervalIntegrable a b)
  have hsplit2 : (∫ x in (-1 : ℝ)..b, f x ^ 2) + (∫ x in b..1, f x ^ 2) =
      ∫ x in (-1 : ℝ)..1, f x ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (-1) b) (hcont_sq.intervalIntegrable b 1)
  have hba_pos : 0 < (b - a) * (f x₀ ^ 2 / 2) := mul_pos (sub_pos.mpr hab) (by linarith)
  linarith

private lemma eq_zero_of_fourier_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : c0 f = 0) (hc : ∀ k, ck f k = 0) (hs : ∀ k, sk f k = 0) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = 0 := by
  by_contra h
  push Not at h
  have hpos := integral_sq_pos_of_nonzero hf h
  have hP := parseval_real hf
  have hzero : (fun k : ℕ => ck f k ^ 2 + sk f k ^ 2) = 0 := by
    ext k; simp [hc k, hs k]
  rw [hzero] at hP
  have hsum0 : (∫ x in (-1 : ℝ)..1, f x ^ 2) - c0 f ^ 2 = 0 :=
    hP.unique hasSum_zero
  rw [h0] at hsum0
  linarith

private lemma sin_omega : Real.sin ω = -Real.sqrt 2 / 2 := by
  unfold ω
  have h : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_four]
  ring

private lemma sin_two_omega : Real.sin (2 * ω) = 1 := by
  unfold ω
  have h : 2 * (5 * Real.pi / 4) = Real.pi / 2 + 2 * Real.pi := by ring
  rw [h, Real.sin_add_two_pi, Real.sin_pi_div_two]

private lemma c0_u_eq : c0 u = -4 / (5 * Real.pi) := by
  unfold c0 u
  have hω : ω ≠ 0 := by unfold ω; positivity
  rw [integral_cos_mul_eq ω hω, sin_omega]
  unfold ω
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma c0_u_sq : c0 u ^ 2 = 16 / (25 * Real.pi ^ 2) := by
  rw [c0_u_eq]
  ring

private lemma c0_u_ne_zero : c0 u ≠ 0 := by
  rw [c0_u_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  positivity

private lemma integral_u_sq : ∫ x in (-1 : ℝ)..1, u x ^ 2 = 1 + 2 / (5 * Real.pi) := by
  have htrig : ∀ x : ℝ, u x ^ 2 = (1 + Real.cos (2 * ω * x)) / 2 := by
    intro x
    unfold u
    have h := Real.cos_two_mul (ω * x)
    have e : 2 * (ω * x) = 2 * ω * x := by ring
    rw [e] at h
    linarith
  simp_rw [htrig]
  rw [intervalIntegral.integral_div, int_add continuous_const (by fun_prop)]
  have h2ω : 2 * ω ≠ 0 := by unfold ω; positivity
  rw [integral_cos_mul_eq (2 * ω) h2ω, sin_two_omega]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  unfold ω
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private lemma integral_v_sq : ∫ x in (-1 : ℝ)..1, v x ^ 2 = 1 - 2 / (5 * Real.pi) := by
  have hsum : (∫ x in (-1 : ℝ)..1, u x ^ 2) + (∫ x in (-1 : ℝ)..1, v x ^ 2) = 2 := by
    rw [← int_add (f := fun x => u x ^ 2) (g := fun x => v x ^ 2)
      (continuous_u.pow 2) (continuous_v.pow 2)]
    have h1 : ∀ x : ℝ, u x ^ 2 + v x ^ 2 = 1 := fun x => Real.cos_sq_add_sin_sq (ω * x)
    simp_rw [h1]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  linarith [integral_u_sq]

private lemma ck_u_eq (k : ℕ) :
    ck u k = (-1 : ℝ) ^ (k + 1) * (2 * ω * Real.sin ω) /
      (ω ^ 2 - (((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2) := by
  unfold ck u cs
  set b : ℝ := ((k + 1 : ℕ) : ℝ) * Real.pi
  have htrig : ∀ x : ℝ, Real.cos (ω * x) * Real.cos (b * x) =
      (Real.cos ((ω - b) * x) + Real.cos ((ω + b) * x)) / 2 := by
    intro x
    have h1 := Real.cos_sub (ω * x) (b * x)
    have h2 := Real.cos_add (ω * x) (b * x)
    have e1 : ω * x - b * x = (ω - b) * x := by ring
    have e2 : ω * x + b * x = (ω + b) * x := by ring
    rw [e1] at h1
    rw [e2] at h2
    linarith
  simp_rw [htrig]
  rw [intervalIntegral.integral_div, int_add (by fun_prop) (by fun_prop)]
  have hmb : ω - b ≠ 0 := by
    intro h0
    have heq : (5 : ℝ) / 4 = ((k + 1 : ℕ) : ℝ) := by
      have : ω = b := sub_eq_zero.mp h0
      unfold ω at this
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have : 5 / 4 * Real.pi = ((k + 1 : ℕ) : ℝ) * Real.pi := by linarith
      exact mul_right_cancel₀ hpi this
    have h4 : (5 : ℝ) = 4 * ((k + 1 : ℕ) : ℝ) := by linarith
    have hnat : 5 = 4 * (k + 1) := by exact_mod_cast h4
    omega
  have hpb : ω + b ≠ 0 := by
    unfold ω b
    positivity
  rw [integral_cos_mul_eq (ω - b) hmb, integral_cos_mul_eq (ω + b) hpb]
  have hs1 : Real.sin (ω - b) = (-1 : ℝ) ^ (k + 1) * Real.sin ω := by
    rw [Real.sin_sub]
    have hsb : Real.sin b = 0 := Real.sin_nat_mul_pi (k + 1)
    have hcb : Real.cos b = (-1 : ℝ) ^ (k + 1) := Real.cos_nat_mul_pi (k + 1)
    rw [hsb, hcb]
    ring
  have hs2 : Real.sin (ω + b) = (-1 : ℝ) ^ (k + 1) * Real.sin ω := by
    rw [Real.sin_add]
    have hsb : Real.sin b = 0 := Real.sin_nat_mul_pi (k + 1)
    have hcb : Real.cos b = (-1 : ℝ) ^ (k + 1) := Real.cos_nat_mul_pi (k + 1)
    rw [hsb, hcb]
    ring
  rw [hs1, hs2]
  have hsq_ne : ω ^ 2 - b ^ 2 ≠ 0 := by
    have : ω ^ 2 - b ^ 2 = (ω - b) * (ω + b) := by ring
    rw [this]
    exact mul_ne_zero hmb hpb
  field_simp [hmb, hpb, hsq_ne]
  ring

private lemma sk_u_eq (k : ℕ) : sk u k = 0 := by
  unfold sk u sn
  apply integral_odd_eq_zero
  intro x _
  dsimp only
  simp [mul_neg, Real.cos_neg, Real.sin_neg]

private lemma summable_abs_ck_u : Summable (fun k : ℕ => |ck u k|) := by
  have hinv : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hinv_shift : Summable (fun k : ℕ => (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 1).mpr hinv
  have hbound : Summable (fun k : ℕ =>
      (32 * (2 * ω * |Real.sin ω|) / Real.pi ^ 2) * (1 / (((k + 1 : ℕ) : ℝ) ^ 2))) :=
    hinv_shift.mul_left _
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hbound
  rw [ck_u_eq, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hnum_eq : |2 * ω * Real.sin ω| = 2 * ω * |Real.sin ω| := by
    rw [abs_mul, abs_of_pos (by unfold ω; positivity)]
  rw [hnum_eq]
  have hden_ge : Real.pi ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2) / 32 ≤
      |ω ^ 2 - (((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2| := by
    unfold ω
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    by_cases hk0 : k = 0
    · subst hk0
      have : (5 * Real.pi / 4) ^ 2 - (((0 + 1 : ℕ) : ℝ) * Real.pi) ^ 2 =
          9 / 16 * Real.pi ^ 2 := by push_cast; ring
      rw [this, abs_of_pos (by positivity)]
      push_cast
      nlinarith
    · have hk1 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ k + 1 by omega)
      have hk1sq : (4 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hdiff_eq : (5 * Real.pi / 4) ^ 2 - (((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2 =
          Real.pi ^ 2 * (25 / 16 - ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
      rw [hdiff_eq]
      have hneg : Real.pi ^ 2 * (25 / 16 - ((k + 1 : ℕ) : ℝ) ^ 2) < 0 := by nlinarith
      rw [abs_of_neg hneg]
      nlinarith
  have hpos_lhs : 0 < Real.pi ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2) / 32 := by positivity
  have hdiv : 2 * ω * |Real.sin ω| / |ω ^ 2 - (((k + 1 : ℕ) : ℝ) * Real.pi) ^ 2| ≤
      2 * ω * |Real.sin ω| / (Real.pi ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2) / 32) := by
    apply div_le_div_of_nonneg_left (by unfold ω; positivity) hpos_lhs hden_ge
  refine le_trans hdiv (le_of_eq ?_)
  field_simp

private lemma u_fourier_eq (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    u x = c0 u / Real.sqrt 2 + ∑' k : ℕ, ck u k * cs k x := by
  let w : ℝ → ℝ := fun t => c0 u / Real.sqrt 2 + ∑' k : ℕ, ck u k * cs k t
  have htsum_cont : Continuous (fun t => ∑' k : ℕ, ck u k * cs k t) := by
    refine continuous_tsum (f := fun k t => ck u k * cs k t)
      (fun k => continuous_const.mul (continuous_cs k)) summable_abs_ck_u ?_
    intro k t
    rw [Real.norm_eq_abs, abs_mul]
    calc |ck u k| * |cs k t| ≤ |ck u k| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |ck u k| := mul_one _
  have hw_cont : Continuous w := continuous_const.add htsum_cont
  have hc0_w : c0 w = c0 u := by
    change (1 / Real.sqrt 2) * ∫ t in (-1 : ℝ)..1, (c0 u / Real.sqrt 2 + ∑' k : ℕ, ck u k * cs k t) = c0 u
    have hsum_int : ∫ t in (-1 : ℝ)..1, ∑' k : ℕ, ck u k * cs k t =
        ∑' k : ℕ, ∫ t in (-1 : ℝ)..1, ck u k * cs k t := by
      symm
      exact tsum_intervalIntegral_of_bound (g := fun k t => ck u k * cs k t)
        (fun k => continuous_const.mul (continuous_cs k))
        (fun k t _ => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |ck u k| * |cs k t| ≤ |ck u k| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |ck u k| := mul_one _)
        summable_abs_ck_u
    rw [int_add continuous_const htsum_cont, hsum_int]
    have hzero : ∀ k : ℕ, ∫ t in (-1 : ℝ)..1, ck u k * cs k t = 0 := fun k => by
      rw [intervalIntegral.integral_const_mul, integral_cs, mul_zero]
    simp_rw [hzero, tsum_zero, add_zero, intervalIntegral.integral_const, smul_eq_mul]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h2 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
    rw [h2]
    field_simp
    rw [hsq]
  have hck_w : ∀ j : ℕ, ck w j = ck u j := fun j => by
    unfold ck w
    simp_rw [add_mul]
    rw [int_add (f := fun t => c0 u / Real.sqrt 2 * cs j t)
      (g := fun t => (∑' k : ℕ, ck u k * cs k t) * cs j t)
      (continuous_const.mul (continuous_cs j)) (htsum_cont.mul (continuous_cs j))]
    rw [intervalIntegral.integral_const_mul, integral_cs, mul_zero, zero_add]
    have hmul_sum : ∀ t : ℝ, (∑' k : ℕ, ck u k * cs k t) * cs j t =
        ∑' k : ℕ, (ck u k * cs k t) * cs j t := fun t => by
      rw [← tsum_mul_right]
    simp_rw [hmul_sum]
    rw [← tsum_intervalIntegral_of_bound (g := fun k t => (ck u k * cs k t) * cs j t)
      (fun k => (continuous_const.mul (continuous_cs k)).mul (continuous_cs j))
      (fun k t _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |ck u k| * |cs k t| * |cs j t| ≤ |ck u k| * 1 * 1 := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_cos_le_one _
          _ = |ck u k| := by ring)
      summable_abs_ck_u]
    have hterm : ∀ k : ℕ, ∫ t in (-1 : ℝ)..1, ck u k * cs k t * cs j t =
        if k = j then ck u j else 0 := fun k => by
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul, integral_cs_mul_cs]
      split_ifs with hkj
      · subst hkj; ring
      · ring
    simp_rw [hterm]
    exact tsum_ite_eq j (fun _ => ck u j)
  have hsk_w : ∀ j : ℕ, sk w j = sk u j := fun j => by
    rw [sk_u_eq]
    unfold sk w
    apply integral_odd_eq_zero
    intro t _
    dsimp only
    have hcs_even : ∀ k : ℕ, cs k (-t) = cs k t := fun k => by
      unfold cs; simp [mul_neg, Real.cos_neg]
    have hsn_odd : sn j (-t) = -sn j t := by
      unfold sn; simp [mul_neg, Real.sin_neg]
    simp_rw [hcs_even, hsn_odd]
    ring
  have hdiff : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (u - w) t = 0 := by
    apply eq_zero_of_fourier_eq_zero (continuous_u.sub hw_cont)
    · unfold c0
      simp only [Pi.sub_apply]
      rw [int_sub continuous_u hw_cont]
      have h1 : (1 / Real.sqrt 2) * (∫ x in (-1 : ℝ)..1, u x) = c0 u := rfl
      have h2 : (1 / Real.sqrt 2) * (∫ x in (-1 : ℝ)..1, w x) = c0 w := rfl
      linarith [hc0_w]
    · intro j
      unfold ck
      simp only [Pi.sub_apply, sub_mul]
      rw [int_sub (f := fun t => u t * cs j t) (g := fun t => w t * cs j t)
        (continuous_u.mul (continuous_cs j)) (hw_cont.mul (continuous_cs j))]
      exact sub_eq_zero.mpr (hck_w j).symm
    · intro j
      unfold sk
      simp only [Pi.sub_apply, sub_mul]
      rw [int_sub (f := fun t => u t * sn j t) (g := fun t => w t * sn j t)
        (continuous_u.mul (continuous_sn j)) (hw_cont.mul (continuous_sn j))]
      exact sub_eq_zero.mpr (hsk_w j).symm
  have hx0 := hdiff x hx
  simp only [Pi.sub_apply, sub_eq_zero] at hx0
  exact hx0

private lemma integralOp_K_eq {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    integralOp K f x =
      2 * Real.sqrt 2 * c0 f +
      (∫ y in (-1 : ℝ)..1, u y * f y) * u x +
      (∫ y in (-1 : ℝ)..1, v y * f y) * v x +
      ∑' k : ℕ, dk k * (ck f k * cs k x + sk f k * sn k x) := by
  unfold integralOp
  obtain ⟨M, hM0, hM⟩ := continuous_bound_Icc hf
  have hK_split : ∀ y : ℝ, K (x - y) * f y =
      2 * f y + (u x * (u y * f y) + v x * (v y * f y)) +
      ∑' k : ℕ, dk k * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y)) * f y := by
    intro y
    have hK := (K_hasSum (x - y)).tsum_eq
    have hcos : Real.cos (ω * (x - y)) = u x * u y + v x * v y := by
      unfold u v
      rw [mul_sub, Real.cos_sub]
    have hKeq : K (x - y) = 2 + (u x * u y + v x * v y) +
        ∑' k : ℕ, dk k * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y)) := by
      linarith
    rw [hKeq, add_mul, add_mul, ← tsum_mul_right]
    ring
  simp_rw [hK_split]
  have htail_cont : Continuous (fun y =>
      ∑' k : ℕ, dk k * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y)) * f y) := by
    have : (fun y => ∑' k : ℕ, dk k * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y)) * f y) =
        (fun y => (K (x - y) - (2 + Real.cos (ω * (x - y)))) * f y) := by
      ext y
      rw [tsum_mul_right, (K_hasSum (x - y)).tsum_eq]
    rw [this]
    exact ((continuous_K.comp (continuous_const.sub continuous_id)).sub
      (by fun_prop : Continuous fun y => 2 + Real.cos (ω * (x - y)))).mul hf
  rw [int_add
    (f := fun y => 2 * f y + (u x * (u y * f y) + v x * (v y * f y)))
    (g := fun y => ∑' k : ℕ, dk k * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y)) * f y)
    ((continuous_const.mul hf).add
      ((continuous_const.mul (continuous_u.mul hf)).add
        (continuous_const.mul (continuous_v.mul hf))))
    htail_cont]
  rw [int_add (f := fun y => 2 * f y)
    (g := fun y => u x * (u y * f y) + v x * (v y * f y))
    (continuous_const.mul hf)
    ((continuous_const.mul (continuous_u.mul hf)).add
      (continuous_const.mul (continuous_v.mul hf)))]
  rw [int_add (f := fun y => u x * (u y * f y)) (g := fun y => v x * (v y * f y))
    (continuous_const.mul (continuous_u.mul hf))
    (continuous_const.mul (continuous_v.mul hf))]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have htsum : ∫ y in (-1 : ℝ)..1,
        ∑' k : ℕ, dk k * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y)) * f y =
      ∑' k : ℕ, ∫ y in (-1 : ℝ)..1,
        dk k * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y)) * f y := by
    symm
    exact tsum_intervalIntegral_of_bound
      (g := fun k y => dk k * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y)) * f y)
      (fun k => ((by fun_prop : Continuous fun y =>
        dk k * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y)))).mul hf)
      (fun k y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (dk_pos k)]
        have h1 : dk k * |Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y))| ≤ dk k * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (dk_pos k).le
        have h2 : dk k * |Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y))| * |f y| ≤
            (dk k * 1) * M :=
          mul_le_mul h1 (hM y hy) (abs_nonneg _) (mul_nonneg (dk_pos k).le zero_le_one)
        linarith)
      (summable_dk.mul_right M)
  rw [htsum]
  have hterm : ∀ k : ℕ, ∫ y in (-1 : ℝ)..1,
        dk k * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y)) * f y =
      dk k * (ck f k * cs k x + sk f k * sn k x) := fun k => by
    have hcos : ∀ y : ℝ, dk k * Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y)) * f y =
        dk k * (cs k x * (f y * cs k y) + sn k x * (f y * sn k y)) := by
      intro y
      have hsub : (((k + 1 : ℕ) : ℝ) * Real.pi * (x - y)) =
          (((k + 1 : ℕ) : ℝ) * Real.pi * x) - (((k + 1 : ℕ) : ℝ) * Real.pi * y) := by ring
      rw [hsub, Real.cos_sub]
      unfold cs sn
      ring
    simp_rw [hcos]
    rw [intervalIntegral.integral_const_mul,
      int_add (f := fun y => cs k x * (f y * cs k y)) (g := fun y => sn k x * (f y * sn k y))
        (continuous_const.mul (hf.mul (continuous_cs k)))
        (continuous_const.mul (hf.mul (continuous_sn k)))]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    unfold ck sk
    ring
  simp_rw [hterm]
  have h2c0 : 2 * ∫ y in (-1 : ℝ)..1, f y = 2 * Real.sqrt 2 * c0 f := by
    unfold c0
    have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
  rw [h2c0]
  ring

private lemma ck_abs_le {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ M) (k : ℕ) :
    |ck f k| ≤ 2 * M := by
  unfold ck
  have h1 := intervalIntegral.abs_integral_le_integral_abs (a := (-1 : ℝ)) (b := 1)
    (μ := volume) (by norm_num) (f := fun x => f x * cs k x)
  have h2 : ∫ x in (-1 : ℝ)..1, |f x * cs k x| ≤ ∫ _x in (-1 : ℝ)..1, M := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hf.mul (continuous_cs k)).abs.intervalIntegrable _ _)
      intervalIntegrable_const
    intro x hx
    rw [Pi.mul_apply, abs_mul]
    have hMnn : 0 ≤ M := le_trans (abs_nonneg (f x)) (hM x hx)
    have hmul : |f x| * |cs k x| ≤ M * 1 :=
      mul_le_mul (hM x hx) (Real.abs_cos_le_one _) (abs_nonneg _) hMnn
    linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

private lemma sk_abs_le {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ M) (k : ℕ) :
    |sk f k| ≤ 2 * M := by
  unfold sk
  have h1 := intervalIntegral.abs_integral_le_integral_abs (a := (-1 : ℝ)) (b := 1)
    (μ := volume) (by norm_num) (f := fun x => f x * sn k x)
  have h2 : ∫ x in (-1 : ℝ)..1, |f x * sn k x| ≤ ∫ _x in (-1 : ℝ)..1, M := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hf.mul (continuous_sn k)).abs.intervalIntegrable _ _)
      intervalIntegrable_const
    intro x hx
    rw [Pi.mul_apply, abs_mul]
    have hMnn : 0 ≤ M := le_trans (abs_nonneg (f x)) (hM x hx)
    have hmul : |f x| * |sn k x| ≤ M * 1 :=
      mul_le_mul (hM x hx) (Real.abs_sin_le_one _) (abs_nonneg _) hMnn
    linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

private lemma inner_integralOp_K_eq {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x in (-1 : ℝ)..1, f x * integralOp K f x =
      4 * c0 f ^ 2 +
      (∫ y in (-1 : ℝ)..1, u y * f y) ^ 2 +
      (∫ y in (-1 : ℝ)..1, v y * f y) ^ 2 +
      ∑' k : ℕ, dk k * (ck f k ^ 2 + sk f k ^ 2) := by
  obtain ⟨M, hM0, hM⟩ := continuous_bound_Icc hf
  simp_rw [integralOp_K_eq hf]
  have htail_cont : Continuous (fun x =>
      ∑' k : ℕ, dk k * (ck f k * cs k x + sk f k * sn k x)) := by
    refine continuous_tsum (f := fun k x => dk k * (ck f k * cs k x + sk f k * sn k x))
      (fun k => continuous_const.mul
        ((continuous_const.mul (continuous_cs k)).add (continuous_const.mul (continuous_sn k))))
      (summable_dk.mul_right (4 * M)) ?_
    intro k x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (dk_pos k)]
    have htri : |ck f k * cs k x + sk f k * sn k x| ≤ 4 * M := by
      calc |ck f k * cs k x + sk f k * sn k x|
          ≤ |ck f k * cs k x| + |sk f k * sn k x| := abs_add_le _ _
        _ = |ck f k| * |cs k x| + |sk f k| * |sn k x| := by rw [abs_mul, abs_mul]
        _ ≤ (2 * M) * 1 + (2 * M) * 1 := by
            gcongr
            · exact ck_abs_le hf hM k
            · exact Real.abs_cos_le_one _
            · exact sk_abs_le hf hM k
            · exact Real.abs_sin_le_one _
        _ = 4 * M := by ring
    exact mul_le_mul_of_nonneg_left htri (dk_pos k).le
  have hdist : ∀ x : ℝ,
      f x * (2 * Real.sqrt 2 * c0 f + (∫ y in (-1 : ℝ)..1, u y * f y) * u x +
        (∫ y in (-1 : ℝ)..1, v y * f y) * v x +
        ∑' k : ℕ, dk k * (ck f k * cs k x + sk f k * sn k x)) =
      f x * (2 * Real.sqrt 2 * c0 f) + f x * ((∫ y in (-1 : ℝ)..1, u y * f y) * u x) +
        f x * ((∫ y in (-1 : ℝ)..1, v y * f y) * v x) +
        f x * ∑' k : ℕ, dk k * (ck f k * cs k x + sk f k * sn k x) := fun x => by ring
  simp_rw [hdist]
  rw [int_add
    (f := fun x => f x * (2 * Real.sqrt 2 * c0 f) + f x * ((∫ y in (-1 : ℝ)..1, u y * f y) * u x) +
      f x * ((∫ y in (-1 : ℝ)..1, v y * f y) * v x))
    (g := fun x => f x * ∑' k : ℕ, dk k * (ck f k * cs k x + sk f k * sn k x))
    (((hf.mul continuous_const).add
      (hf.mul (continuous_const.mul continuous_u))).add
      (hf.mul (continuous_const.mul continuous_v)))
    (hf.mul htail_cont)]
  rw [int_add
    (f := fun x => f x * (2 * Real.sqrt 2 * c0 f) + f x * ((∫ y in (-1 : ℝ)..1, u y * f y) * u x))
    (g := fun x => f x * ((∫ y in (-1 : ℝ)..1, v y * f y) * v x))
    ((hf.mul continuous_const).add (hf.mul (continuous_const.mul continuous_u)))
    (hf.mul (continuous_const.mul continuous_v))]
  rw [int_add
    (f := fun x => f x * (2 * Real.sqrt 2 * c0 f))
    (g := fun x => f x * ((∫ y in (-1 : ℝ)..1, u y * f y) * u x))
    (hf.mul continuous_const) (hf.mul (continuous_const.mul continuous_u))]
  have h1 : ∫ x in (-1 : ℝ)..1, f x * (2 * Real.sqrt 2 * c0 f) = 4 * c0 f ^ 2 := by
    rw [intervalIntegral.integral_mul_const]
    unfold c0
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
    nlinarith
  have h2 : ∫ x in (-1 : ℝ)..1, f x * ((∫ y in (-1 : ℝ)..1, u y * f y) * u x) =
      (∫ y in (-1 : ℝ)..1, u y * f y) ^ 2 := by
    have : ∀ x : ℝ, f x * ((∫ y in (-1 : ℝ)..1, u y * f y) * u x) =
        (∫ y in (-1 : ℝ)..1, u y * f y) * (u x * f x) := fun x => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, sq]
  have h3 : ∫ x in (-1 : ℝ)..1, f x * ((∫ y in (-1 : ℝ)..1, v y * f y) * v x) =
      (∫ y in (-1 : ℝ)..1, v y * f y) ^ 2 := by
    have : ∀ x : ℝ, f x * ((∫ y in (-1 : ℝ)..1, v y * f y) * v x) =
        (∫ y in (-1 : ℝ)..1, v y * f y) * (v x * f x) := fun x => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, sq]
  rw [h1, h2, h3]
  congr 1
  have hmul_sum : ∀ x : ℝ, f x * (∑' k : ℕ, dk k * (ck f k * cs k x + sk f k * sn k x)) =
      ∑' k : ℕ, f x * (dk k * (ck f k * cs k x + sk f k * sn k x)) := fun x => by
    rw [← tsum_mul_left]
  simp_rw [hmul_sum]
  rw [← tsum_intervalIntegral_of_bound
    (g := fun k x => f x * (dk k * (ck f k * cs k x + sk f k * sn k x)))
    (fun k => hf.mul (continuous_const.mul
      ((continuous_const.mul (continuous_cs k)).add (continuous_const.mul (continuous_sn k)))))
    (fun k x hx => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (dk_pos k)]
      have htri : |ck f k * cs k x + sk f k * sn k x| ≤ 4 * M := by
        calc |ck f k * cs k x + sk f k * sn k x|
            ≤ |ck f k * cs k x| + |sk f k * sn k x| := abs_add_le _ _
          _ = |ck f k| * |cs k x| + |sk f k| * |sn k x| := by rw [abs_mul, abs_mul]
          _ ≤ (2 * M) * 1 + (2 * M) * 1 := by
              gcongr
              · exact ck_abs_le hf hM k
              · exact Real.abs_cos_le_one _
              · exact sk_abs_le hf hM k
              · exact Real.abs_sin_le_one _
          _ = 4 * M := by ring
      have h2' : dk k * |ck f k * cs k x + sk f k * sn k x| ≤ dk k * (4 * M) :=
        mul_le_mul_of_nonneg_left htri (dk_pos k).le
      have h3' : |f x| * (dk k * |ck f k * cs k x + sk f k * sn k x|) ≤ M * (dk k * (4 * M)) :=
        mul_le_mul (hM x hx) h2' (mul_nonneg (dk_pos k).le (abs_nonneg _)) hM0
      linarith)
    (summable_dk.mul_right (4 * M * M))]
  congr 1
  ext k
  have hsplit : ∀ x : ℝ, f x * (dk k * (ck f k * cs k x + sk f k * sn k x)) =
      dk k * (ck f k * (f x * cs k x) + sk f k * (f x * sn k x)) := fun x => by ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_const_mul,
    int_add (f := fun x => ck f k * (f x * cs k x)) (g := fun x => sk f k * (f x * sn k x))
      (continuous_const.mul (hf.mul (continuous_cs k)))
      (continuous_const.mul (hf.mul (continuous_sn k)))]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold ck sk
  ring

private lemma K_strictlyPositiveDefinite : IsStrictlyPositiveDefinite K := by
  intro f hf hne
  rw [inner_integralOp_K_eq hf]
  obtain ⟨M, hM0, hM⟩ := continuous_bound_Icc hf
  have hsum : Summable (fun k : ℕ => dk k * (ck f k ^ 2 + sk f k ^ 2)) := by
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (dk_pos k).le (by positivity))
      (fun k => ?_)
      (summable_dk.mul_right (8 * M ^ 2))
    have h1 : ck f k ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ck_abs_le hf hM k) 2
    have h2 : sk f k ^ 2 ≤ (2 * M) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (sk_abs_le hf hM k) 2
    have hle : ck f k ^ 2 + sk f k ^ 2 ≤ 8 * M ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hle (dk_pos k).le
  have hnonneg_tail : 0 ≤ ∑' k : ℕ, dk k * (ck f k ^ 2 + sk f k ^ 2) :=
    tsum_nonneg (fun k => mul_nonneg (dk_pos k).le (by positivity))
  by_contra hle
  push Not at hle
  have hsq1 : 0 ≤ (∫ y in (-1 : ℝ)..1, u y * f y) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (∫ y in (-1 : ℝ)..1, v y * f y) ^ 2 := sq_nonneg _
  have hc0 : c0 f = 0 := by nlinarith [sq_nonneg (c0 f)]
  have htail0 : ∑' k : ℕ, dk k * (ck f k ^ 2 + sk f k ^ 2) = 0 := by
    nlinarith [sq_nonneg (c0 f)]
  have hall0 : ∀ k : ℕ, dk k * (ck f k ^ 2 + sk f k ^ 2) = 0 := by
    intro k
    have hge := hsum.le_tsum k (fun j _ => mul_nonneg (dk_pos j).le (by positivity))
    have hnn : 0 ≤ dk k * (ck f k ^ 2 + sk f k ^ 2) := mul_nonneg (dk_pos k).le (by positivity)
    linarith
  have hck0 : ∀ k : ℕ, ck f k = 0 := fun k => by
    have hk := hall0 k
    have hsum0 : ck f k ^ 2 + sk f k ^ 2 = 0 := (mul_eq_zero.mp hk).resolve_left (dk_pos k).ne'
    nlinarith [sq_nonneg (ck f k), sq_nonneg (sk f k)]
  have hsk0 : ∀ k : ℕ, sk f k = 0 := fun k => by
    have hk := hall0 k
    have hsum0 : ck f k ^ 2 + sk f k ^ 2 = 0 := (mul_eq_zero.mp hk).resolve_left (dk_pos k).ne'
    nlinarith [sq_nonneg (ck f k), sq_nonneg (sk f k)]
  obtain ⟨x, hx, hfx⟩ := hne
  exact hfx (eq_zero_of_fourier_eq_zero hf hc0 hck0 hsk0 x hx)

private lemma cauchy_schwarz_Icc {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (-1 : ℝ)..1, f x * g x) ^ 2 ≤
      (∫ x in (-1 : ℝ)..1, f x ^ 2) * (∫ x in (-1 : ℝ)..1, g x ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x in (-1 : ℝ)..1, f x ^ 2) +
      2 * t * (∫ x in (-1 : ℝ)..1, f x * g x) + (∫ x in (-1 : ℝ)..1, g x ^ 2) := by
    intro t
    have h1 : 0 ≤ ∫ x in (-1 : ℝ)..1, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun x _ => sq_nonneg _)
    have h2 : ∫ x in (-1 : ℝ)..1, (t * f x + g x) ^ 2 =
        t ^ 2 * (∫ x in (-1 : ℝ)..1, f x ^ 2) +
        2 * t * (∫ x in (-1 : ℝ)..1, f x * g x) + (∫ x in (-1 : ℝ)..1, g x ^ 2) := by
      have hexp : ∀ x : ℝ, (t * f x + g x) ^ 2 =
          t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := fun x => by ring
      simp_rw [hexp]
      rw [int_add (f := fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) (g := fun x => g x ^ 2)
          ((continuous_const.mul (hf.pow 2)).add (continuous_const.mul (hf.mul hg)))
          (hg.pow 2),
        int_add (f := fun x => t ^ 2 * f x ^ 2) (g := fun x => 2 * t * (f x * g x))
          (continuous_const.mul (hf.pow 2)) (continuous_const.mul (hf.mul hg)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  by_cases hA : ∫ x in (-1 : ℝ)..1, f x ^ 2 = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * (∫ x in (-1 : ℝ)..1, f x * g x) +
        (∫ x in (-1 : ℝ)..1, g x ^ 2) := fun t => by
      have := hquad t; rw [hA] at this; linarith
    have hB : ∫ x in (-1 : ℝ)..1, f x * g x = 0 := by
      by_contra hB
      have := hlin (-(∫ x in (-1 : ℝ)..1, g x ^ 2) / (2 * ∫ x in (-1 : ℝ)..1, f x * g x) -
        (if 0 < ∫ x in (-1 : ℝ)..1, f x * g x then 1 else -1))
      split_ifs at this with hpos
      · have hne : (2 * ∫ x in (-1 : ℝ)..1, f x * g x) ≠ 0 := by linarith
        have heq : 2 * (-(∫ x in (-1 : ℝ)..1, g x ^ 2) / (2 * ∫ x in (-1 : ℝ)..1, f x * g x) - 1) *
            (∫ x in (-1 : ℝ)..1, f x * g x) + ∫ x in (-1 : ℝ)..1, g x ^ 2 =
            -2 * ∫ x in (-1 : ℝ)..1, f x * g x := by field_simp [hne]; ring
        linarith
      · have hneg : ∫ x in (-1 : ℝ)..1, f x * g x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hB
        have hne : (2 * ∫ x in (-1 : ℝ)..1, f x * g x) ≠ 0 := by linarith
        have heq : 2 * (-(∫ x in (-1 : ℝ)..1, g x ^ 2) / (2 * ∫ x in (-1 : ℝ)..1, f x * g x) - -1) *
            (∫ x in (-1 : ℝ)..1, f x * g x) + ∫ x in (-1 : ℝ)..1, g x ^ 2 =
            2 * ∫ x in (-1 : ℝ)..1, f x * g x := by field_simp [hne]; ring
        linarith
    rw [hA, hB]; norm_num
  · have hA_pos : 0 < ∫ x in (-1 : ℝ)..1, f x ^ 2 :=
      lt_of_le_of_ne (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _))
        (Ne.symm hA)
    have h := hquad (-(∫ x in (-1 : ℝ)..1, f x * g x) / (∫ x in (-1 : ℝ)..1, f x ^ 2))
    have hmul := mul_nonneg h hA_pos.le
    have hsimp : ((-(∫ x in (-1 : ℝ)..1, f x * g x) / (∫ x in (-1 : ℝ)..1, f x ^ 2)) ^ 2 *
          (∫ x in (-1 : ℝ)..1, f x ^ 2) +
        2 * (-(∫ x in (-1 : ℝ)..1, f x * g x) / (∫ x in (-1 : ℝ)..1, f x ^ 2)) *
          (∫ x in (-1 : ℝ)..1, f x * g x) +
        (∫ x in (-1 : ℝ)..1, g x ^ 2)) * (∫ x in (-1 : ℝ)..1, f x ^ 2) =
        (∫ x in (-1 : ℝ)..1, f x ^ 2) * (∫ x in (-1 : ℝ)..1, g x ^ 2) -
        (∫ x in (-1 : ℝ)..1, f x * g x) ^ 2 := by
      field_simp [hA]
      ring
    linarith

private lemma no_odd_eigenvalue_gt_one {μ : ℝ} {g : ℝ → ℝ}
    (hg : IsEigenfunction K μ g) (hodd : IsOddOn g) : μ < 1 := by
  rcases hg with ⟨hg_cont, hne, heig⟩
  have hc0 : c0 g = 0 := by
    unfold c0
    rw [integral_odd_eq_zero hodd, mul_zero]
  have hgu : ∫ y in (-1 : ℝ)..1, u y * g y = 0 := by
    apply integral_odd_eq_zero
    intro x hx
    dsimp only
    unfold u
    rw [mul_neg, Real.cos_neg, hodd x hx]
    ring
  have hinner : ∫ x in (-1 : ℝ)..1, g x * integralOp K g x =
      μ * ∫ x in (-1 : ℝ)..1, g x ^ 2 := by
    have hcongr : ∫ x in (-1 : ℝ)..1, g x * integralOp K g x =
        ∫ x in (-1 : ℝ)..1, μ * g x ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      rw [heig x hx]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [inner_integralOp_K_eq hg_cont, hc0, hgu] at hinner
  have hcs : (∫ y in (-1 : ℝ)..1, v y * g y) ^ 2 ≤
      (1 - 2 / (5 * Real.pi)) * (∫ x in (-1 : ℝ)..1, g x ^ 2) := by
    have h := cauchy_schwarz_Icc continuous_v hg_cont
    rw [integral_v_sq] at h
    exact h
  have hP := parseval_real hg_cont
  rw [hc0] at hP
  have htail_le : ∑' k : ℕ, dk k * (ck g k ^ 2 + sk g k ^ 2) ≤
      (1 / 40 : ℝ) * (∫ x in (-1 : ℝ)..1, g x ^ 2) := by
    have hsum1 : Summable (fun k : ℕ => dk k * (ck g k ^ 2 + sk g k ^ 2)) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (dk_pos k).le (by positivity))
        (fun k => mul_le_mul_of_nonneg_right (dk_le k) (by positivity))
        (hP.summable.mul_left (1 / 40 : ℝ))
    calc ∑' k : ℕ, dk k * (ck g k ^ 2 + sk g k ^ 2)
        ≤ ∑' k : ℕ, (1 / 40 : ℝ) * (ck g k ^ 2 + sk g k ^ 2) :=
          Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right (dk_le k) (by positivity))
            hsum1 (hP.summable.mul_left _)
      _ = (1 / 40 : ℝ) * ∑' k : ℕ, (ck g k ^ 2 + sk g k ^ 2) := tsum_mul_left
      _ = (1 / 40 : ℝ) * (∫ x in (-1 : ℝ)..1, g x ^ 2) := by rw [hP.tsum_eq]; ring
  have hg2_pos : 0 < ∫ x in (-1 : ℝ)..1, g x ^ 2 := integral_sq_pos_of_nonzero hg_cont hne
  have hbound : μ * (∫ x in (-1 : ℝ)..1, g x ^ 2) ≤
      (1 - 2 / (5 * Real.pi) + 1 / 40) * (∫ x in (-1 : ℝ)..1, g x ^ 2) := by
    linarith
  have hmu_le : μ ≤ 1 - 2 / (5 * Real.pi) + 1 / 40 :=
    le_of_mul_le_mul_right hbound hg2_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hgap : (1 / 40 : ℝ) < 2 / (5 * Real.pi) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

private lemma integralOp_K_neg {f : ℝ → ℝ} (x : ℝ) :
    integralOp K (fun y => f (-y)) x = integralOp K f (-x) := by
  unfold integralOp
  have h := intervalIntegral.integral_comp_neg (fun y => K (x + y) * f y) (a := (-1 : ℝ)) (b := 1)
  have hcongr1 : ∀ y : ℝ, K (x - y) * f (-y) = K (x + (-y)) * f (-y) := fun y => by ring_nf
  have hcongr2 : ∀ y : ℝ, K (x + y) * f y = K (-x - y) * f y := fun y => by
    have : K (-x - y) = K (-(x + y)) := by ring_nf
    rw [this, K_even]
  simp_rw [hcongr1]
  simpa [hcongr2] using h

private lemma eigenfunction_even_of_gt_one {μ : ℝ} {f : ℝ → ℝ}
    (hf : IsEigenfunction K μ f) (hμ : 1 < μ) : IsEvenOn f := by
  rcases hf with ⟨hf_cont, _, heig⟩
  let g : ℝ → ℝ := fun x => f x - f (-x)
  have hg_cont : Continuous g := hf_cont.sub (hf_cont.comp continuous_neg)
  have hg_odd : IsOddOn g := fun x _ => by simp [g]
  have hg_eig : ∀ x ∈ Set.Icc (-1 : ℝ) 1, integralOp K g x = μ * g x := by
    intro x hx
    unfold integralOp g
    simp_rw [mul_sub]
    rw [int_sub (f := fun y => K (x - y) * f y) (g := fun y => K (x - y) * f (-y))
      ((continuous_K.comp (continuous_const.sub continuous_id)).mul hf_cont)
      ((continuous_K.comp (continuous_const.sub continuous_id)).mul
        (hf_cont.comp continuous_neg))]
    change integralOp K f x - integralOp K (fun y => f (-y)) x = μ * f x - μ * f (-x)
    rw [integralOp_K_neg, heig x hx, heig (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  by_contra hnot
  unfold IsEvenOn at hnot
  push Not at hnot
  obtain ⟨x₀, hx₀, hne⟩ := hnot
  have hg_ne : ∃ x ∈ Set.Icc (-1 : ℝ) 1, g x ≠ 0 :=
    ⟨x₀, hx₀, sub_ne_zero.mpr (Ne.symm hne)⟩
  have hlt := no_odd_eigenvalue_gt_one ⟨hg_cont, hg_ne, hg_eig⟩ hg_odd
  linarith

private noncomputable def secular (μ : ℝ) : ℝ :=
  c0 u ^ 2 / (μ - 4) + ∑' k : ℕ, ck u k ^ 2 / (μ - dk k)

private lemma summable_ck_u_sq : Summable (fun k : ℕ => ck u k ^ 2) := by
  have hP := parseval_real continuous_u
  exact hP.summable.congr (fun k => by simp [sk_u_eq])

private lemma tsum_ck_u_sq : ∑' k : ℕ, ck u k ^ 2 = (1 + 2 / (5 * Real.pi)) - c0 u ^ 2 := by
  have hP := parseval_real continuous_u
  rw [integral_u_sq] at hP
  have h : (fun k : ℕ => ck u k ^ 2 + sk u k ^ 2) = (fun k : ℕ => ck u k ^ 2) := by
    ext k; simp [sk_u_eq]
  rw [h] at hP
  exact hP.tsum_eq

private lemma summable_secular_tail {μ : ℝ} (hμ : 1 / 2 ≤ μ) :
    Summable (fun k : ℕ => ck u k ^ 2 / (μ - dk k)) := by
  refine Summable.of_nonneg_of_le
    (fun k => div_nonneg (sq_nonneg _) (by linarith [dk_le k]))
    (fun k => ?_)
    (summable_ck_u_sq.mul_left 4)
  have hden : 1 / 4 ≤ μ - dk k := by linarith [dk_le k]
  rw [div_le_iff₀ (by linarith : 0 < μ - dk k)]
  nlinarith [sq_nonneg (ck u k)]

private lemma even_eigenfunction_fourier {μ : ℝ} {f : ℝ → ℝ}
    (hf : IsEigenfunction K μ f) (hμ : 1 < μ) :
    μ ≠ 4 ∧ (∫ y in (-1 : ℝ)..1, u y * f y) ≠ 0 ∧
      c0 f = (∫ y in (-1 : ℝ)..1, u y * f y) * c0 u / (μ - 4) ∧
      (∀ k : ℕ, ck f k = (∫ y in (-1 : ℝ)..1, u y * f y) * ck u k / (μ - dk k)) ∧
      (∀ k : ℕ, sk f k = 0) := by
  have heven := eigenfunction_even_of_gt_one hf hμ
  rcases hf with ⟨hf_cont, hne, heig⟩
  obtain ⟨M, hM0, hM⟩ := continuous_bound_Icc hf_cont
  have hsk : ∀ k : ℕ, sk f k = 0 := fun k => by
    unfold sk
    apply integral_odd_eq_zero
    intro x hx
    dsimp only
    unfold sn
    rw [heven x hx, mul_neg, Real.sin_neg]
    ring
  have hfv : ∫ y in (-1 : ℝ)..1, v y * f y = 0 := by
    apply integral_odd_eq_zero
    intro x hx
    dsimp only
    unfold v
    rw [heven x hx, mul_neg, Real.sin_neg]
    ring
  have htail_cont : Continuous (fun x => ∑' k : ℕ, dk k * (ck f k * cs k x)) := by
    refine continuous_tsum (f := fun k x => dk k * (ck f k * cs k x))
      (fun k => continuous_const.mul (continuous_const.mul (continuous_cs k)))
      (summable_dk.mul_right (2 * M)) ?_
    intro k x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (dk_pos k)]
    have h1 : |ck f k| * |cs k x| ≤ (2 * M) * 1 :=
      mul_le_mul (ck_abs_le hf_cont hM k) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    have h2 : dk k * (|ck f k| * |cs k x|) ≤ dk k * ((2 * M) * 1) :=
      mul_le_mul_of_nonneg_left h1 (dk_pos k).le
    linarith
  have hop_eq : ∀ x : ℝ, integralOp K f x =
      2 * Real.sqrt 2 * c0 f +
      (∫ y in (-1 : ℝ)..1, u y * f y) * u x +
      ∑' k : ℕ, dk k * (ck f k * cs k x) := fun x => by
    rw [integralOp_K_eq hf_cont x, hfv]
    simp_rw [hsk]
    simp
  have hc0_rel : μ * c0 f = 4 * c0 f + (∫ y in (-1 : ℝ)..1, u y * f y) * c0 u := by
    have hLHS : c0 (integralOp K f) = μ * c0 f := by
      unfold c0
      have : ∫ x in (-1 : ℝ)..1, integralOp K f x = ∫ x in (-1 : ℝ)..1, μ * f x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        exact heig x hx
      rw [this, intervalIntegral.integral_const_mul]
      ring
    rw [← hLHS]
    unfold c0
    simp_rw [hop_eq]
    rw [int_add
      (f := fun x => 2 * Real.sqrt 2 * c0 f + (∫ y in (-1 : ℝ)..1, u y * f y) * u x)
      (g := fun x => ∑' k : ℕ, dk k * (ck f k * cs k x))
      (continuous_const.add (continuous_const.mul continuous_u)) htail_cont,
      int_add (f := fun _ => 2 * Real.sqrt 2 * c0 f)
        (g := fun x => (∫ y in (-1 : ℝ)..1, u y * f y) * u x)
        continuous_const (continuous_const.mul continuous_u)]
    have htail0 : ∫ x in (-1 : ℝ)..1, ∑' k : ℕ, dk k * (ck f k * cs k x) = 0 := by
      rw [← tsum_intervalIntegral_of_bound (g := fun k x => dk k * (ck f k * cs k x))
        (fun k => continuous_const.mul (continuous_const.mul (continuous_cs k)))
        (fun k x _ => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (dk_pos k)]
          have h1 : |ck f k| * |cs k x| ≤ (2 * M) * 1 :=
            mul_le_mul (ck_abs_le hf_cont hM k) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          have h2 : dk k * (|ck f k| * |cs k x|) ≤ dk k * ((2 * M) * 1) :=
            mul_le_mul_of_nonneg_left h1 (dk_pos k).le
          linarith)
        (summable_dk.mul_right (2 * M))]
      have hterm0 : ∀ k : ℕ, ∫ x in (-1 : ℝ)..1, dk k * (ck f k * cs k x) = 0 := fun k => by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_cs, mul_zero, mul_zero]
      simp_rw [hterm0, tsum_zero]
    rw [htail0, add_zero, intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h2 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
    rw [h2]
    unfold c0
    field_simp
    nlinarith
  have hck_rel : ∀ j : ℕ,
      μ * ck f j = (∫ y in (-1 : ℝ)..1, u y * f y) * ck u j + dk j * ck f j := by
    intro j
    have hLHS : ck (integralOp K f) j = μ * ck f j := by
      unfold ck
      have : ∫ x in (-1 : ℝ)..1, integralOp K f x * cs j x =
          ∫ x in (-1 : ℝ)..1, μ * (f x * cs j x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        rw [heig x hx]
        ring
      rw [this, intervalIntegral.integral_const_mul]
    rw [← hLHS]
    unfold ck
    simp_rw [hop_eq, add_mul]
    rw [int_add
      (f := fun x => 2 * Real.sqrt 2 * c0 f * cs j x + (∫ y in (-1 : ℝ)..1, u y * f y) * u x * cs j x)
      (g := fun x => (∑' k : ℕ, dk k * (ck f k * cs k x)) * cs j x)
      ((continuous_const.mul (continuous_cs j)).add
        ((continuous_const.mul continuous_u).mul (continuous_cs j)))
      (htail_cont.mul (continuous_cs j))]
    rw [int_add (f := fun x => 2 * Real.sqrt 2 * c0 f * cs j x)
      (g := fun x => (∫ y in (-1 : ℝ)..1, u y * f y) * u x * cs j x)
      (continuous_const.mul (continuous_cs j))
      ((continuous_const.mul continuous_u).mul (continuous_cs j))]
    rw [intervalIntegral.integral_const_mul, integral_cs, mul_zero, zero_add]
    have hmid : ∫ x in (-1 : ℝ)..1, (∫ y in (-1 : ℝ)..1, u y * f y) * u x * cs j x =
        (∫ y in (-1 : ℝ)..1, u y * f y) * ck u j := by
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul]
      rfl
    rw [hmid]
    congr 1
    have hmul_sum : ∀ x : ℝ, (∑' k : ℕ, dk k * (ck f k * cs k x)) * cs j x =
        ∑' k : ℕ, dk k * (ck f k * (cs k x * cs j x)) := fun x => by
      rw [← tsum_mul_right]
      congr 1; ext k; ring
    simp_rw [hmul_sum]
    rw [← tsum_intervalIntegral_of_bound (g := fun k x => dk k * (ck f k * (cs k x * cs j x)))
      (fun k => continuous_const.mul (continuous_const.mul ((continuous_cs k).mul (continuous_cs j))))
      (fun k x _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (dk_pos k)]
        have hcs1 : |cs k x| * |cs j x| ≤ 1 * 1 :=
          mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
        have h1 : |ck f k| * (|cs k x| * |cs j x|) ≤ (2 * M) * (1 * 1) :=
          mul_le_mul (ck_abs_le hf_cont hM k) hcs1 (by positivity) (by positivity)
        have h2 : dk k * (|ck f k| * (|cs k x| * |cs j x|)) ≤ dk k * ((2 * M) * (1 * 1)) :=
          mul_le_mul_of_nonneg_left h1 (dk_pos k).le
        linarith)
      (summable_dk.mul_right (2 * M))]
    have hterm : ∀ k : ℕ, ∫ x in (-1 : ℝ)..1, dk k * (ck f k * (cs k x * cs j x)) =
        if k = j then dk j * ck f j else 0 := fun k => by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cs_mul_cs]
      split_ifs with hkj
      · subst hkj; ring
      · ring
    simp_rw [hterm]
    exact tsum_ite_eq j (fun _ => dk j * ck f j)
  have huf_ne : (∫ y in (-1 : ℝ)..1, u y * f y) ≠ 0 := by
    intro h0
    have hck0 : ∀ j : ℕ, ck f j = 0 := fun j => by
      have hj := hck_rel j
      rw [h0, zero_mul, zero_add] at hj
      have hne_d : μ - dk j ≠ 0 := by linarith [dk_le j]
      have : (μ - dk j) * ck f j = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne_d
    have hc0_eq0 : c0 f = 0 := by
      have hpol := parseval_inner continuous_u hf_cont
      have hzero : (fun k : ℕ => ck u k * ck f k + sk u k * sk f k) = 0 := by
        ext k; simp [hck0 k, hsk k]
      rw [hzero] at hpol
      have hsum0 : (∫ x in (-1 : ℝ)..1, u x * f x) - c0 u * c0 f = 0 := hpol.unique hasSum_zero
      rw [h0] at hsum0
      have : c0 u * c0 f = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left c0_u_ne_zero
    obtain ⟨x, hx, hfx⟩ := hne
    exact hfx (eq_zero_of_fourier_eq_zero hf_cont hc0_eq0 hck0 hsk x hx)
  have hμ4 : μ ≠ 4 := by
    intro h4
    rw [h4] at hc0_rel
    have : (∫ y in (-1 : ℝ)..1, u y * f y) * c0 u = 0 := by linarith
    exact (mul_ne_zero huf_ne c0_u_ne_zero) this
  refine ⟨hμ4, huf_ne, ?_, ?_, hsk⟩
  · have hne4 : μ - 4 ≠ 0 := sub_ne_zero.mpr hμ4
    rw [eq_div_iff hne4]
    linarith
  · intro k
    have hne_d : μ - dk k ≠ 0 := by linarith [dk_le k]
    rw [eq_div_iff hne_d]
    linarith [hck_rel k]

private lemma secular_eq_one_of_eigenvalue {μ : ℝ} (hμ : 1 < μ) (heig : IsEigenvalue K μ) :
    μ ≠ 4 ∧ secular μ = 1 := by
  obtain ⟨f, hf⟩ := heig
  obtain ⟨hμ4, huf_ne, hc0_eq, hck_eq, hsk_eq⟩ := even_eigenfunction_fourier hf hμ
  have hpol := parseval_inner continuous_u hf.1
  have htsum := hpol.tsum_eq
  have hterm : ∀ k : ℕ, ck u k * ck f k + sk u k * sk f k =
      (∫ y in (-1 : ℝ)..1, u y * f y) * (ck u k ^ 2 / (μ - dk k)) := fun k => by
    rw [hck_eq k, hsk_eq k]
    ring
  simp_rw [hterm] at htsum
  rw [tsum_mul_left] at htsum
  have hsec : (∫ y in (-1 : ℝ)..1, u y * f y) * secular μ = ∫ y in (-1 : ℝ)..1, u y * f y := by
    unfold secular
    rw [mul_add, htsum, hc0_eq]
    ring
  exact ⟨hμ4, mul_left_cancel₀ huf_ne (by linarith)⟩

private lemma simple_of_eigenvalue_gt_one {μ : ℝ} (hμ : 1 < μ) (heig : IsEigenvalue K μ) :
    IsSimpleEigenvalue K μ := by
  refine ⟨heig, fun f g hf hg => ?_⟩
  obtain ⟨_, huf_ne, hc0_f, hck_f, hsk_f⟩ := even_eigenfunction_fourier hf hμ
  obtain ⟨_, _, hc0_g, hck_g, hsk_g⟩ := even_eigenfunction_fourier hg hμ
  let c : ℝ := (∫ y in (-1 : ℝ)..1, u y * g y) / (∫ y in (-1 : ℝ)..1, u y * f y)
  refine ⟨c, fun x hx => ?_⟩
  let h : ℝ → ℝ := fun t => g t - c * f t
  have hh_cont : Continuous h := hg.1.sub (continuous_const.mul hf.1)
  have hc0_h : c0 h = 0 := by
    unfold c0 h
    rw [int_sub (f := g) (g := fun t => c * f t) hg.1 (continuous_const.mul hf.1),
      intervalIntegral.integral_const_mul]
    have hrew : 1 / Real.sqrt 2 * ((∫ x in (-1 : ℝ)..1, g x) - c * ∫ x in (-1 : ℝ)..1, f x) =
        c0 g - c * c0 f := by unfold c0; ring
    have heq : c0 g = c * c0 f := by
      rw [hc0_g, hc0_f]
      dsimp only [c]
      field_simp [huf_ne]
    linarith
  have hck_h : ∀ k : ℕ, ck h k = 0 := fun k => by
    unfold ck h
    simp_rw [sub_mul, mul_assoc]
    rw [int_sub (f := fun x => g x * cs k x) (g := fun x => c * (f x * cs k x))
      (hg.1.mul (continuous_cs k)) (continuous_const.mul (hf.1.mul (continuous_cs k))),
      intervalIntegral.integral_const_mul]
    have heq : ck g k = c * ck f k := by
      rw [hck_g k, hck_f k]
      dsimp only [c]
      field_simp [huf_ne]
    exact sub_eq_zero.mpr heq
  have hsk_h : ∀ k : ℕ, sk h k = 0 := fun k => by
    unfold sk h
    simp_rw [sub_mul, mul_assoc]
    rw [int_sub (f := fun x => g x * sn k x) (g := fun x => c * (f x * sn k x))
      (hg.1.mul (continuous_sn k)) (continuous_const.mul (hf.1.mul (continuous_sn k))),
      intervalIntegral.integral_const_mul]
    rw [show (∫ x in (-1 : ℝ)..1, g x * sn k x) = sk g k from rfl,
      show (∫ x in (-1 : ℝ)..1, f x * sn k x) = sk f k from rfl, hsk_g k, hsk_f k]
    ring
  have hx0 := eq_zero_of_fourier_eq_zero hh_cont hc0_h hck_h hsk_h x hx
  exact sub_eq_zero.mp hx0

private noncomputable def eigFn (μ : ℝ) (x : ℝ) : ℝ :=
  (c0 u / (μ - 4)) / Real.sqrt 2 + ∑' k : ℕ, (ck u k / (μ - dk k)) * cs k x

private lemma eigFn_isEigenfunction {μ : ℝ} (hμ : 1 < μ) (hμ4 : μ ≠ 4) (hsec : secular μ = 1) :
    IsEigenfunction K μ (eigFn μ) ∧ IsEvenOn (eigFn μ) := by
  have hsum_coeff : Summable (fun k : ℕ => |ck u k / (μ - dk k)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
      (summable_abs_ck_u.mul_left 2)
    rw [abs_div, abs_of_pos (by linarith [dk_le k] : 0 < μ - dk k)]
    rw [div_le_iff₀ (by linarith [dk_le k] : 0 < μ - dk k)]
    nlinarith [abs_nonneg (ck u k), dk_le k]
  have htsum_cont : Continuous (fun x => ∑' k : ℕ, (ck u k / (μ - dk k)) * cs k x) := by
    refine continuous_tsum (f := fun k x => (ck u k / (μ - dk k)) * cs k x)
      (fun k => continuous_const.mul (continuous_cs k)) hsum_coeff ?_
    intro k x
    rw [Real.norm_eq_abs, abs_mul]
    calc |ck u k / (μ - dk k)| * |cs k x| ≤ |ck u k / (μ - dk k)| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |ck u k / (μ - dk k)| := mul_one _
  have hf_cont : Continuous (eigFn μ) := continuous_const.add htsum_cont
  have hf_even : IsEvenOn (eigFn μ) := by
    intro x _
    unfold eigFn
    have hcs_even : ∀ k : ℕ, cs k (-x) = cs k x := fun k => by
      unfold cs; simp [mul_neg, Real.cos_neg]
    simp_rw [hcs_even]
  have hc0_f : c0 (eigFn μ) = c0 u / (μ - 4) := by
    change (1 / Real.sqrt 2) * ∫ x in (-1 : ℝ)..1,
      ((c0 u / (μ - 4)) / Real.sqrt 2 + ∑' k : ℕ, (ck u k / (μ - dk k)) * cs k x) = c0 u / (μ - 4)
    rw [int_add continuous_const htsum_cont]
    have htail0 : ∫ x in (-1 : ℝ)..1, ∑' k : ℕ, (ck u k / (μ - dk k)) * cs k x = 0 := by
      rw [← tsum_intervalIntegral_of_bound (g := fun k x => (ck u k / (μ - dk k)) * cs k x)
        (fun k => continuous_const.mul (continuous_cs k))
        (fun k x _ => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |ck u k / (μ - dk k)| * |cs k x| ≤ |ck u k / (μ - dk k)| * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
            _ = |ck u k / (μ - dk k)| := mul_one _)
        hsum_coeff]
      have h0 : ∀ k : ℕ, ∫ x in (-1 : ℝ)..1, (ck u k / (μ - dk k)) * cs k x = 0 := fun k => by
        rw [intervalIntegral.integral_const_mul, integral_cs, mul_zero]
      simp_rw [h0, tsum_zero]
    rw [htail0, add_zero, intervalIntegral.integral_const, smul_eq_mul]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h2 : (1 : ℝ) - (-1 : ℝ) = 2 := by norm_num
    rw [h2]
    field_simp
    rw [hsq]
  have hck_f : ∀ j : ℕ, ck (eigFn μ) j = ck u j / (μ - dk j) := fun j => by
    unfold ck eigFn
    simp_rw [add_mul]
    rw [int_add (f := fun x => c0 u / (μ - 4) / Real.sqrt 2 * cs j x)
      (g := fun x => (∑' k : ℕ, (ck u k / (μ - dk k)) * cs k x) * cs j x)
      (continuous_const.mul (continuous_cs j)) (htsum_cont.mul (continuous_cs j))]
    rw [intervalIntegral.integral_const_mul, integral_cs, mul_zero, zero_add]
    have hmul : ∀ x : ℝ, (∑' k : ℕ, (ck u k / (μ - dk k)) * cs k x) * cs j x =
        ∑' k : ℕ, (ck u k / (μ - dk k)) * (cs k x * cs j x) := fun x => by
      rw [← tsum_mul_right]
      congr 1; ext k; ring
    simp_rw [hmul]
    rw [← tsum_intervalIntegral_of_bound (g := fun k x => (ck u k / (μ - dk k)) * (cs k x * cs j x))
      (fun k => continuous_const.mul ((continuous_cs k).mul (continuous_cs j)))
      (fun k x _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |ck u k / (μ - dk k)| * (|cs k x| * |cs j x|) ≤ |ck u k / (μ - dk k)| * (1 * 1) := by
              gcongr
              · exact Real.abs_cos_le_one _
              · exact Real.abs_cos_le_one _
          _ = |ck u k / (μ - dk k)| := by ring)
      hsum_coeff]
    have hterm : ∀ k : ℕ, ∫ x in (-1 : ℝ)..1, (ck u k / (μ - dk k)) * (cs k x * cs j x) =
        if k = j then ck u j / (μ - dk j) else 0 := fun k => by
      rw [intervalIntegral.integral_const_mul, integral_cs_mul_cs]
      split_ifs with hkj
      · subst hkj; ring
      · ring
    simp_rw [hterm]
    exact tsum_ite_eq j (fun _ => ck u j / (μ - dk j))
  have hsk_f : ∀ j : ℕ, sk (eigFn μ) j = 0 := fun j => by
    unfold sk
    apply integral_odd_eq_zero
    intro x hx
    dsimp only
    unfold sn
    rw [hf_even x hx, mul_neg, Real.sin_neg]
    ring
  have hfv : ∫ y in (-1 : ℝ)..1, v y * eigFn μ y = 0 := by
    apply integral_odd_eq_zero
    intro x hx
    dsimp only
    unfold v
    rw [hf_even x hx, mul_neg, Real.sin_neg]
    ring
  have hfu : ∫ y in (-1 : ℝ)..1, u y * eigFn μ y = 1 := by
    have hpol := parseval_inner continuous_u hf_cont
    have htsum := hpol.tsum_eq
    have hterm : ∀ k : ℕ, ck u k * ck (eigFn μ) k + sk u k * sk (eigFn μ) k =
        ck u k ^ 2 / (μ - dk k) := fun k => by
      rw [hck_f k, hsk_f k]
      ring
    simp_rw [hterm] at htsum
    have h0 : c0 u * c0 (eigFn μ) = c0 u ^ 2 / (μ - 4) := by
      rw [hc0_f]; ring
    unfold secular at hsec
    linarith
  have hne : ∃ x ∈ Set.Icc (-1 : ℝ) 1, eigFn μ x ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : c0 (eigFn μ) = 0 := by
      unfold c0
      have : ∫ x in (-1 : ℝ)..1, eigFn μ x = 0 := by
        rw [← intervalIntegral.integral_zero (a := (-1 : ℝ)) (b := 1)]
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        exact hall x hx
      rw [this, mul_zero]
    rw [hc0_f] at h0
    exact div_ne_zero c0_u_ne_zero (sub_ne_zero.mpr hμ4) h0
  refine ⟨⟨hf_cont, hne, ?_⟩, hf_even⟩
  intro x hx
  rw [integralOp_K_eq hf_cont x, hfu, hfv, hc0_f]
  simp_rw [hck_f, hsk_f]
  rw [u_fourier_eq x hx]
  have hsum1 : Summable (fun k : ℕ => ck u k * cs k x) := by
    refine Summable.of_norm_bounded summable_abs_ck_u (fun k => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |ck u k| * |cs k x| ≤ |ck u k| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |ck u k| := mul_one _
  have hsum2 : Summable (fun k : ℕ => dk k * (ck u k / (μ - dk k) * cs k x + 0 * sn k x)) := by
    refine Summable.of_norm_bounded (hsum_coeff.mul_left (1 / 40 : ℝ)) (fun k => ?_)
    simp only [zero_mul, add_zero]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (dk_pos k)]
    have h1 : |ck u k / (μ - dk k)| * |cs k x| ≤ |ck u k / (μ - dk k)| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    have h2 : dk k * (|ck u k / (μ - dk k)| * |cs k x|) ≤ (1 / 40 : ℝ) * (|ck u k / (μ - dk k)| * 1) :=
      mul_le_mul (dk_le k) h1 (by positivity) (by norm_num)
    linarith
  have hadd_tsum : (∑' k : ℕ, ck u k * cs k x) +
      (∑' k : ℕ, dk k * (ck u k / (μ - dk k) * cs k x + 0 * sn k x)) =
      ∑' k : ℕ, μ * ((ck u k / (μ - dk k)) * cs k x) := by
    rw [← hsum1.tsum_add hsum2]
    congr 1
    ext k
    have hne_d : μ - dk k ≠ 0 := by linarith [dk_le k]
    field_simp [hne_d]
    ring
  have hconst : 2 * Real.sqrt 2 * (c0 u / (μ - 4)) + c0 u / Real.sqrt 2 =
      μ * ((c0 u / (μ - 4)) / Real.sqrt 2) := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq0 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hne4 : μ - 4 ≠ 0 := sub_ne_zero.mpr hμ4
    have hlhs : (2 * Real.sqrt 2 * (c0 u / (μ - 4)) + c0 u / Real.sqrt 2) * (Real.sqrt 2 * (μ - 4)) =
        μ * c0 u := by
      have h1 : 2 * Real.sqrt 2 * (c0 u / (μ - 4)) * (Real.sqrt 2 * (μ - 4)) =
          2 * (Real.sqrt 2 * Real.sqrt 2) * (c0 u / (μ - 4) * (μ - 4)) := by ring
      have h2 : c0 u / Real.sqrt 2 * (Real.sqrt 2 * (μ - 4)) =
          (c0 u / Real.sqrt 2 * Real.sqrt 2) * (μ - 4) := by ring
      rw [add_mul, h1, h2, hsq, div_mul_cancel₀ _ hne4, div_mul_cancel₀ _ hsq0]
      ring
    have hrhs : μ * ((c0 u / (μ - 4)) / Real.sqrt 2) * (Real.sqrt 2 * (μ - 4)) = μ * c0 u := by
      field_simp [hne4, hsq0]
    exact mul_right_cancel₀ (mul_ne_zero hsq0 hne4) (hlhs.trans hrhs.symm)
  have hrhs_eq : μ * eigFn μ x =
      μ * ((c0 u / (μ - 4)) / Real.sqrt 2) + ∑' k : ℕ, μ * ((ck u k / (μ - dk k)) * cs k x) := by
    unfold eigFn
    rw [mul_add, ← tsum_mul_left]
  rw [hrhs_eq]
  simp only [one_mul, zero_mul, add_zero] at hadd_tsum ⊢
  linarith

private lemma secular_strictAnti_on_Ioi_four {a b : ℝ} (ha : 4 < a) (hab : a < b) :
    secular b < secular a := by
  unfold secular
  have h0 : c0 u ^ 2 / (b - 4) < c0 u ^ 2 / (a - 4) := by
    apply div_lt_div_of_pos_left (sq_pos_of_ne_zero c0_u_ne_zero) (by linarith) (by linarith)
  have htail : ∑' k : ℕ, ck u k ^ 2 / (b - dk k) ≤ ∑' k : ℕ, ck u k ^ 2 / (a - dk k) := by
    apply Summable.tsum_le_tsum (fun k => ?_)
      (summable_secular_tail (by linarith)) (summable_secular_tail (by linarith))
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [dk_le k]) (by linarith)
  linarith

private lemma secular_strictAnti_on_Ioo {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) (hb : b < 4) :
    secular b < secular a := by
  unfold secular
  have h0 : c0 u ^ 2 / (b - 4) < c0 u ^ 2 / (a - 4) := by
    have hpos : c0 u ^ 2 / (4 - a) < c0 u ^ 2 / (4 - b) :=
      div_lt_div_of_pos_left (sq_pos_of_ne_zero c0_u_ne_zero) (by linarith) (by linarith)
    have e1 : c0 u ^ 2 / (b - 4) = -(c0 u ^ 2 / (4 - b)) := by rw [← div_neg]; congr 1; ring
    have e2 : c0 u ^ 2 / (a - 4) = -(c0 u ^ 2 / (4 - a)) := by rw [← div_neg]; congr 1; ring
    linarith
  have htail : ∑' k : ℕ, ck u k ^ 2 / (b - dk k) ≤ ∑' k : ℕ, ck u k ^ 2 / (a - dk k) := by
    apply Summable.tsum_le_tsum (fun k => ?_)
      (summable_secular_tail (by linarith)) (summable_secular_tail (by linarith))
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by linarith [dk_le k]) (by linarith)
  linarith

private lemma secular_tail_continuousOn :
    ContinuousOn (fun μ : ℝ => ∑' k : ℕ, ck u k ^ 2 / (μ - dk k)) (Set.Ici 1) := by
  have hcont : Continuous (fun μ : Set.Ici (1 : ℝ) => ∑' k : ℕ, ck u k ^ 2 / ((μ : ℝ) - dk k)) := by
    refine continuous_tsum (f := fun k (μ : Set.Ici (1 : ℝ)) => ck u k ^ 2 / ((μ : ℝ) - dk k))
      (fun k => continuous_const.div (continuous_subtype_val.sub continuous_const)
        (fun μ => by
          have h1 : (1 : ℝ) ≤ (μ : ℝ) := μ.2
          linarith [dk_le k]))
      (summable_ck_u_sq.mul_left 2) ?_
    intro k μ
    have h1 : (1 : ℝ) ≤ (μ : ℝ) := μ.2
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by linarith [dk_le k] : 0 < (μ : ℝ) - dk k)]
    rw [div_le_iff₀ (by linarith [dk_le k] : 0 < (μ : ℝ) - dk k)]
    nlinarith [sq_nonneg (ck u k), dk_le k]
  exact continuousOn_iff_continuous_domRestrict.mpr hcont

private lemma exists_mu1 : ∃ μ₁ : ℝ, 4 < μ₁ ∧ secular μ₁ = 1 := by
  have hab : (4 + 1 / 100 : ℝ) ≤ 10 := by norm_num
  have hcont : ContinuousOn secular (Set.Icc (4 + 1 / 100 : ℝ) 10) := by
    unfold secular
    apply ContinuousOn.add
    · exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        (fun x hx => by linarith [hx.1])
    · exact secular_tail_continuousOn.mono (fun x hx => show (1 : ℝ) ≤ x by linarith [hx.1])
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hfa : 1 < secular (4 + 1 / 100 : ℝ) := by
    unfold secular
    have htail_nn : 0 ≤ ∑' k : ℕ, ck u k ^ 2 / ((4 + 1 / 100 : ℝ) - dk k) :=
      tsum_nonneg (fun k => div_nonneg (sq_nonneg _) (by linarith [dk_le k]))
    have hfirst : 1 < c0 u ^ 2 / ((4 + 1 / 100 : ℝ) - 4) := by
      rw [c0_u_sq]
      have ha4 : (4 + 1 / 100 : ℝ) - 4 = 1 / 100 := by norm_num
      rw [ha4]
      have hpi2 : Real.pi ^ 2 < 16 := by nlinarith
      have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 100)]
      rw [lt_div_iff₀ (by positivity : 0 < 25 * Real.pi ^ 2)]
      nlinarith
    linarith
  have hfb : secular 10 < 1 := by
    unfold secular
    have htail_le : ∑' k : ℕ, ck u k ^ 2 / (10 - dk k) ≤ (1 / 6 : ℝ) * ∑' k : ℕ, ck u k ^ 2 := by
      rw [← tsum_mul_left]
      apply Summable.tsum_le_tsum (fun k => ?_)
        (summable_secular_tail (by norm_num)) (summable_ck_u_sq.mul_left _)
      rw [div_le_iff₀ (by linarith [dk_le k] : 0 < (10 : ℝ) - dk k)]
      nlinarith [sq_nonneg (ck u k), dk_le k]
    have htot : c0 u ^ 2 / (10 - 4) + (1 / 6 : ℝ) * ∑' k : ℕ, ck u k ^ 2 =
        (1 / 6 : ℝ) * (1 + 2 / (5 * Real.pi)) := by
      rw [tsum_ck_u_sq]
      ring
    have hpi_bound : (1 / 6 : ℝ) * (1 + 2 / (5 * Real.pi)) < 1 := by
      have : 2 / (5 * Real.pi) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (secular 10) (secular (4 + 1 / 100 : ℝ)) := ⟨hfb.le, hfa.le⟩
  obtain ⟨μ₁, hμ₁_mem, hμ₁_eq⟩ := intermediate_value_Icc' hab hcont hmem
  exact ⟨μ₁, by linarith [hμ₁_mem.1], hμ₁_eq⟩

private lemma exists_mu2 : ∃ μ₂ : ℝ, 1 < μ₂ ∧ μ₂ < 4 ∧ secular μ₂ = 1 := by
  have hab : (1 : ℝ) ≤ 4 - 1 / 100 := by norm_num
  have hcont : ContinuousOn secular (Set.Icc (1 : ℝ) (4 - 1 / 100)) := by
    unfold secular
    apply ContinuousOn.add
    · exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        (fun x hx => by linarith [hx.2])
    · exact secular_tail_continuousOn.mono (fun x hx => show (1 : ℝ) ≤ x by linarith [hx.1])
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hfa : 1 < secular 1 := by
    unfold secular
    have htail_ge : ∑' k : ℕ, ck u k ^ 2 ≤ ∑' k : ℕ, ck u k ^ 2 / (1 - dk k) := by
      apply Summable.tsum_le_tsum (fun k => ?_)
        summable_ck_u_sq (summable_secular_tail (by norm_num))
      rw [le_div_iff₀ (by linarith [dk_le k] : 0 < (1 : ℝ) - dk k)]
      nlinarith [sq_nonneg (ck u k), dk_pos k]
    rw [tsum_ck_u_sq] at htail_ge
    have hcomb : c0 u ^ 2 / (1 - 4) + ((1 + 2 / (5 * Real.pi)) - c0 u ^ 2) =
        1 + (30 * Real.pi - 64) / (75 * Real.pi ^ 2) := by
      rw [c0_u_sq]
      have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    have hpos : 0 < (30 * Real.pi - 64) / (75 * Real.pi ^ 2) :=
      div_pos (by linarith) (by positivity)
    linarith
  have hfb : secular (4 - 1 / 100 : ℝ) < 1 := by
    unfold secular
    have htail_le : ∑' k : ℕ, ck u k ^ 2 / ((4 - 1 / 100 : ℝ) - dk k) ≤
        (1 / 2 : ℝ) * ∑' k : ℕ, ck u k ^ 2 := by
      rw [← tsum_mul_left]
      apply Summable.tsum_le_tsum (fun k => ?_)
        (summable_secular_tail (by norm_num)) (summable_ck_u_sq.mul_left _)
      rw [div_le_iff₀ (by linarith [dk_le k] : 0 < (4 - 1 / 100 : ℝ) - dk k)]
      nlinarith [sq_nonneg (ck u k), dk_le k]
    rw [tsum_ck_u_sq] at htail_le
    have hfirst : c0 u ^ 2 / ((4 - 1 / 100 : ℝ) - 4) < -4 := by
      rw [c0_u_sq]
      have hb4 : (4 - 1 / 100 : ℝ) - 4 = -(1 / 100) := by norm_num
      rw [hb4, div_neg]
      have hpi2 : Real.pi ^ 2 < 16 := by nlinarith
      have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      have hgt : 4 < (16 / (25 * Real.pi ^ 2)) / (1 / 100) := by
        rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 100)]
        rw [lt_div_iff₀ (by positivity : 0 < 25 * Real.pi ^ 2)]
        nlinarith
      linarith
    have hrem : (1 / 2 : ℝ) * ((1 + 2 / (5 * Real.pi)) - c0 u ^ 2) < 1 := by
      have : 2 / (5 * Real.pi) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      nlinarith [sq_nonneg (c0 u)]
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (secular (4 - 1 / 100 : ℝ)) (secular 1) := ⟨hfb.le, hfa.le⟩
  obtain ⟨μ₂, hμ₂_mem, hμ₂_eq⟩ := intermediate_value_Icc' hab hcont hmem
  have hgt1 : 1 < μ₂ := by
    by_contra hle
    have heq1 : μ₂ = 1 := le_antisymm (not_lt.mp hle) hμ₂_mem.1
    rw [heq1] at hμ₂_eq
    linarith
  exact ⟨μ₂, hgt1, by linarith [hμ₂_mem.2], hμ₂_eq⟩

end MO146505Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146505.main) := by
  intro hmain
  obtain ⟨μ₁, hμ₁_gt, hsec₁⟩ := MO146505Disproof.exists_mu1
  obtain ⟨μ₂, hμ₂_gt, hμ₂_lt, hsec₂⟩ := MO146505Disproof.exists_mu2
  obtain ⟨hf₁, hf₁_even⟩ := MO146505Disproof.eigFn_isEigenfunction
    (by linarith) (by linarith) hsec₁
  obtain ⟨hf₂, hf₂_even⟩ := MO146505Disproof.eigFn_isEigenfunction
    hμ₂_gt (by linarith) hsec₂
  have hsimple₁ : OMA.S_mo_146505.IsSimpleEigenvalue MO146505Disproof.K μ₁ :=
    MO146505Disproof.simple_of_eigenvalue_gt_one (by linarith) ⟨_, hf₁⟩
  have hsimple₂ : OMA.S_mo_146505.IsSimpleEigenvalue MO146505Disproof.K μ₂ :=
    MO146505Disproof.simple_of_eigenvalue_gt_one hμ₂_gt ⟨_, hf₂⟩
  have hgap : ∀ μ : ℝ, μ₂ < μ → μ < μ₁ → ¬ OMA.S_mo_146505.IsEigenvalue MO146505Disproof.K μ := by
    intro μ hlt1 hlt2 heig
    obtain ⟨hμ4, hsec⟩ := MO146505Disproof.secular_eq_one_of_eigenvalue (by linarith) heig
    rcases lt_or_gt_of_ne hμ4 with hlt4 | hgt4
    · have h := MO146505Disproof.secular_strictAnti_on_Ioo hμ₂_gt.le hlt1 hlt4
      linarith
    · have h := MO146505Disproof.secular_strictAnti_on_Ioi_four hgt4 hlt2
      linarith
  have hiff := hmain MO146505Disproof.K
    MO146505Disproof.K_contDiff
    MO146505Disproof.K_even
    MO146505Disproof.K_pos
    MO146505Disproof.K_strictlyPositiveDefinite
    μ₁ μ₂ (by linarith) (by linarith)
    hsimple₁ hsimple₂ hgap
    (MO146505Disproof.eigFn μ₁) (MO146505Disproof.eigFn μ₂)
    hf₁ hf₂
  have hf₂_odd : OMA.S_mo_146505.IsOddOn (MO146505Disproof.eigFn μ₂) := hiff.mp hf₁_even
  obtain ⟨x, hx, hfx⟩ := hf₂.2.1
  have he := hf₂_even x hx
  have ho := hf₂_odd x hx
  exact hfx (by linarith)
