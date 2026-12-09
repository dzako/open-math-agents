import OMAReductions.R_mo_390388_R1

/-!
# Proof of mo-390388.R1.H1 (Gauss's Quadratic Transformation for the AGM Elliptic Integral)

Proves `OMA.R_mo_390388_R1.H1`: for all `0 < b ≤ a`,
`J a b = J ((a + b) / 2) (√(a * b))`,
where `J a b = (∫ t in 0..π/2, (√(b^2 + (a^2 - b^2) * cos t ^ 2))⁻¹) / (π / 2)`.

Proof via Landen's substitution splitting `[0, π/2]` at `π/4`:
- On `[0, π/4]`: `t₁ φ = φ + arctan ((b / a) * sin φ / cos φ)`.
- On `[π/4, π/2]`: `t₂ φ = φ + π / 2 - arctan ((a / b) * cos φ / sin φ)`.
Both branches satisfy `cos (tᵢ φ) = (a * cos φ ^ 2 - b * sin φ ^ 2) / √(a^2 * cos φ ^ 2 + b^2 * sin φ ^ 2)`
and `tᵢ' φ = 1 + a * b / (a^2 * cos φ ^ 2 + b^2 * sin φ ^ 2)`. Summing the two substituted
integrals yields `∫ t in 0..π, f₁ t = 2 * ∫ t in 0..π/2, f₁ t`, canceling the factor of `2`.
-/

namespace OMA.MO390388_H1

open Real

private lemma denom_eq (a b t : ℝ) :
    b ^ 2 + (a ^ 2 - b ^ 2) * cos t ^ 2 = a ^ 2 * cos t ^ 2 + b ^ 2 * sin t ^ 2 := by
  have h1 : cos t ^ 2 + sin t ^ 2 = 1 := cos_sq_add_sin_sq t
  nlinarith

private lemma denom_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 < b ^ 2 + (a ^ 2 - b ^ 2) * cos t ^ 2 := by
  rw [denom_eq]
  have h1 : cos t ^ 2 + sin t ^ 2 = 1 := cos_sq_add_sin_sq t
  have hc : 0 ≤ cos t ^ 2 := sq_nonneg _
  have hs : 0 ≤ sin t ^ 2 := sq_nonneg _
  set m := min (a ^ 2) (b ^ 2)
  have hm : 0 < m := lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  have hcb := mul_le_mul_of_nonneg_right (min_le_left (a ^ 2) (b ^ 2)) hc
  have hsb := mul_le_mul_of_nonneg_right (min_le_right (a ^ 2) (b ^ 2)) hs
  have hpos : 0 < m * cos t ^ 2 + m * sin t ^ 2 := by
    rw [← mul_add, h1, mul_one]
    exact hm
  linarith

private lemma denom2_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 < a ^ 2 * cos t ^ 2 + b ^ 2 * sin t ^ 2 := by
  rw [← denom_eq]
  exact denom_pos ha hb t

private lemma uSub_interval {f g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hcont : ContinuousOn (fun x => f (g x) * g' x) (Set.Icc a b)) :
    ∫ x in a..b, f (g x) * g' x = ∫ y in g a..g b, f y := by
  let F : ℝ → ℝ := fun y => ∫ t in g a..y, f t
  have hF : ∀ y : ℝ, HasDerivAt F (f y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hcomp : ∀ x ∈ Set.Icc a b, HasDerivAt (fun x => F (g x)) (f (g x) * g' x) x :=
    fun x hx => (hF (g x)).comp x (hg x hx)
  have hint : IntervalIntegrable (fun x => f (g x) * g' x) MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => F (g x))
    (fun x hx => hcomp x (by simpa [Set.uIcc_of_le hab] using hx)) hint
  simp only [F, intervalIntegral.integral_same, sub_zero] at hsub
  exact hsub

private lemma arctan_add_arctan_inv {x : ℝ} (hx : 0 < x) :
    arctan x + arctan x⁻¹ = π / 2 := by
  let k : ℝ → ℝ := fun t => arctan (exp t) + arctan (exp (-t))
  have hk : ∀ t : ℝ, HasDerivAt k 0 t := by
    intro t
    have h1 := (hasDerivAt_arctan (exp t)).comp t (hasDerivAt_exp t)
    have h2 := (hasDerivAt_arctan (exp (-t))).comp t ((hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
    have hsum := h1.add h2
    have hzero : 1 / (1 + exp t ^ 2) * exp t + 1 / (1 + exp (-t) ^ 2) * (exp (-t) * -1) = 0 := by
      rw [exp_neg]
      have hexp : exp t ≠ 0 := (exp_pos t).ne'
      have hden1 : 1 + exp t ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + (exp t)⁻¹ ^ 2 ≠ 0 := by positivity
      field_simp [hexp, hden1, hden2]
      ring
    rw [hzero] at hsum
    exact hsum
  have hconst := is_const_of_deriv_eq_zero (fun t => (hk t).differentiableAt)
    (fun t => (hk t).deriv) (log x) 0
  dsimp only [k] at hconst
  simp only [exp_neg, exp_log hx, neg_zero, exp_zero, arctan_one] at hconst
  linarith

private lemma landen_algebra (a b c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    a * b * (a ^ 2 * c ^ 2 + b ^ 2 * s ^ 2) +
      ((a + b) / 2 ^ 1 * 0 + ((a + b) / 2) ^ 2 - a * b) * (a * c ^ 2 - b * s ^ 2) ^ 2 =
      ((a ^ 2 * c ^ 2 + b ^ 2 * s ^ 2 + a * b) / 2) ^ 2 := by
  have hs : s ^ 2 = 1 - c ^ 2 := by linarith
  rw [hs]
  ring

private lemma t1_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {φ : ℝ} (hcos : cos φ ≠ 0) :
    HasDerivAt (fun x => x + arctan ((b / a) * sin x / cos x))
      (1 + a * b / (a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2)) φ := by
  have hu0 : HasDerivAt (fun x => (b / a) * (sin x / cos x))
      ((b / a) * ((cos φ * cos φ - sin φ * (-sin φ)) / cos φ ^ 2)) φ :=
    ((hasDerivAt_sin φ).div (hasDerivAt_cos φ) hcos).const_mul (b / a)
  have hu1 : (fun x => (b / a) * (sin x / cos x)) = (fun x => (b / a) * sin x / cos x) := by
    ext x; ring
  have hu2 : (b / a) * ((cos φ * cos φ - sin φ * (-sin φ)) / cos φ ^ 2) =
      (b / a) / cos φ ^ 2 := by
    rw [show cos φ * cos φ - sin φ * (-sin φ) = cos φ ^ 2 + sin φ ^ 2 by ring, cos_sq_add_sin_sq]
    ring
  rw [hu1, hu2] at hu0
  have harc := (hasDerivAt_arctan ((b / a) * sin φ / cos φ)).comp φ hu0
  have hadd := (hasDerivAt_id φ).add harc
  have hden := denom2_pos ha hb φ
  have hcos2 : cos φ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  have hden_sub : (1 + (b / a * sin φ / cos φ) ^ 2) ≠ 0 := by positivity
  have hdr : 1 + 1 / (1 + (b / a * sin φ / cos φ) ^ 2) * (b / a / cos φ ^ 2) =
      1 + a * b / (a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2) := by
    field_simp [ha.ne', hcos, hcos2, hden.ne', hden_sub]
  rw [hdr] at hadd
  exact hadd

private lemma t2_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {φ : ℝ} (hsin : sin φ ≠ 0) :
    HasDerivAt (fun x => x + π / 2 - arctan ((a / b) * cos x / sin x))
      (1 + a * b / (a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2)) φ := by
  have hv0 : HasDerivAt (fun x => (a / b) * (cos x / sin x))
      ((a / b) * ((-sin φ * sin φ - cos φ * cos φ) / sin φ ^ 2)) φ :=
    ((hasDerivAt_cos φ).div (hasDerivAt_sin φ) hsin).const_mul (a / b)
  have hv1 : (fun x => (a / b) * (cos x / sin x)) = (fun x => (a / b) * cos x / sin x) := by
    ext x; ring
  have hv2 : (a / b) * ((-sin φ * sin φ - cos φ * cos φ) / sin φ ^ 2) =
      -(a / b) / sin φ ^ 2 := by
    rw [show -sin φ * sin φ - cos φ * cos φ = -(cos φ ^ 2 + sin φ ^ 2) by ring, cos_sq_add_sin_sq]
    ring
  rw [hv1, hv2] at hv0
  have harc := (hasDerivAt_arctan ((a / b) * cos φ / sin φ)).comp φ hv0
  have hsub := ((hasDerivAt_id φ).add_const (π / 2)).sub harc
  have hden := denom2_pos ha hb φ
  have hsin2 : sin φ ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  have hden_sub : (1 + (a / b * cos φ / sin φ) ^ 2) ≠ 0 := by positivity
  have hdr : 1 - 1 / (1 + (a / b * cos φ / sin φ) ^ 2) * (-(a / b) / sin φ ^ 2) =
      1 + a * b / (a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2) := by
    field_simp [hb.ne', hsin, hsin2, hden.ne', hden_sub]
    ring
  rw [hdr] at hsub
  exact hsub

private lemma cos_t1 {a b φ : ℝ} (ha : 0 < a) (hcos : 0 < cos φ) :
    cos (φ + arctan ((b / a) * sin φ / cos φ)) =
      (a * cos φ ^ 2 - b * sin φ ^ 2) / √(a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2) := by
  set u := (b / a) * sin φ / cos φ
  set D := √(a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2)
  have hden : 0 < a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2 := by
    have : 0 < a ^ 2 * cos φ ^ 2 := mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hcos)
    have : 0 ≤ b ^ 2 * sin φ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hD : 0 < D := sqrt_pos.mpr hden
  have hacos : 0 < a * cos φ := mul_pos ha hcos
  have hu2 : 1 + u ^ 2 = (a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2) / (a * cos φ) ^ 2 := by
    dsimp only [u]
    field_simp [ha.ne', hcos.ne']
  have hsqrt : √(1 + u ^ 2) = D / (a * cos φ) := by
    rw [hu2, sqrt_div hden.le, sqrt_sq hacos.le]
  rw [cos_add, cos_arctan, sin_arctan, hsqrt]
  dsimp only [u]
  field_simp [ha.ne', hcos.ne', hD.ne']

private lemma cos_t2 {a b φ : ℝ} (hb : 0 < b) (hsin : 0 < sin φ) :
    cos (φ + π / 2 - arctan ((a / b) * cos φ / sin φ)) =
      (a * cos φ ^ 2 - b * sin φ ^ 2) / √(a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2) := by
  set v := (a / b) * cos φ / sin φ
  set D := √(a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2)
  have hden : 0 < a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2 := by
    have : 0 ≤ a ^ 2 * cos φ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have : 0 < b ^ 2 * sin φ ^ 2 := mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos hsin)
    linarith
  have hD : 0 < D := sqrt_pos.mpr hden
  have hbsin : 0 < b * sin φ := mul_pos hb hsin
  have hv2 : 1 + v ^ 2 = (a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2) / (b * sin φ) ^ 2 := by
    dsimp only [v]
    field_simp [hb.ne', hsin.ne']
    ring
  have hsqrt : √(1 + v ^ 2) = D / (b * sin φ) := by
    rw [hv2, sqrt_div hden.le, sqrt_sq hbsin.le]
  have htrig : cos (φ + π / 2 - arctan v) = cos φ * sin (arctan v) - sin φ * cos (arctan v) := by
    rw [show φ + π / 2 - arctan v = (φ - arctan v) + π / 2 by ring, cos_add_pi_div_two, sin_sub]
    ring
  rw [htrig, cos_arctan, sin_arctan, hsqrt]
  dsimp only [v]
  field_simp [hb.ne', hsin.ne', hD.ne']

private lemma integrand_match {a b φ : ℝ} (ha : 0 < a) (hb : 0 < b) {t : ℝ}
    (hcos_t : cos t = (a * cos φ ^ 2 - b * sin φ ^ 2) / √(a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2)) :
    (√((√(a * b)) ^ 2 + (((a + b) / 2) ^ 2 - (√(a * b)) ^ 2) * cos t ^ 2))⁻¹ *
      (1 + a * b / (a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2)) =
      2 * (√(b ^ 2 + (a ^ 2 - b ^ 2) * cos φ ^ 2))⁻¹ := by
  set S := a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2
  have hS : 0 < S := denom2_pos ha hb φ
  set D := √S
  have hD : 0 < D := sqrt_pos.mpr hS
  have hD2 : D ^ 2 = S := sq_sqrt hS.le
  have hsqrt_ab : (√(a * b)) ^ 2 = a * b := sq_sqrt (mul_pos ha hb).le
  have hinner : (√(a * b)) ^ 2 + (((a + b) / 2) ^ 2 - (√(a * b)) ^ 2) * cos t ^ 2 =
      ((S + a * b) / (2 * D)) ^ 2 := by
    rw [hsqrt_ab, hcos_t]
    simp only [div_pow, hD2]
    have halg := landen_algebra a b (cos φ) (sin φ) (cos_sq_add_sin_sq φ)
    have hS' : S = a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2 := rfl
    have heq : a * b * S + (((a + b) / 2) ^ 2 - a * b) * (a * cos φ ^ 2 - b * sin φ ^ 2) ^ 2 =
        ((S + a * b) / 2) ^ 2 := by
      rw [hS']
      linarith [halg]
    field_simp [hS.ne', hD.ne']
    rw [hD2]
    nlinarith
  have hpos_num : 0 ≤ (S + a * b) / (2 * D) := by positivity
  rw [hinner, sqrt_sq hpos_num, show b ^ 2 + (a ^ 2 - b ^ 2) * cos φ ^ 2 = S from denom_eq a b φ]
  change ((S + a * b) / (2 * D))⁻¹ * (1 + a * b / S) = 2 * D⁻¹
  have hSa : S + a * b ≠ 0 := by positivity
  rw [← hD2]
  field_simp [hD.ne', hSa]

theorem main_proof : OMA.R_mo_390388_R1.H1 := by
  intro a b hb hba
  have ha : 0 < a := hb.trans_le hba
  dsimp only
  have hpi2 : (π / 2 : ℝ) ≠ 0 := by positivity
  congr 1
  set a₁ := (a + b) / 2
  set b₁ := √(a * b)
  have hb₁ : 0 < b₁ := sqrt_pos.mpr (mul_pos ha hb)
  have ha₁ : 0 < a₁ := by positivity
  let f : ℝ → ℝ := fun t => (√(b ^ 2 + (a ^ 2 - b ^ 2) * cos t ^ 2))⁻¹
  let f₁ : ℝ → ℝ := fun t => (√(b₁ ^ 2 + (a₁ ^ 2 - b₁ ^ 2) * cos t ^ 2))⁻¹
  have hf_cont : Continuous f := by
    refine Continuous.inv₀ (Continuous.sqrt ?_) (fun t => (sqrt_pos.mpr (denom_pos ha hb t)).ne')
    fun_prop
  have hf₁_cont : Continuous f₁ := by
    refine Continuous.inv₀ (Continuous.sqrt ?_) (fun t => (sqrt_pos.mpr (denom_pos ha₁ hb₁ t)).ne')
    fun_prop
  let t₁ : ℝ → ℝ := fun φ => φ + arctan ((b / a) * sin φ / cos φ)
  let t₂ : ℝ → ℝ := fun φ => φ + π / 2 - arctan ((a / b) * cos φ / sin φ)
  let t' : ℝ → ℝ := fun φ => 1 + a * b / (a ^ 2 * cos φ ^ 2 + b ^ 2 * sin φ ^ 2)
  have hcos1 : ∀ φ ∈ Set.Icc (0 : ℝ) (π / 4), 0 < cos φ := fun φ hφ =>
    cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, pi_pos], by linarith [hφ.2, pi_pos]⟩
  have hsin2 : ∀ φ ∈ Set.Icc (π / 4) (π / 2), 0 < sin φ := fun φ hφ =>
    sin_pos_of_pos_of_lt_pi (by linarith [hφ.1, pi_pos]) (by linarith [hφ.2, pi_pos])
  have ht'_cont : Continuous t' := by
    refine continuous_const.add (continuous_const.div ?_ (fun φ => (denom2_pos ha hb φ).ne'))
    fun_prop
  have h1_sub : ∫ φ in (0 : ℝ)..π / 4, f₁ (t₁ φ) * t' φ = ∫ y in t₁ 0..t₁ (π / 4), f₁ y := by
    refine uSub_interval (by positivity) hf₁_cont
      (fun φ hφ => t1_deriv ha hb (hcos1 φ hφ).ne') ?_
    refine (hf₁_cont.comp_continuousOn ?_).mul ht'_cont.continuousOn
    refine continuousOn_id.add (continuous_arctan.comp_continuousOn ?_)
    exact (continuous_const.mul continuous_sin).continuousOn.div continuous_cos.continuousOn
      (fun φ hφ => (hcos1 φ hφ).ne')
  have h2_sub : ∫ φ in (π / 4)..π / 2, f₁ (t₂ φ) * t' φ = ∫ y in t₂ (π / 4)..t₂ (π / 2), f₁ y := by
    refine uSub_interval (by linarith [pi_pos]) hf₁_cont
      (fun φ hφ => t2_deriv ha hb (hsin2 φ hφ).ne') ?_
    refine (hf₁_cont.comp_continuousOn ?_).mul ht'_cont.continuousOn
    refine (continuousOn_id.add continuousOn_const).sub (continuous_arctan.comp_continuousOn ?_)
    exact (continuous_const.mul continuous_cos).continuousOn.div continuous_sin.continuousOn
      (fun φ hφ => (hsin2 φ hφ).ne')
  have h1_eq : ∫ φ in (0 : ℝ)..π / 4, f₁ (t₁ φ) * t' φ = ∫ φ in (0 : ℝ)..π / 4, 2 * f φ := by
    refine intervalIntegral.integral_congr (fun φ hφ => ?_)
    rw [Set.uIcc_of_le (by positivity)] at hφ
    exact integrand_match ha hb (cos_t1 ha (hcos1 φ hφ))
  have h2_eq : ∫ φ in (π / 4)..π / 2, f₁ (t₂ φ) * t' φ = ∫ φ in (π / 4)..π / 2, 2 * f φ := by
    refine intervalIntegral.integral_congr (fun φ hφ => ?_)
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hφ
    exact integrand_match ha hb (cos_t2 hb (hsin2 φ hφ))
  have ht1_0 : t₁ 0 = 0 := by simp [t₁]
  have ht2_pi : t₂ (π / 2) = π := by simp [t₂]
  have hmid : t₁ (π / 4) = t₂ (π / 4) := by
    dsimp only [t₁, t₂]
    have hcs : sin (π / 4) = cos (π / 4) := by rw [sin_pi_div_four, cos_pi_div_four]
    have hne : cos (π / 4) ≠ 0 := by rw [cos_pi_div_four]; positivity
    have hba1 : (b / a) * sin (π / 4) / cos (π / 4) = b / a := by
      rw [hcs]; field_simp [hne]
    have hab1 : (a / b) * cos (π / 4) / sin (π / 4) = a / b := by
      rw [hcs]; field_simp [hne]
    rw [hba1, hab1]
    have hinv := arctan_add_arctan_inv (div_pos hb ha)
    rw [inv_div] at hinv
    linarith
  have hsum_L : (∫ φ in (0 : ℝ)..π / 4, 2 * f φ) + ∫ φ in (π / 4)..π / 2, 2 * f φ =
      2 * ∫ φ in (0 : ℝ)..π / 2, f φ := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (f := fun φ => 2 * f φ)
      ((continuous_const.mul hf_cont).intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (π / 4))
      ((continuous_const.mul hf_cont).intervalIntegrable (μ := MeasureTheory.volume) (π / 4) (π / 2))
    rw [hadj, intervalIntegral.integral_const_mul]
  have hsum_R : (∫ y in t₁ 0..t₁ (π / 4), f₁ y) + ∫ y in t₂ (π / 4)..t₂ (π / 2), f₁ y =
      ∫ y in (0 : ℝ)..π, f₁ y := by
    rw [ht1_0, ht2_pi, ← hmid, intervalIntegral.integral_add_adjacent_intervals
      (hf₁_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hf₁_cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)]
  have hsym : ∫ y in (0 : ℝ)..π, f₁ y = 2 * ∫ y in (0 : ℝ)..π / 2, f₁ y := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf₁_cont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) (π / 2))
      (hf₁_cont.intervalIntegrable (μ := MeasureTheory.volume) (π / 2) π)
    have hcomp := intervalIntegral.integral_comp_sub_left (f := f₁) π (a := (0 : ℝ)) (b := π / 2)
    have hsub_eq : ∫ x in (0 : ℝ)..π / 2, f₁ (π - x) = ∫ x in (0 : ℝ)..π / 2, f₁ x := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      simp [f₁, cos_pi_sub]
    rw [sub_zero, show π - π / 2 = π / 2 by ring, hsub_eq] at hcomp
    linarith
  linarith

end OMA.MO390388_H1

theorem OMA.solution : OMA.R_mo_390388_R1.H1 := OMA.MO390388_H1.main_proof
