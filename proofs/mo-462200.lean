import OMAStatements.S_mo_462200

namespace OMA.S_mo_462200.Proof

open MeasureTheory Set Complex
open OMA.S_mo_462200

private noncomputable def f₀ (x : ℝ) : ℝ := Real.exp (-(x ^ 2))

private noncomputable def g₀ : Polynomial ℝ := Polynomial.C 2 * Polynomial.X

private lemma contDiff_f₀ : ContDiff ℝ ⊤ f₀ :=
  Real.contDiff_exp.comp (contDiff_id.pow 2).neg

private lemma decay_f₀ : decay f₀ := by
  refine ⟨Real.exp 1, 1, Real.exp_pos 1, zero_lt_one, fun x => ?_⟩
  rw [f₀, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (|x| - 1 / 2) ^ 2 := sq_nonneg _
  have habs : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith

private lemma dsq_g₀ : dsq g₀ 0 1 = 1 := by
  have hderiv : ∀ x : ℝ, g₀.derivative.eval x = 2 := by
    intro x
    simp [g₀]
  have hrange : (Set.range fun x : ℝ => (0 - x) ^ 2 + (1 - g₀.derivative.eval x) ^ 2) =
      Set.range fun x : ℝ => x ^ 2 + 1 := by
    ext r
    simp only [Set.mem_range, hderiv]
    constructor <;> rintro ⟨x, rfl⟩ <;> exact ⟨x, by ring⟩
  rw [dsq, hrange]
  apply le_antisymm
  · refine csInf_le ⟨1, ?_⟩ ⟨0, by ring⟩
    rintro r ⟨x, rfl⟩
    nlinarith [sq_nonneg x]
  · refine le_csInf ⟨1, ⟨0, by ring⟩⟩ ?_
    rintro r ⟨x, rfl⟩
    nlinarith [sq_nonneg x]

private lemma star_packet_mul_state (h : ℝ) (hh : 0 < h) (y : ℝ) :
    star (packet 0 1 h y) * state f₀ g₀ h y =
      ((coeff h * Real.exp (-Real.pi * y ^ 2 / h - y ^ 2) : ℝ) : ℂ) := by
  simp only [packet, state, f₀, g₀, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    sub_zero]
  rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj, ← Complex.exp_conj]
  have hconj1 : (starRingEnd ℂ) (2 * Complex.I * ↑Real.pi * ↑(1 : ℝ) * ↑y / ↑h) =
      -(2 * Complex.I * ↑Real.pi * ↑y / ↑h) := by
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, neg_div]
  have hconj2 : (starRingEnd ℂ) (↑(-Real.pi * y ^ 2 / h) : ℂ) = ↑(-Real.pi * y ^ 2 / h) := by
    exact Complex.conj_ofReal _
  rw [hconj1, hconj2]
  have hexp_cancel : Complex.exp (-(2 * Complex.I * ↑Real.pi * ↑y / ↑h)) *
      Complex.exp (Complex.I * ↑Real.pi * ↑(2 * y) / ↑h) = 1 := by
    rw [← Complex.exp_add]
    have hzero : -(2 * Complex.I * ↑Real.pi * ↑y / ↑h) +
        Complex.I * ↑Real.pi * ↑(2 * y) / ↑h = 0 := by
      have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      push_cast
      field_simp [hh']
      ring
    rw [hzero, Complex.exp_zero]
  calc Complex.exp ↑(-Real.pi * y ^ 2 / h) *
        (Complex.exp (-(2 * Complex.I * ↑Real.pi * ↑y / ↑h)) * ↑(coeff h)) *
        (↑(Real.exp (-y ^ 2)) * Complex.exp (Complex.I * ↑Real.pi * ↑(2 * y) / ↑h))
      = ↑(coeff h) * (Complex.exp ↑(-Real.pi * y ^ 2 / h) * ↑(Real.exp (-y ^ 2))) *
          (Complex.exp (-(2 * Complex.I * ↑Real.pi * ↑y / ↑h)) *
            Complex.exp (Complex.I * ↑Real.pi * ↑(2 * y) / ↑h)) := by ring
    _ = ↑(coeff h) * (Complex.exp ↑(-Real.pi * y ^ 2 / h) * ↑(Real.exp (-y ^ 2))) * 1 := by
        rw [hexp_cancel]
    _ = ↑(coeff h * Real.exp (-Real.pi * y ^ 2 / h - y ^ 2)) := by
        rw [mul_one, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Real.exp_add, sub_eq_add_neg]

private lemma norm_overlap_lower (h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) :
    2 * Real.exp (-(Real.pi + 1)) * Real.sqrt h ≤ ‖overlap f₀ g₀ 0 1 h‖ := by
  have heq : overlap f₀ g₀ 0 1 h =
      ((∫ y : ℝ, coeff h * Real.exp (-Real.pi * y ^ 2 / h - y ^ 2) : ℝ) : ℂ) := by
    rw [overlap]
    simp_rw [star_packet_mul_state h hh]
    exact integral_ofReal
  rw [heq, Complex.norm_real]
  have hcoeff_ge : 1 ≤ coeff h := by
    rw [coeff]
    have h2h : 1 ≤ 2 / h := by
      rw [one_le_div hh]
      linarith
    exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr h2h)
  have hcoeff_pos : 0 < coeff h := lt_of_lt_of_le zero_lt_one hcoeff_ge
  have hint : Integrable (fun y : ℝ => coeff h * Real.exp (-Real.pi * y ^ 2 / h - y ^ 2)) volume := by
    refine Integrable.mono' ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (coeff h))
      ((by fun_prop : Continuous _).aestronglyMeasurable) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hcoeff_pos.le
    apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ Real.pi * y ^ 2 / h := by positivity
    have h2 : -Real.pi * y ^ 2 / h = -(Real.pi * y ^ 2 / h) := by ring
    linarith
  have hnonneg : 0 ≤ᵐ[volume] fun y : ℝ => coeff h * Real.exp (-Real.pi * y ^ 2 / h - y ^ 2) :=
    Filter.Eventually.of_forall fun y => by positivity
  have hle_whole : ∫ y in Set.Icc (-Real.sqrt h) (Real.sqrt h),
      coeff h * Real.exp (-Real.pi * y ^ 2 / h - y ^ 2) ≤
      ∫ y : ℝ, coeff h * Real.exp (-Real.pi * y ^ 2 / h - y ^ 2) :=
    setIntegral_le_integral hint hnonneg
  have hconst_le : ∫ _ in Set.Icc (-Real.sqrt h) (Real.sqrt h), Real.exp (-(Real.pi + 1)) ≤
      ∫ y in Set.Icc (-Real.sqrt h) (Real.sqrt h),
        coeff h * Real.exp (-Real.pi * y ^ 2 / h - y ^ 2) := by
    apply setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc
    intro y hy
    have hy2 : y ^ 2 ≤ h := by
      have habs : |y| ≤ Real.sqrt h := abs_le.mpr hy
      calc y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        _ ≤ (Real.sqrt h) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg h, abs_nonneg y]) habs
        _ = h := Real.sq_sqrt hh.le
    have hexp_le : Real.exp (-(Real.pi + 1)) ≤ Real.exp (-Real.pi * y ^ 2 / h - y ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hdiv : Real.pi * y ^ 2 / h ≤ Real.pi := by
        rw [div_le_iff₀ hh]
        nlinarith [Real.pi_pos]
      have h2 : -Real.pi * y ^ 2 / h = -(Real.pi * y ^ 2 / h) := by ring
      linarith
    calc Real.exp (-(Real.pi + 1))
        = 1 * Real.exp (-(Real.pi + 1)) := (one_mul _).symm
      _ ≤ coeff h * Real.exp (-Real.pi * y ^ 2 / h - y ^ 2) :=
          mul_le_mul hcoeff_ge hexp_le (by positivity) hcoeff_pos.le
  have hconst_val : ∫ _ in Set.Icc (-Real.sqrt h) (Real.sqrt h), Real.exp (-(Real.pi + 1)) =
      2 * Real.exp (-(Real.pi + 1)) * Real.sqrt h := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith [Real.sqrt_nonneg h])]
    ring
  have hnonneg_int : 0 ≤ ∫ y : ℝ, coeff h * Real.exp (-Real.pi * y ^ 2 / h - y ^ 2) := by
    nlinarith [hconst_val, hconst_le, hle_whole, Real.exp_pos (-(Real.pi + 1)), Real.sqrt_nonneg h]
  rw [Real.norm_of_nonneg hnonneg_int]
  linarith

end OMA.S_mo_462200.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462200.main) := by
  intro hmain
  obtain ⟨F, C₁, C₂, _, hC₁, hC₂, hbound⟩ :=
    hmain OMA.S_mo_462200.Proof.f₀ OMA.S_mo_462200.Proof.g₀
      OMA.S_mo_462200.Proof.contDiff_f₀ OMA.S_mo_462200.Proof.decay_f₀
  obtain ⟨N, hN⟩ := exists_nat_ge C₁
  set c : ℝ := 2 * Real.exp (-(Real.pi + 1))
  have hc : 0 < c := by positivity
  set K : ℝ := max (F 0) 0
  have hK : 0 ≤ K := le_max_right _ _
  set B : ℝ := K * ((Nat.factorial (N + 1) : ℝ) / C₂ ^ (N + 1)) + 1
  have hB : 0 < B := by positivity
  set r : ℝ := min 1 (c / (2 * B))
  have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
  have hr_le1 : r ≤ 1 := min_le_left _ _
  set h : ℝ := r ^ 2
  have hh_pos : 0 < h := sq_pos_of_pos hr_pos
  have hh_le1 : h ≤ 1 := by nlinarith
  have hlow := OMA.S_mo_462200.Proof.norm_overlap_lower h hh_pos hh_le1
  have hup := hbound 0 1 h hh_pos hh_le1
  rw [OMA.S_mo_462200.Proof.dsq_g₀, mul_one] at hup
  have hpow_le : h ^ (N : ℝ) ≤ h ^ C₁ :=
    Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le1 hN
  have hdiv_le : F 0 / h ^ C₁ ≤ K / h ^ N := by
    have h1 : F 0 / h ^ C₁ ≤ K / h ^ C₁ :=
      div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hh_pos C₁).le
    have h2 : K / h ^ C₁ ≤ K / h ^ (N : ℝ) :=
      div_le_div_of_nonneg_left hK (Real.rpow_pos_of_pos hh_pos N) hpow_le
    rw [Real.rpow_natCast] at h2
    exact h1.trans h2
  have hexp_bound : Real.exp (-C₂ / h) ≤ ((Nat.factorial (N + 1) : ℝ) / C₂ ^ (N + 1)) * h ^ (N + 1) := by
    have ht_nonneg : 0 ≤ C₂ / h := by positivity
    have hfact := Real.pow_div_factorial_le_exp (C₂ / h) ht_nonneg (N + 1)
    have h1 : Real.exp (-C₂ / h) = (Real.exp (C₂ / h))⁻¹ := by
      rw [neg_div, Real.exp_neg]
    rw [h1]
    have hpos_lhs : 0 < (C₂ / h) ^ (N + 1) / (Nat.factorial (N + 1) : ℝ) := by positivity
    have hinv := inv_anti₀ hpos_lhs hfact
    calc (Real.exp (C₂ / h))⁻¹
        ≤ ((C₂ / h) ^ (N + 1) / (Nat.factorial (N + 1) : ℝ))⁻¹ := hinv
      _ = ((Nat.factorial (N + 1) : ℝ) / C₂ ^ (N + 1)) * h ^ (N + 1) := by
          rw [inv_div, div_pow, div_div_eq_mul_div, div_mul_eq_mul_div]
  have hcomb : F 0 / h ^ C₁ * Real.exp (-C₂ / h) ≤ B * h := by
    calc F 0 / h ^ C₁ * Real.exp (-C₂ / h)
        ≤ (K / h ^ N) * (((Nat.factorial (N + 1) : ℝ) / C₂ ^ (N + 1)) * h ^ (N + 1)) :=
          mul_le_mul hdiv_le hexp_bound (Real.exp_pos _).le (by positivity)
      _ = (K * ((Nat.factorial (N + 1) : ℝ) / C₂ ^ (N + 1))) * h := by
          field_simp [hh_pos.ne', hC₂.ne']
          rw [pow_succ]
          ring
      _ ≤ B * h := by
          apply mul_le_mul_of_nonneg_right _ hh_pos.le
          linarith
  have hsqrt : Real.sqrt h = r := Real.sqrt_sq hr_pos.le
  have hfinal : c * r ≤ B * r ^ 2 := by
    have h1 : c * Real.sqrt h ≤ B * h := hlow.trans (hup.trans hcomb)
    rw [hsqrt] at h1
    exact h1
  have hr_bound : B * r ≤ c / 2 := by
    have h1 : r ≤ c / (2 * B) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hB.le
    calc B * r ≤ B * (c / (2 * B)) := h2
      _ = c / 2 := by field_simp [hB.ne']
  have hcontra : c * r ≤ (c / 2) * r := by
    calc c * r ≤ B * r ^ 2 := hfinal
      _ = (B * r) * r := by ring
      _ ≤ (c / 2) * r := mul_le_mul_of_nonneg_right hr_bound hr_pos.le
  nlinarith
