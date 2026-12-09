import OMAStatements.S_mo_50671
import Mathlib

namespace MO50671

open Filter Topology MeasureTheory

noncomputable def th (x : ℝ) : ℝ := x ^ (3/2 : ℝ) + (-x) ^ (3/2 : ℝ)

noncomputable def F (x : ℝ) : ℂ := Complex.exp (-(x:ℂ)^2 + Complex.I * (th x : ℂ))

lemma th_neg (x : ℝ) : th (-x) = th x := by
  unfold th; rw [neg_neg, add_comm]

lemma rpow_neg_base_zero {x : ℝ} (hx : 0 ≤ x) : (-x) ^ (3/2 : ℝ) = 0 := by
  rcases hx.lt_or_eq with h | h
  · rw [Real.rpow_def_of_neg (by linarith)]
    have : Real.cos (3/2 * Real.pi) = 0 := by
      have e : (3/2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi := by ring
      rw [e, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    rw [this, mul_zero]
  · subst h; rw [neg_zero, Real.zero_rpow (by norm_num)]

lemma th_of_nonneg {x : ℝ} (hx : 0 ≤ x) : th x = x ^ (3/2 : ℝ) := by
  unfold th; rw [rpow_neg_base_zero hx, add_zero]

lemma th_sq {t : ℝ} (ht : 0 ≤ t) : th (t^2) = t^3 := by
  rw [th_of_nonneg (by positivity), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht,
    show ((2:ℕ):ℝ) * (3/2:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]

lemma norm_F (x : ℝ) : ‖F x‖ = Real.exp (-x^2) := by
  unfold F; rw [Complex.norm_exp]; congr 1; simp [sq]

lemma F_neg (x : ℝ) : F (-x) = F x := by
  unfold F; rw [th_neg]; congr 1; push_cast; ring

lemma th_contDiff : ContDiff ℝ 1 th := by
  have h1 : ContDiff ℝ 1 (fun x : ℝ => x ^ (3/2 : ℝ)) := by
    simpa using (Real.contDiff_rpow_const_of_le (p := 3/2) (n := 1) (by norm_num))
  exact h1.add (h1.comp contDiff_neg)

lemma F_contDiff : ContDiff ℝ 1 F := by
  unfold F
  have h0 : ContDiff ℝ 1 (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  have h1 : ContDiff ℝ 1 (fun x : ℝ => ((th x : ℝ) : ℂ)) := h0.comp th_contDiff
  exact ((h0.pow 2).neg.add (contDiff_const.mul h1)).cexp

lemma F_cont : Continuous F := F_contDiff.continuous

lemma th_hasDerivAt_zero : HasDerivAt th 0 0 := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (3/2 : ℝ)) ((3/2) * (0:ℝ) ^ ((3/2:ℝ) - 1)) 0 :=
    Real.hasDerivAt_rpow_const (Or.inr (by norm_num))
  have h2' : HasDerivAt (fun x : ℝ => x ^ (3/2 : ℝ)) ((3/2) * (-(0:ℝ)) ^ ((3/2:ℝ) - 1)) (-0) :=
    Real.hasDerivAt_rpow_const (Or.inr (by norm_num))
  have h2 := h2'.comp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  have h3 := h1.add h2
  have hz : (0:ℝ) ^ ((3/2:ℝ) - 1) = 0 := Real.zero_rpow (by norm_num)
  rw [neg_zero, hz] at h3
  simp only [mul_zero, zero_mul, add_zero] at h3
  exact h3

lemma F_deriv : deriv F 0 = 0 := by
  have hth : HasDerivAt (fun x : ℝ => ((th x : ℝ) : ℂ)) ((0:ℝ):ℂ) 0 :=
    th_hasDerivAt_zero.ofReal_comp
  have hid : HasDerivAt (fun x : ℝ => (x:ℂ)) ((1:ℝ):ℂ) 0 := (hasDerivAt_id (0:ℝ)).ofReal_comp
  have hsq := hid.pow 2
  have hin := (hsq.neg).add (hth.const_mul Complex.I)
  have hF := hin.cexp
  have : deriv F 0 = _ := hF.deriv
  rw [this]; simp

lemma F_strict : ∀ x ∈ Set.Icc (-1:ℝ) 1, x ≠ 0 → ‖F x‖ < ‖F 0‖ := by
  intro x _ hx
  rw [norm_F, norm_F]
  apply Real.exp_lt_exp.2
  have : 0 < x^2 := by positivity
  linarith

lemma norm_F_le (x : ℝ) : ‖F x‖ ≤ 1 := by
  rw [norm_F]; apply Real.exp_le_one_iff.2; nlinarith [sq_nonneg x]


noncomputable def H (N t : ℝ) : ℂ :=
  ((2*t*Real.exp (-N*t^4) : ℝ) : ℂ) * Complex.exp (((N*t^3 : ℝ) : ℂ) * Complex.I)

noncomputable def mf (N t : ℝ) : ℝ := Real.exp (-N*t^4) / t

noncomputable def mf' (N t : ℝ) : ℝ := -(4*N*t^2 + 1/t^2) * Real.exp (-N*t^4)

lemma mf_hasDeriv (N t : ℝ) (ht : t ≠ 0) : HasDerivAt (mf N) (mf' N t) t := by
  have h1 : HasDerivAt (fun t : ℝ => -N*t^4) (-N*(4*t^3)) t := by
    have := (hasDerivAt_pow 4 t).const_mul (-N)
    refine this.congr_deriv ?_; norm_num
  have h2 : HasDerivAt (mf N) _ t := (h1.exp).div (hasDerivAt_id t) ht
  refine h2.congr_deriv ?_
  unfold mf'; field_simp; ring

noncomputable def vf (N t : ℝ) : ℂ := Complex.exp (((N*t^3 : ℝ) : ℂ) * Complex.I)

lemma vf_hasDeriv (N t : ℝ) :
    HasDerivAt (vf N) (((3*N*t^2 : ℝ) : ℂ) * Complex.I * vf N t) t := by
  have h1 : HasDerivAt (fun t : ℝ => N*t^3) (3*N*t^2) t := by
    have := (hasDerivAt_pow 3 t).const_mul N
    refine this.congr_deriv ?_; norm_num; ring
  have h2 := (h1.ofReal_comp.mul_const Complex.I).cexp
  unfold vf
  convert h2 using 1; ring

lemma norm_vf (N t : ℝ) : ‖vf N t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma partA (N η : ℝ) (hN : 0 ≤ N) (hη : 0 ≤ η) :
    ‖∫ t in (0:ℝ)..η, H N t‖ ≤ 2 * η * η := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := η) (C := 2 * η)
    (f := H N) (by
      intro x hx
      rw [Set.uIoc_of_le hη] at hx
      unfold H
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by have := Real.exp_pos (-N*x^4); nlinarith [hx.1])]
      have he : Real.exp (-N*x^4) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [pow_nonneg hx.1.le 4])
      nlinarith [hx.1, hx.2, Real.exp_pos (-N*x^4)])
  simpa [abs_of_nonneg hη] using this

lemma partB (N η : ℝ) (hN : 0 < N) (hη : 0 < η) (hη1 : η ≤ 1) :
    ‖∫ t in η..1, H N t‖ ≤ 4 / (3 * N * η) := by
  set c : ℂ := 2 / (3 * (N:ℂ) * Complex.I) with hc
  have hpos : ∀ t ∈ Set.uIcc η 1, 0 < t := by
    intro t ht; rw [Set.uIcc_of_le hη1] at ht; linarith [ht.1]
  have hu : ∀ t ∈ Set.uIcc η 1, HasDerivAt (fun t => c * ((mf N t : ℝ) : ℂ))
      (c * ((mf' N t : ℝ) : ℂ)) t :=
    fun t ht => ((mf_hasDeriv N t (hpos t ht).ne').ofReal_comp).const_mul c
  have hv : ∀ t ∈ Set.uIcc η 1, HasDerivAt (vf N)
      (((3*N*t^2 : ℝ) : ℂ) * Complex.I * vf N t) t := fun t _ => vf_hasDeriv N t
  have hmf'c : ContinuousOn (mf' N) (Set.uIcc η 1) := by
    unfold mf'
    apply ContinuousOn.mul _ (by fun_prop)
    apply ContinuousOn.neg
    apply ContinuousOn.add (by fun_prop)
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro t ht; exact pow_ne_zero 2 (hpos t ht).ne'
  have hu'i : IntervalIntegrable (fun t => c * ((mf' N t : ℝ) : ℂ)) volume η 1 := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hmf'c)
  have hvc : Continuous (vf N) := by unfold vf; fun_prop
  have hv'i : IntervalIntegrable (fun t => ((3*N*t^2 : ℝ) : ℂ) * Complex.I * vf N t) volume η 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have heq : ∫ t in η..1, H N t =
      ∫ t in η..1, c * ((mf N t : ℝ) : ℂ) * (((3*N*t^2 : ℝ) : ℂ) * Complex.I * vf N t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have tpos := hpos t ht
    have hN' : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast tpos.ne'
    simp only [H, hc, mf, vf]
    push_cast
    field_simp
  rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'i hv'i]
  have hcn : ‖c‖ = 2 / (3 * N) := by
    rw [hc, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hN]
    norm_num
  have hmfpos : ∀ t, 0 < t → 0 ≤ mf N t := fun t ht => div_nonneg (Real.exp_pos _).le ht.le
  have hnorm_uv : ∀ t, 0 < t → ‖c * ((mf N t : ℝ) : ℂ) * vf N t‖ = ‖c‖ * mf N t := by
    intro t ht
    rw [norm_mul, norm_mul, norm_vf, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hmfpos t ht)]
  have hint : ‖∫ t in η..1, c * ((mf' N t : ℝ) : ℂ) * vf N t‖ ≤ ‖c‖ * (mf N η - mf N 1) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hη1
      (f := fun t => c * ((mf' N t : ℝ) : ℂ) * vf N t) (g := fun t => ‖c‖ * (-(mf' N t)))
      (Filter.Eventually.of_forall (fun t ht => by
        have tpos : 0 < t := lt_trans hη ht.1
        have hneg : mf' N t ≤ 0 := by
          unfold mf'
          have : 0 ≤ 4*N*t^2 + 1/t^2 := by positivity
          nlinarith [Real.exp_pos (-N*t^4)]
        rw [norm_mul, norm_mul, norm_vf, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos hneg]))
      (by
        apply ContinuousOn.intervalIntegrable
        exact continuousOn_const.mul hmf'c.neg)
    refine h1.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => mf_hasDeriv N t (hpos t ht).ne')
        (hmf'c.intervalIntegrable)]
    ring
  have hmfη : mf N η ≤ 1 / η := by
    unfold mf
    apply div_le_div_of_nonneg_right _ hη.le
    exact Real.exp_le_one_iff.2 (by nlinarith [pow_nonneg hη.le 4])
  calc ‖c * ((mf N 1 : ℝ) : ℂ) * vf N 1 - c * ((mf N η : ℝ) : ℂ) * vf N η -
        ∫ t in η..1, c * ((mf' N t : ℝ) : ℂ) * vf N t‖
      ≤ ‖c * ((mf N 1 : ℝ) : ℂ) * vf N 1‖ + ‖c * ((mf N η : ℝ) : ℂ) * vf N η‖ +
        ‖∫ t in η..1, c * ((mf' N t : ℝ) : ℂ) * vf N t‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
    _ ≤ ‖c‖ * mf N 1 + ‖c‖ * mf N η + ‖c‖ * (mf N η - mf N 1) := by
          rw [hnorm_uv 1 one_pos, hnorm_uv η hη]; linarith
    _ = 2 * ‖c‖ * mf N η := by ring
    _ ≤ 2 * (2 / (3 * N)) * (1 / η) := by
          rw [hcn]; gcongr
    _ = 4 / (3 * N * η) := by field_simp; ring

end MO50671

namespace MO50671

open Filter Topology MeasureTheory

noncomputable def D (n : ℕ) : ℂ := ∫ x in (-1:ℝ)..1, (1:ℂ) * F x ^ n

lemma D_eq (n : ℕ) : D n = 2 * ∫ x in (0:ℝ)..1, F x ^ n := by
  unfold D
  simp only [one_mul]
  have hc : Continuous (fun x => F x ^ n) := F_cont.pow n
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) (f := fun x => F x ^ n)
  simp only [F_neg, neg_zero] at h
  rw [← h]; ring

lemma sub_eq (n : ℕ) : ∫ x in (0:ℝ)..1, F x ^ n = ∫ t in (0:ℝ)..1, H n t := by
  have h := intervalIntegral.integral_deriv_smul_comp (a := (0:ℝ)) (b := 1)
    (f := fun t : ℝ => t^2) (f' := fun t => 2 * t) (g := fun x => F x ^ n)
    (fun x _ => by simpa using hasDerivAt_pow 2 x) (by fun_prop) (F_cont.pow n)
  norm_num at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  have e : Complex.exp ((n:ℂ) * (-(((t^2:ℝ)):ℂ)^2 + Complex.I * ((t^3:ℝ):ℂ))) =
      Complex.exp (((-(n:ℝ)*t^4 : ℝ)) : ℂ) * Complex.exp (((n*t^3 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [H, F]
  rw [th_sq ht.1, ← Complex.exp_nat_mul, e]
  push_cast
  ring

lemma D_bound (m : ℕ) (hm : 1 ≤ m) : ‖D (m^6)‖ ≤ 8 / (m:ℝ)^4 := by
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  set η : ℝ := 1 / (m:ℝ)^2 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]; nlinarith
  have hN : (0:ℝ) < ((m^6 : ℕ) : ℝ) := by positivity
  have hc : Continuous (H ((m^6:ℕ):ℝ)) := by unfold H; fun_prop
  rw [D_eq, sub_eq, ← intervalIntegral.integral_add_adjacent_intervals (b := η)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hA := partA ((m^6:ℕ):ℝ) η hN.le hη0.le
  have hB := partB ((m^6:ℕ):ℝ) η hN hη0 hη1
  have e1 : 2 * η * η = 2 / (m:ℝ)^4 := by rw [hη]; field_simp
  have e2 : 4 / (3 * ((m^6:ℕ):ℝ) * η) = (4/3) / (m:ℝ)^4 := by
    rw [hη]; push_cast; field_simp
  rw [e1] at hA; rw [e2] at hB
  have h4 : (0:ℝ) < (m:ℝ)^4 := by positivity
  have hsum := (norm_add_le (∫ t in (0:ℝ)..η, H ((m^6:ℕ):ℝ) t)
    (∫ t in η..1, H ((m^6:ℕ):ℝ) t)).trans (add_le_add hA hB)
  have h5 : 2/(m:ℝ)^4 + (4/3)/(m:ℝ)^4 ≤ 4/(m:ℝ)^4 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) h4.le
  have h8 : 8/(m:ℝ)^4 = 2*(4/(m:ℝ)^4) := by ring
  have h2 : ‖(2:ℂ)‖ = 2 := by simp
  rw [norm_mul, h2, h8]
  linarith

lemma L_bound (m : ℕ) (hm : 1 ≤ m) :
    Real.exp (-2) / (m:ℝ)^3 ≤ ∫ x in (-1:ℝ)..1, ‖F x‖ ^ (2 * m^6) := by
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm
  set b : ℝ := 1 / (m:ℝ)^3 with hb
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one (by positivity)]; exact one_le_pow₀ hmR
  have hc : Continuous (fun x => ‖F x‖ ^ (2 * m^6)) := (F_cont.norm.pow _)
  have h1 : ∫ x in (0:ℝ)..b, ‖F x‖ ^ (2 * m^6) ≤ ∫ x in (-1:ℝ)..1, ‖F x‖ ^ (2 * m^6) :=
    intervalIntegral.integral_mono_interval (by norm_num) hb0 hb1
      (Filter.Eventually.of_forall (fun x => pow_nonneg (norm_nonneg _) _))
      (hc.intervalIntegrable _ _)
  have h2 : ∫ x in (0:ℝ)..b, Real.exp (-2) ≤ ∫ x in (0:ℝ)..b, ‖F x‖ ^ (2 * m^6) := by
    apply intervalIntegral.integral_mono_on hb0 (continuous_const.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro x hx
    rw [norm_F, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hx2 : x * (m:ℝ)^3 ≤ 1 := by
      have := hx.2; rw [hb, le_div_iff₀ (by positivity)] at this; exact this
    have hx0 : 0 ≤ x * (m:ℝ)^3 := mul_nonneg hx.1 (by positivity)
    have hsq : (x * (m:ℝ)^3)^2 ≤ 1 := by nlinarith
    push_cast
    nlinarith [hsq]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  have : Real.exp (-2) / (m:ℝ)^3 = b * Real.exp (-2) := by rw [hb]; ring
  linarith

abbrev E := C(Set.Icc (-1:ℝ) 1, ℂ)

noncomputable def ext (φ : E) (x : ℝ) : ℂ := φ (Set.projIcc (-1) 1 (by norm_num) x)

lemma ext_cont (φ : E) : Continuous (ext φ) := φ.continuous.comp continuous_projIcc

lemma ext_add (φ ψ : E) (x : ℝ) : ext (φ + ψ) x = ext φ x + ext ψ x := rfl

lemma ext_smul (c : ℂ) (φ : E) (x : ℝ) : ext (c • φ) x = c * ext φ x := rfl

noncomputable def Num (n : ℕ) (φ : E) : ℂ := ∫ x in (-1:ℝ)..1, ext φ x * F x ^ n

lemma Num_int (n : ℕ) (φ : E) :
    IntervalIntegrable (fun x => ext φ x * F x ^ n) volume (-1) 1 :=
  ((ext_cont φ).mul (F_cont.pow n)).intervalIntegrable _ _

lemma Num_bound (n : ℕ) (φ : E) : ‖Num n φ‖ ≤ 2 * ‖φ‖ := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1:ℝ)) (b := 1) (C := ‖φ‖)
    (f := fun x => ext φ x * F x ^ n) (fun x _ => by
      rw [norm_mul, norm_pow]
      calc ‖ext φ x‖ * ‖F x‖ ^ n ≤ ‖φ‖ * 1 := by
            gcongr
            · exact φ.norm_coe_le_norm _
            · exact pow_le_one₀ (norm_nonneg _) (norm_F_le x)
        _ = ‖φ‖ := mul_one _)
  unfold Num; norm_num at this; linarith

noncomputable def T (n : ℕ) : E →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ => Num n φ / D n
      map_add' := fun φ ψ => by
        show Num n (φ + ψ) / D n = Num n φ / D n + Num n ψ / D n
        unfold Num
        simp only [ext_add, add_mul]
        rw [intervalIntegral.integral_add (Num_int n φ) (Num_int n ψ), add_div]
      map_smul' := fun c φ => by
        show Num n (c • φ) / D n = c • (Num n φ / D n)
        unfold Num
        simp only [ext_smul, mul_assoc, smul_eq_mul]
        rw [intervalIntegral.integral_const_mul, mul_div_assoc] }
    (2 / ‖D n‖)
    (fun φ => by
      show ‖Num n φ / D n‖ ≤ 2 / ‖D n‖ * ‖φ‖
      rw [norm_div, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      linarith [Num_bound n φ])

lemma T_apply (n : ℕ) (φ : E) : T n φ = Num n φ / D n := rfl

end MO50671

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50671.main) := by
  intro h
  have key : ∀ φ : MO50671.E, Filter.Tendsto (fun n => MO50671.T n φ) Filter.atTop
      (nhds (MO50671.ext φ 0 / 1)) := fun φ =>
    h (-1) 1 0 (MO50671.ext φ) (fun _ => 1) MO50671.F (by norm_num) (by norm_num)
      (MO50671.ext_cont φ).continuousOn continuousOn_const MO50671.F_contDiff.contDiffOn
      MO50671.F_strict MO50671.F_deriv one_ne_zero
  have hbdd : ∀ φ : MO50671.E, ∃ C, ∀ n, ‖MO50671.T n φ‖ ≤ C := fun φ => by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto _ (key φ))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus hbdd
  have hC'0 : 0 ≤ C' := (norm_nonneg _).trans (hC' 0)
  have hD : ∀ᶠ n in Filter.atTop, MO50671.D n ≠ 0 := by
    have k1 := key (ContinuousMap.const _ 1)
    have hl : MO50671.ext (ContinuousMap.const _ 1) 0 / 1 = (1:ℂ) := by simp [MO50671.ext]
    rw [hl] at k1
    filter_upwards [k1.eventually_ne one_ne_zero] with n hn
    intro h0; apply hn; rw [MO50671.T_apply, h0, div_zero]
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hD
  have hN0R : (0:ℝ) ≤ N0 := Nat.cast_nonneg N0
  have hE : (0:ℝ) ≤ 8 * C' * Real.exp 2 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt ((N0:ℝ) + 8 * C' * Real.exp 2 + 1)
  have hm1 : 1 ≤ m := by
    have : (1:ℝ) < m := by linarith
    exact_mod_cast this.le
  have hmN : N0 ≤ m^6 := by
    have : (N0:ℝ) < m := by linarith
    have : N0 < m := by exact_mod_cast this
    exact this.le.trans (Nat.le_self_pow (by norm_num) m)
  have hDn := hN0 (m^6) hmN
  have hL := MO50671.L_bound m hm1
  have hDb := MO50671.D_bound m hm1
  let φn : MO50671.E := ⟨fun y => (starRingEnd ℂ (MO50671.F y)) ^ (m^6),
    (Complex.continuous_conj.comp (MO50671.F_cont.comp continuous_subtype_val)).pow _⟩
  have hφn : ‖φn‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).2 (fun y => ?_)
    show ‖(starRingEnd ℂ (MO50671.F y)) ^ (m^6)‖ ≤ 1
    rw [norm_pow, Complex.norm_conj]
    exact pow_le_one₀ (norm_nonneg _) (MO50671.norm_F_le _)
  have h1 : ‖MO50671.T (m^6) φn‖ ≤ C' :=
    ((MO50671.T (m^6)).le_opNorm φn).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hφn).trans (hC' _))
  have h2 : MO50671.Num (m^6) φn =
      ((∫ x in (-1:ℝ)..1, ‖MO50671.F x‖ ^ (2 * m^6) : ℝ) : ℂ) := by
    unfold MO50671.Num
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [MO50671.ext, Set.projIcc_of_mem _ hx]
    show (starRingEnd ℂ (MO50671.F x)) ^ (m^6) * MO50671.F x ^ (m^6) =
      ((‖MO50671.F x‖ ^ (2 * m^6) : ℝ) : ℂ)
    rw [← mul_pow, Complex.conj_mul', pow_mul]; push_cast; ring
  have hL0 : 0 ≤ ∫ x in (-1:ℝ)..1, ‖MO50671.F x‖ ^ (2 * m^6) :=
    le_trans (by positivity) hL
  rw [MO50671.T_apply, h2, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hL0] at h1
  have hDpos : 0 < ‖MO50671.D (m^6)‖ := norm_pos_iff.2 hDn
  rw [div_le_iff₀ hDpos] at h1
  have hmR : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have h4 : 0 < (m:ℝ)^4 := by positivity
  have h3 : Real.exp (-2) / (m:ℝ)^3 ≤ C' * (8 / (m:ℝ)^4) :=
    hL.trans (h1.trans (mul_le_mul_of_nonneg_left hDb hC'0))
  have h5 : Real.exp (-2) * m ≤ 8 * C' := by
    have e1 : Real.exp (-2) / (m:ℝ)^3 = Real.exp (-2) * m / (m:ℝ)^4 := by
      field_simp
    have e2 : C' * (8 / (m:ℝ)^4) = 8 * C' / (m:ℝ)^4 := by ring
    rw [e1, e2] at h3
    exact (div_le_div_iff_of_pos_right h4).1 h3
  have h6 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  have hpos := Real.exp_pos (-2)
  have h7 : Real.exp (-2) * m > 8 * C' := by
    have : (m:ℝ) > 8 * C' * Real.exp 2 := by linarith
    calc Real.exp (-2) * m > Real.exp (-2) * (8 * C' * Real.exp 2) := by gcongr
      _ = 8 * C' * (Real.exp (-2) * Real.exp 2) := by ring
      _ = 8 * C' := by rw [h6, mul_one]
  linarith
