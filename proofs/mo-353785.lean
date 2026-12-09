import OMAStatements.S_mo_353785
import Mathlib

namespace OMA.S_mo_353785_pf

open Real Filter Topology Complex MeasureTheory
open OMA.S_mo_353785

/-- `e k x = exp(2 π i k x)` -/
noncomputable def ee (c : ℝ) (x : ℝ) : ℂ := Complex.exp (2 * π * I * c * x)

theorem int_ee_zero_one (k : ℤ) :
    ∫ x in (0:ℝ)..1, ee k x = if k = 0 then 1 else 0 := by
  unfold ee
  split_ifs with hk
  · subst hk; simp
  · have hc : (2 * π * I * (k : ℂ)) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, I_ne_zero, this]
    have h := integral_exp_mul_complex (a := 0) (b := 1) hc
    simp only [Complex.ofReal_intCast] at h ⊢
    rw [h]
    have h1 : Complex.exp (2 * π * I * k * ((1:ℝ):ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, show (2 * π * I * k : ℂ) = k * (2 * π * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]; simp

theorem exp_neg_pi_int (m : ℤ) :
    Complex.exp (-(π * I * m)) = if Even m then 1 else -1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
  · rw [if_pos (by simp)]
    rw [show -(π * I * ((2 * k : ℤ) : ℂ)) = ((-k : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  · rw [if_neg (by rw [Int.not_even_iff_odd]; exact ⟨k, rfl⟩)]
    rw [show -(π * I * ((2 * k + 1 : ℤ) : ℂ)) = ((-k : ℤ) : ℂ) * (2 * π * I) + (-(π * I)) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

theorem sqw_add_int (u : ℝ) (j : ℤ) : sqw (u + j) = sqw u := by
  unfold sqw; rw [Int.fract_add_intCast]

theorem sqw_eq_one {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) : sqw x = 1 := by
  have : Int.fract x = x := Int.fract_eq_self.mpr ⟨h0.le, by linarith⟩
  unfold sqw; rw [this, if_pos ⟨h0, h1⟩]

theorem sqw_eq_neg_one {x : ℝ} (h0 : 1 / 2 < x) (h1 : x < 1) : sqw x = -1 := by
  have : Int.fract x = x := Int.fract_eq_self.mpr ⟨by linarith, h1⟩
  unfold sqw; rw [this, if_neg (by intro h; linarith [h.2]), if_pos h0]

theorem measurable_sqw : Measurable sqw := by
  unfold sqw
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · exact (measurableSet_lt measurable_const measurable_fract).inter
      (measurableSet_lt measurable_fract measurable_const)
  · exact measurableSet_lt measurable_const measurable_fract

theorem abs_sqw_le (x : ℝ) : |sqw x| ≤ 1 := by
  unfold sqw; split_ifs <;> norm_num

theorem ee_cont (c : ℝ) : Continuous (ee c) := by
  unfold ee; fun_prop

theorem ii_ee_sqw (c : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x => ee c x * (sqw x : ℂ)) volume a b := by
  refine (intervalIntegrable_iff).mpr ?_
  refine Integrable.mono' (g := fun _ => (1:ℝ)) (integrableOn_const (by simp) (by simp)) ?_ ?_
  · exact ((ee_cont c).aestronglyMeasurable.mul
      (Complex.measurable_ofReal.comp measurable_sqw).aestronglyMeasurable).restrict
  · refine Eventually.of_forall fun x => ?_
    rw [norm_mul, show ‖ee c x‖ = 1 by unfold ee; rw [Complex.norm_exp]; simp, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_sqw_le x

/-- Fourier coefficient of the square wave. -/
noncomputable def shat (m : ℤ) : ℂ := if Odd m then 2 / (π * I * m) else 0

theorem coef_sqw (m : ℤ) :
    ∫ x in (0:ℝ)..1, ee (-m) x * (sqw x : ℂ) = shat m := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (ii_ee_sqw (-m) 0 (1/2))
    (ii_ee_sqw (-m) (1/2) 1))
  rw [← hsplit]
  have e1 : ∫ x in (0:ℝ)..1/2, ee (-m) x * (sqw x : ℂ) = ∫ x in (0:ℝ)..1/2, ee (-m) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (1/2 : ℝ)] with x hx hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    rw [sqw_eq_one hmem.1 (lt_of_le_of_ne hmem.2 hx)]; simp
  have e2 : ∫ x in (1/2:ℝ)..1, ee (-m) x * (sqw x : ℂ) = ∫ x in (1/2:ℝ)..1, -ee (-m) x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with x hx hmem
    rw [Set.uIoc_of_le (by norm_num)] at hmem
    rw [sqw_eq_neg_one hmem.1 (lt_of_le_of_ne hmem.2 hx)]; simp
  rw [e1, e2, intervalIntegral.integral_neg]
  unfold ee shat
  by_cases hm : m = 0
  · subst hm; norm_num
  have hc : (2 * π * I * ((-(m:ℝ) : ℝ) : ℂ)) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    simp [hpi, I_ne_zero, this]
  rw [integral_exp_mul_complex hc, integral_exp_mul_complex hc]
  have h1 : Complex.exp (2 * π * I * ((-(m:ℝ) : ℝ) : ℂ) * ((1:ℝ):ℂ)) = 1 := by
    rw [Complex.ofReal_one, mul_one, show (2 * π * I * ((-(m:ℝ) : ℝ) : ℂ)) = ((-m : ℤ) : ℂ) * (2 * π * I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have h2 : Complex.exp (2 * π * I * ((-(m:ℝ) : ℝ) : ℂ) * (((1:ℝ)/2 : ℝ) : ℂ)) =
      if Even m then 1 else -1 := by
    rw [← exp_neg_pi_int]; congr 1; push_cast; ring
  rw [h1, h2]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  split_ifs with he ho ho
  · exact absurd ho (Int.not_odd_iff_even.mpr he)
  · simp
  · push_cast
    field_simp
    ring
  · exact absurd (Int.not_even_iff_odd.mp he) ho

theorem ee_add (c u v : ℝ) : ee c (u + v) = ee c v * ee c u := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ee_nat (c : ℝ) (j : ℕ) : ee c j = (Complex.exp (2 * π * I * c)) ^ j := by
  unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem coef_dil (a : ℕ) (ha : 0 < a) (n : ℤ) :
    ∫ x in (0:ℝ)..1, ee (-n) x * (sqw (a * x) : ℂ) = if (a:ℤ) ∣ n then shat (n / a) else 0 := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set c : ℝ := -(n:ℝ) / a with hcdef
  set g : ℝ → ℂ := fun u => ee c u * (sqw u : ℂ) with hg
  have hga : ∀ x : ℝ, ee (-n) x * (sqw (a * x) : ℂ) = g (a * x) := by
    intro x; simp only [hg, ee]; congr 2; rw [hcdef]; push_cast; field_simp
  simp_rw [hga]
  rw [intervalIntegral.integral_comp_mul_left (fun x => g x) ha', mul_zero, mul_one]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
    (a := fun j : ℕ => (j : ℝ)) (n := a) (fun k _ => ii_ee_sqw c _ _)
  simp only [Nat.cast_zero] at hsum
  rw [← hsum]
  have hj : ∀ j : ℕ, ∫ x in (j:ℝ)..((j + 1 : ℕ) : ℝ), g x = ee c j * ∫ x in (0:ℝ)..1, g x := by
    intro j
    have := intervalIntegral.integral_comp_add_right (fun x => g x) (a := 0) (b := 1) (j : ℝ)
    rw [zero_add, show (1:ℝ) + j = ((j + 1 : ℕ) : ℝ) by push_cast; ring] at this
    rw [← this, ← intervalIntegral.integral_const_mul]
    congr 1; ext x
    simp only [hg]
    rw [ee_add, show ((j:ℝ)) = ((j:ℤ):ℝ) by simp, sqw_add_int]
    ring
  simp_rw [hj]
  rw [← Finset.sum_mul]
  simp_rw [ee_nat]
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have hq : ((a:ℤ) * q) / (a:ℤ) = q := by
      rw [Int.mul_ediv_cancel_left]; exact_mod_cast ha.ne'
    rw [hq]
    have hc : c = -(q:ℝ) := by rw [hcdef]; push_cast; field_simp
    have h1 : Complex.exp (2 * π * I * c) = 1 := by
      rw [hc, show (2 * π * I * (((-(q:ℝ)):ℝ):ℂ)) = ((-q : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [h1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hJ : ∫ x in (0:ℝ)..1, g x = shat q := by
      rw [← coef_sqw q]; simp only [hg, hc]
    rw [hJ, Complex.real_smul]
    push_cast
    field_simp
  · have hz1 : Complex.exp (2 * π * I * c) ≠ 1 := by
      intro h
      rw [Complex.exp_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      have hpi : (2 * π * I : ℂ) ≠ 0 := by
        have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        simp [this, I_ne_zero]
      have hk2 : ((c : ℝ) : ℂ) = (k : ℂ) := by
        have := hk
        rw [show (2 * π * I * (c:ℂ)) = (c:ℂ) * (2 * π * I) by ring] at this
        exact mul_right_cancel₀ hpi this
      have hk3 : c = (k : ℝ) := by exact_mod_cast hk2
      apply hdiv
      refine ⟨-k, ?_⟩
      rw [hcdef] at hk3
      have : (n : ℝ) = (a : ℝ) * (-(k:ℝ)) := by field_simp at hk3; linarith
      exact_mod_cast this
    have hza : Complex.exp (2 * π * I * c) ^ a = 1 := by
      rw [← Complex.exp_nat_mul, show ((a:ℂ) * (2 * π * I * (c:ℂ))) = ((-n : ℤ) : ℂ) * (2 * π * I) by
        rw [hcdef]; push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [geom_sum_eq hz1, hza, sub_self, zero_div, zero_mul, smul_zero]

theorem ii_ee_bdd (c : ℝ) {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C)
    (a b : ℝ) : IntervalIntegrable (fun x => ee c x * (g x : ℂ)) volume a b := by
  refine (intervalIntegrable_iff).mpr ?_
  refine Integrable.mono' (g := fun _ => C) (integrableOn_const (by simp) (by simp)) ?_ ?_
  · exact ((ee_cont c).aestronglyMeasurable.mul
      (Complex.measurable_ofReal.comp hg).aestronglyMeasurable).restrict
  · refine Eventually.of_forall fun x => ?_
    rw [norm_mul, show ‖ee c x‖ = 1 by unfold ee; rw [Complex.norm_exp]; simp, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact hC x

theorem coef_sin (n : ℤ) :
    ∫ x in (0:ℝ)..1, ee (-n) x * ((Real.sin (2 * π * x) : ℝ) : ℂ) =
      (I / 2) * ((if n = -1 then 1 else 0) - (if n = 1 then 1 else 0)) := by
  have h : ∀ x : ℝ, ee (-n) x * ((Real.sin (2 * π * x) : ℝ) : ℂ) =
      (I / 2) * (ee ((-n - 1 : ℤ) : ℝ) x - ee ((-n + 1 : ℤ) : ℝ) x) := by
    intro x
    rw [Complex.ofReal_sin, Complex.sin]
    unfold ee
    have e1 : Complex.exp (2 * π * I * (((-n - 1 : ℤ) : ℝ) : ℂ) * x) =
        Complex.exp (2 * π * I * (((-n : ℝ)) : ℂ) * x) * Complex.exp (-(((2 * π * x : ℝ)) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (2 * π * I * (((-n + 1 : ℤ) : ℝ) : ℂ) * x) =
        Complex.exp (2 * π * I * (((-n : ℝ)) : ℂ) * x) * Complex.exp ((((2 * π * x : ℝ)) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    ((ee_cont _).intervalIntegrable _ _) ((ee_cont _).intervalIntegrable _ _),
    int_ee_zero_one, int_ee_zero_one]
  congr 2
  · by_cases hn : n = -1
    · simp [hn]
    · rw [if_neg hn, if_neg]; omega
  · by_cases hn : n = 1
    · simp [hn]
    · rw [if_neg hn, if_neg]; omega

noncomputable def cM (M : ℕ) (n : ℤ) : ℂ :=
  ∫ x in (0:ℝ)..1, ee (-n) x * ((partialSum M x - 4 / π * Real.sin (2 * π * x) : ℝ) : ℂ)

theorem measurable_term (a : ℝ) : Measurable (fun x : ℝ => sqw (a * x)) :=
  measurable_sqw.comp (measurable_const.mul measurable_id)

theorem cM_formula (M : ℕ) (n : ℤ) : cM M n =
    (∑ m ∈ Finset.range M, ((ArithmeticFunction.moebius (2 * m + 1) : ℂ) / (2 * m + 1)) *
      (if (((2 * m + 1 : ℕ)) : ℤ) ∣ n then shat (n / ((2 * m + 1 : ℕ) : ℤ)) else 0)) -
    (4 / π) * ((I / 2) * ((if n = -1 then 1 else 0) - (if n = 1 then 1 else 0))) := by
  unfold cM partialSum
  have h : ∀ x : ℝ, ee (-n) x * (((∑ m ∈ Finset.range M,
      (ArithmeticFunction.moebius (2 * m + 1) : ℝ) * sqw ((2 * m + 1 : ℝ) * x) / (2 * m + 1)) -
        4 / π * Real.sin (2 * π * x) : ℝ) : ℂ) =
      (∑ m ∈ Finset.range M, ((ArithmeticFunction.moebius (2 * m + 1) : ℂ) / (2 * m + 1)) *
        (ee (-n) x * ((sqw (((2 * m + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ))) -
      (4 / π) * (ee (-n) x * ((Real.sin (2 * π * x) : ℝ) : ℂ)) := by
    intro x
    push_cast
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      ring
    · ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_finsetSum,
    intervalIntegral.integral_const_mul]
  · congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_const_mul, coef_dil (2 * m + 1) (by omega)]
    · rw [coef_sin]
  · intro m _
    exact (ii_ee_bdd _ (measurable_term _) 1 (fun x => abs_sqw_le _) 0 1).const_mul _
  · have := IntervalIntegrable.sum (Finset.range M) (fun m _ =>
      (ii_ee_bdd (-n : ℝ) (measurable_term (((2 * m + 1 : ℕ) : ℝ))) 1 (fun x => abs_sqw_le _) 0 1).const_mul
        ((ArithmeticFunction.moebius (2 * m + 1) : ℂ) / (2 * m + 1)))
    rw [Finset.sum_fn] at this
    exact this
  · exact (ii_ee_bdd _ (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable
      1 (fun x => Real.abs_sin_le_one _) 0 1).const_mul _

noncomputable def D (M : ℕ) (n : ℤ) : ℤ :=
  ∑ m ∈ Finset.range M,
    if ((2 * m + 1 : ℕ) : ℤ) ∣ n ∧ Odd (n / ((2 * m + 1 : ℕ) : ℤ)) then
      (ArithmeticFunction.moebius (2 * m + 1) : ℤ) else 0

theorem T_eq (M : ℕ) (n : ℤ) (hn : n ≠ 0) :
    (∑ m ∈ Finset.range M, ((ArithmeticFunction.moebius (2 * m + 1) : ℂ) / (2 * m + 1)) *
      (if (((2 * m + 1 : ℕ)) : ℤ) ∣ n then shat (n / ((2 * m + 1 : ℕ) : ℤ)) else 0)) =
    2 / (π * I * n) * (D M n : ℂ) := by
  unfold D
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have ha : (2 * (m : ℂ) + 1) ≠ 0 := by
    have : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 1 ≠ 0)
    simpa using this
  by_cases hd : ((2 * m + 1 : ℕ) : ℤ) ∣ n
  · obtain ⟨q, hq⟩ := hd
    have hq' : n / ((2 * m + 1 : ℕ) : ℤ) = q := by
      rw [hq, Int.mul_ediv_cancel_left]; omega
    have hnq : (n : ℂ) = (2 * m + 1) * q := by rw [hq]; push_cast; ring
    rw [if_pos ⟨q, hq⟩, hq']
    unfold shat
    by_cases ho : Odd q
    · rw [if_pos ho, if_pos ⟨⟨q, hq⟩, ho⟩]
      have hqC : (q : ℂ) ≠ 0 := by
        intro h; apply hnC; rw [hnq, h, mul_zero]
      rw [hnq]
      field_simp
    · rw [if_neg ho, if_neg (fun h => ho h.2)]; simp
  · rw [if_neg hd, if_neg (fun h => hd h.1)]; simp

theorem sum_moebius_divisors (N : ℕ) :
    ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℤ) = if N = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f N) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

theorem D_small (M : ℕ) (n : ℤ) (hn : n ≠ 0) (hlt : n.natAbs < 2 * M) :
    D M n = if n = 1 ∨ n = -1 then 1 else 0 := by
  unfold D
  rcases Int.even_or_odd n with he | ho
  · rw [Finset.sum_eq_zero, if_neg]
    · rintro (rfl | rfl) <;> simp at he
    · intro m _
      rw [if_neg]
      rintro ⟨⟨q, hq⟩, hodd⟩
      have hq' : n / ((2 * m + 1 : ℕ) : ℤ) = q := by
        rw [hq, Int.mul_ediv_cancel_left]; omega
      rw [hq'] at hodd
      have : Odd n := by
        rw [hq]; exact Odd.mul (by push_cast; exact ⟨m, by ring⟩) hodd
      exact (Int.not_even_iff_odd.mpr this) he
  · set N := n.natAbs with hN
    have hNodd : Odd N := by rw [hN]; exact Int.natAbs_odd.mpr ho
    have key : ∀ m : ℕ, (((2 * m + 1 : ℕ) : ℤ) ∣ n ∧ Odd (n / ((2 * m + 1 : ℕ) : ℤ))) ↔
        (2 * m + 1) ∣ N := by
      intro m
      constructor
      · rintro ⟨h, -⟩; rw [hN]; exact Int.natCast_dvd.mp h
      · intro h
        have h' : ((2 * m + 1 : ℕ) : ℤ) ∣ n := Int.natCast_dvd.mpr h
        refine ⟨h', ?_⟩
        obtain ⟨q, hq⟩ := h'
        have hq' : n / ((2 * m + 1 : ℕ) : ℤ) = q := by
          rw [hq, Int.mul_ediv_cancel_left]; omega
        rw [hq']
        rw [hq] at ho
        exact (Int.odd_mul.mp ho).2
    simp_rw [key]
    rw [← Finset.sum_filter]
    have himg : ((Finset.range M).filter (fun m => (2 * m + 1) ∣ N)).image (fun m => 2 * m + 1) =
        N.divisors := by
      ext d
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      constructor
      · rintro ⟨m, ⟨-, hm⟩, rfl⟩
        exact ⟨hm, by rw [hN]; omega⟩
      · rintro ⟨hd, hN0⟩
        have hdodd : Odd d := Odd.of_dvd_nat hNodd hd
        obtain ⟨m, rfl⟩ := hdodd
        refine ⟨m, ⟨?_, hd⟩, by ring⟩
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hd
        omega
    have hsum := Finset.sum_image (s := (Finset.range M).filter (fun m => (2 * m + 1) ∣ N))
      (f := fun d => (ArithmeticFunction.moebius d : ℤ)) (g := fun m => 2 * m + 1)
      (fun x _ y _ h => by simp only at h; omega)
    rw [himg, sum_moebius_divisors] at hsum
    rw [← hsum]
    congr 1
    apply propext
    rw [hN]
    omega

theorem D_bound (M : ℕ) (n : ℤ) (hn : n ≠ 0) : |(D M n : ℝ)| ≤ (n.natAbs.divisors.card : ℝ) := by
  unfold D
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ m ∈ Finset.range M, |(if ((2 * m + 1 : ℕ) : ℤ) ∣ n ∧ Odd (n / ((2 * m + 1 : ℕ) : ℤ)) then
      ((ArithmeticFunction.moebius (2 * m + 1) : ℤ) : ℝ) else 0)| ≤
      if (2 * m + 1) ∣ n.natAbs then 1 else 0 := by
    intro m _
    split_ifs with h h'
    · have := ArithmeticFunction.abs_moebius_le_one (n := 2 * m + 1)
      exact_mod_cast this
    · exact absurd (Int.natCast_dvd.mp h.1) h'
    · simp
    · simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((Finset.range M).filter (fun m => (2 * m + 1) ∣ n.natAbs)).card ≤ n.natAbs.divisors.card := by
    apply Finset.card_le_card_of_injOn (fun m => 2 * m + 1)
    · intro m hm
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hm
      simp only [Finset.mem_coe, Nat.mem_divisors]
      exact ⟨hm.2, by omega⟩
    · intro x _ y _ h; simp only at h; omega
  exact_mod_cast this

theorem cM_zero (M : ℕ) : cM M 0 = 0 := by
  rw [cM_formula]
  have : ∀ m ∈ Finset.range M, ((ArithmeticFunction.moebius (2 * m + 1) : ℂ) / (2 * m + 1)) *
      (if (((2 * m + 1 : ℕ)) : ℤ) ∣ (0:ℤ) then shat ((0:ℤ) / ((2 * m + 1 : ℕ) : ℤ)) else 0) = 0 := by
    intro m _
    rw [if_pos (dvd_zero _), Int.zero_ediv]
    simp [shat]
  rw [Finset.sum_eq_zero this]
  simp

theorem cM_small (M : ℕ) (n : ℤ) (hn : n ≠ 0) (hlt : n.natAbs < 2 * M) : cM M n = 0 := by
  rw [cM_formula, T_eq M n hn, D_small M n hn hlt]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases h1 : n = 1
  · subst h1
    rw [if_pos (Or.inl rfl), if_pos rfl, if_neg (by omega)]
    push_cast
    field_simp
    rw [Complex.I_sq]; ring
  by_cases h2 : n = -1
  · subst h2
    rw [if_pos (Or.inr rfl), if_pos rfl, if_neg (by omega)]
    push_cast
    field_simp
    rw [Complex.I_sq]; ring
  · rw [if_neg (by tauto), if_neg h1, if_neg h2]
    simp

theorem cM_bound (M : ℕ) (hM : 1 ≤ M) (n : ℤ) (hn : n ≠ 0) :
    ‖cM M n‖ ≤ 2 * (n.natAbs.divisors.card : ℝ) / (π * n.natAbs) := by
  have hN : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  have hrhs : 0 ≤ 2 * (n.natAbs.divisors.card : ℝ) / (π * n.natAbs) := by positivity
  by_cases hlt : n.natAbs < 2 * M
  · rw [cM_small M n hn hlt, norm_zero]; exact hrhs
  have h1 : n ≠ 1 := by intro h; subst h; simp at hlt; omega
  have h2 : n ≠ -1 := by intro h; subst h; simp at hlt; omega
  rw [cM_formula, T_eq M n hn, if_neg h1, if_neg h2]
  simp only [sub_self, mul_zero, sub_zero]
  rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Complex.norm_intCast, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  have hb := D_bound M n hn
  have : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [this, show ‖((D M n : ℤ) : ℂ)‖ = |((D M n : ℤ) : ℝ)| by rw [Complex.norm_intCast]]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem card_divisors_le_two_sqrt (N : ℕ) : (N.divisors.card : ℝ) ≤ 2 * Real.sqrt N := by
  have key : N.divisors.card ≤ 2 * Nat.sqrt N := by
    rw [← Finset.card_filter_add_card_filter_not (s := N.divisors) (fun d => d * d ≤ N)]
    have h1 : (N.divisors.filter (fun d => d * d ≤ N)).card ≤ Nat.sqrt N := by
      have hsub : N.divisors.filter (fun d => d * d ≤ N) ⊆ Finset.Icc 1 (Nat.sqrt N) := by
        intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        simp only [Finset.mem_Icc]
        refine ⟨Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2), Nat.le_sqrt.mpr hd.2⟩
      have := Finset.card_le_card hsub
      simpa using this
    have h2 : (N.divisors.filter (fun d => ¬ d * d ≤ N)).card ≤
        (N.divisors.filter (fun d => d * d ≤ N)).card := by
      apply Finset.card_le_card_of_injOn (fun d => N / d)
      · intro d hd
        simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hd
        simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq]
        obtain ⟨⟨hdN, hN0⟩, hdd⟩ := hd
        refine ⟨⟨Nat.div_dvd_of_dvd hdN, hN0⟩, ?_⟩
        have hNd : d * (N / d) = N := Nat.mul_div_cancel' hdN
        have hlt : N / d < d := by
          by_contra hc
          push Not at hc
          apply hdd
          calc d * d ≤ d * (N / d) := Nat.mul_le_mul_left _ hc
            _ = N := hNd
        calc N / d * (N / d) ≤ d * (N / d) := Nat.mul_le_mul_right _ hlt.le
          _ = N := hNd
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq] at hx hy
        simp only at hxy
        rw [← Nat.div_div_self hx.1.1 hx.1.2, hxy, Nat.div_div_self hy.1.1 hy.1.2]
    omega
  have h3 : ((2 * Nat.sqrt N : ℕ) : ℝ) ≤ 2 * Real.sqrt N := by
    push_cast
    linarith [Real.nat_sqrt_le_real_sqrt (a := N)]
  exact le_trans (by exact_mod_cast key) h3

noncomputable def gz : ArithmeticFunction ℂ := (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)

theorem gz_apply (N : ℕ) : gz N = (N.divisors.card : ℂ) := by
  unfold gz
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply,
    if_neg (Nat.ne_of_gt (Nat.pos_of_mem_divisors hi))]

theorem summable_gz : Summable (fun N : ℕ => ‖LSeries.term (fun n => gz n) (3/2 : ℂ) N‖) := by
  have hz : LSeriesSummable (fun n => ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)) (3/2 : ℂ) := by
    have := (ArithmeticFunction.LSeriesSummable_zeta_iff (s := (3/2 : ℂ))).mpr (by norm_num)
    refine (LSeriesSummable_congr _ fun {n} _ => ?_).mp this
    rw [ArithmeticFunction.natCoe_apply]
  exact summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_mul hz hz)

theorem norm_term_gz (N : ℕ) (hN : N ≠ 0) :
    ‖LSeries.term (fun n => gz n) (3/2 : ℂ) N‖ = (N.divisors.card : ℝ) / (N : ℝ) ^ ((3:ℝ)/2) := by
  rw [LSeries.norm_term_eq, if_neg hN, gz_apply, Complex.norm_natCast]
  norm_num

noncomputable def bnd (n : ℤ) : ℝ := 8 / π ^ 2 * ‖LSeries.term (fun n => gz n) (3/2 : ℂ) n.natAbs‖

theorem summable_bnd : Summable bnd := by
  apply Summable.of_nat_of_neg_add_one
  · simp only [bnd, Int.natAbs_natCast]
    exact summable_gz.mul_left _
  · have h := (summable_nat_add_iff 1).mpr summable_gz
    have h2 := h.mul_left (8 / π ^ 2)
    refine h2.congr fun n => ?_
    simp only [bnd]
    congr 3

theorem sq_le_bnd (M : ℕ) (hM : 1 ≤ M) (n : ℤ) : ‖cM M n‖ ^ 2 ≤ bnd n := by
  have hb0 : 0 ≤ bnd n := by unfold bnd; positivity
  by_cases hn : n = 0
  · subst hn; rw [cM_zero, norm_zero]; simpa using hb0
  have hb := cM_bound M hM n hn
  set N := n.natAbs with hNdef
  have hN : N ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hNpos : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  unfold bnd
  rw [← hNdef, norm_term_gz N hN]
  set sN := (N.divisors.card : ℝ)
  have hs0 : 0 ≤ sN := by positivity
  have hs := card_divisors_le_two_sqrt N
  set r := Real.sqrt N with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hNpos
  have hrr : r * r = N := Real.mul_self_sqrt hNpos.le
  have hpow : (N : ℝ) ^ ((3:ℝ)/2) = N * r := by
    rw [show ((3:ℝ)/2) = 1 + 1/2 by norm_num, Real.rpow_add hNpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpow]
  have h0 : 0 ≤ ‖cM M n‖ := norm_nonneg _
  calc ‖cM M n‖ ^ 2 ≤ (2 * sN / (π * N)) ^ 2 := by gcongr
    _ ≤ 8 / π ^ 2 * (sN / (N * r)) := by
      have hpi := Real.pi_pos
      rw [div_pow, ← hrr]
      rw [div_le_iff₀ (by positivity)]
      rw [show 8 / π ^ 2 * (sN / (r * r * r)) * (π * (r * r)) ^ 2 = 8 * sN * r by
        field_simp]
      nlinarith [mul_le_mul_of_nonneg_left hs hs0]

theorem integrable_E (M : ℕ) : MemLp (fun x : ℝ => (((partialSum M x - 4 / π * Real.sin (2 * π * x)) : ℝ) : ℂ)) 2
    (volume.restrict (Set.Ioc (0:ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0:ℝ) 1)) := ⟨by simp⟩
  have hmeas : Measurable (fun x => partialSum M x) := by
    unfold partialSum
    exact Finset.measurable_sum _ fun m _ => (measurable_const.mul (measurable_term _)).div_const _
  refine MemLp.of_bound (C := M + 4 / π) ?_ ?_
  · exact (Complex.measurable_ofReal.comp (hmeas.sub (measurable_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable))).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 : |partialSum M x| ≤ M := by
      unfold partialSum
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ m ∈ Finset.range M, |(ArithmeticFunction.moebius (2 * m + 1) : ℝ) *
          sqw ((2 * m + 1 : ℝ) * x) / (2 * m + 1)| ≤ 1 := by
        intro m _
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * m + 1)]
        rw [div_le_one (by positivity)]
        have hmu : |(ArithmeticFunction.moebius (2 * m + 1) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have := abs_sqw_le ((2 * m + 1 : ℝ) * x)
        have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith [abs_nonneg ((ArithmeticFunction.moebius (2 * m + 1) : ℝ)),
          abs_nonneg (sqw ((2 * m + 1 : ℝ) * x))]
      refine (Finset.sum_le_sum this).trans ?_
      simp
    have h2 : |4 / π * Real.sin (2 * π * x)| ≤ 4 / π := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 / π)]
      have := Real.abs_sin_le_one (2 * π * x)
      have : 0 < 4 / π := by positivity
      nlinarith
    calc |partialSum M x - 4 / π * Real.sin (2 * π * x)|
        ≤ |partialSum M x| + |4 / π * Real.sin (2 * π * x)| := abs_sub _ _
      _ ≤ M + 4 / π := add_le_add h1 h2

theorem parseval (M : ℕ) :
    ∫ x in (0 : ℝ)..1, (partialSum M x - 4 / π * Real.sin (2 * π * x)) ^ 2 =
      ∑' n : ℤ, ‖cM M n‖ ^ 2 := by
  have h := tsum_sq_fourierCoeffOn (zero_lt_one' ℝ) (integrable_E M)
  have hcoef : ∀ n : ℤ, fourierCoeffOn (zero_lt_one' ℝ)
      (fun x : ℝ => (((partialSum M x - 4 / π * Real.sin (2 * π * x)) : ℝ) : ℂ)) n = cM M n := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    unfold cM
    simp only [sub_zero, div_one, one_smul]
    congr 1
    ext x
    rw [fourier_coe_apply]
    unfold ee
    congr 2
    push_cast
    ring
  simp_rw [hcoef] at h
  rw [h]
  simp only [sub_zero, inv_one, one_smul]
  congr 1
  ext x
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

end OMA.S_mo_353785_pf

open OMA.S_mo_353785 OMA.S_mo_353785_pf Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_353785.main := by
  simp_rw [parseval]
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (M : ℕ) (n : ℤ) => ‖cM M n‖ ^ 2) (g := fun _ => (0:ℝ)) (bound := bnd) summable_bnd
    (fun n => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (n.natAbs + 1)] with M hM
      by_cases hn : n = 0
      · subst hn; rw [cM_zero, norm_zero]; norm_num
      · rw [cM_small M n hn (by omega), norm_zero]; norm_num)
    (by
      filter_upwards [eventually_ge_atTop 1] with M hM n
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact sq_le_bnd M hM n)
  simpa using h
