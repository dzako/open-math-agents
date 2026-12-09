import OMAStatements.S_mo_474428

open MeasureTheory

private noncomputable def pochCoeff (y : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (1 - y) / (n.factorial : ℝ)

private lemma pochCoeff_succ (y : ℝ) (n : ℕ) :
    pochCoeff y (n + 1) = pochCoeff y n * (n + 1 - y) / (n + 1 : ℝ) := by
  unfold pochCoeff
  rw [ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  have h1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma summable_abs_pochCoeff_div (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℕ => |pochCoeff y n| / (n + 1 : ℝ)) := by
  let N : ℕ := Nat.ceil y
  have hN : y ≤ (N : ℝ) := Nat.le_ceil y
  have hshift : Summable (fun k : ℕ => |pochCoeff y (N + k)| / ((N + k : ℕ) + 1 : ℝ)) := by
    refine summable_of_sum_range_le (c := |pochCoeff y N| / y) (fun k => by positivity) ?_
    intro K
    have hstep : ∀ k : ℕ,
        |pochCoeff y (N + k)| / ((N + k : ℕ) + 1 : ℝ) =
          (|pochCoeff y (N + k)| - |pochCoeff y (N + (k + 1))|) / y := by
      intro k
      have hpos1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) + 1 - y := by
        push_cast; linarith
      have hpos2 : (0 : ℝ) < ((N + k : ℕ) : ℝ) + 1 := by positivity
      have hrec : |pochCoeff y (N + (k + 1))| =
          |pochCoeff y (N + k)| * (((N + k : ℕ) : ℝ) + 1 - y) / (((N + k : ℕ) : ℝ) + 1) := by
        rw [show N + (k + 1) = (N + k) + 1 by omega, pochCoeff_succ, abs_div, abs_mul,
            abs_of_pos hpos1, abs_of_pos hpos2]
      rw [hrec]
      field_simp [hy.ne', hpos2.ne']
      ring
    have hsum : ∑ k ∈ Finset.range K, |pochCoeff y (N + k)| / ((N + k : ℕ) + 1 : ℝ) =
        (|pochCoeff y N| - |pochCoeff y (N + K)|) / y := by
      simp_rw [hstep, ← Finset.sum_div]
      congr 1
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [hsum]
    have hnn : (0 : ℝ) ≤ |pochCoeff y (N + K)| := abs_nonneg _
    exact div_le_div_of_nonneg_right (by linarith) hy.le
  rw [← summable_nat_add_iff N]
  simpa [add_comm] using hshift

private lemma descPochhammer_smeval_eq_ascPochhammer (a : ℂ) (n : ℕ) :
    (descPochhammer ℤ n).smeval (a + n - 1) = (ascPochhammer ℂ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_left, ascPochhammer_succ_eval]
    simp only [Polynomial.smeval_mul, Polynomial.smeval_X, Polynomial.smeval_comp,
      Polynomial.smeval_sub, Polynomial.smeval_one, pow_one, pow_zero, one_smul]
    rw [show a + ↑(n + 1) - 1 - 1 = a + n - 1 by push_cast; ring, ih]
    push_cast
    ring

private lemma ring_choose_eq_pochCoeff (y : ℝ) (n : ℕ) :
    Ring.choose ((1 - (y : ℂ)) + n - 1) n = (pochCoeff y n : ℂ) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose ((1 - (y : ℂ)) + n - 1) n
  rw [nsmul_eq_mul, descPochhammer_smeval_eq_ascPochhammer] at h1
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : Ring.choose ((1 - (y : ℂ)) + n - 1) n =
      (ascPochhammer ℂ n).eval (1 - (y : ℂ)) / (n.factorial : ℂ) := by
    rw [eq_div_iff hfac, mul_comm]
    exact h1.symm
  rw [h2]
  unfold pochCoeff
  push_cast
  congr 1
  have hmap : (ascPochhammer ℝ n).map (Complex.ofRealHom) = ascPochhammer ℂ n := by
    induction n with
    | zero => simp
    | succ n _ =>
      simp [ascPochhammer_succ_right]
  rw [← hmap, Polynomial.eval_map]
  have : (1 - (y : ℂ)) = Complex.ofRealHom (1 - y) := by simp
  rw [this, Polynomial.eval₂_hom]
  rfl

private lemma hasSum_binomial_one_sub (y : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasSum (fun n : ℕ => (pochCoeff y n : ℂ) * (t : ℂ) ^ n)
      (((1 - t : ℝ) : ℂ) ^ ((y : ℂ) - 1)) := by
  have hps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (1 - (y : ℂ))
  have hmem : (t : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one]
    have hnorm : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact ht1
    rw [enorm_eq_nnnorm]
    exact_mod_cast hnorm
  have hsum := hps.hasSum hmem
  have hrhs : (1 : ℂ) / (1 - (0 + (t : ℂ))) ^ (1 - (y : ℂ)) =
      ((1 - t : ℝ) : ℂ) ^ ((y : ℂ) - 1) := by
    rw [zero_add, one_div, ← Complex.cpow_neg]
    push_cast
    congr 1
    ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n => ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, ring_choose_eq_pochCoeff]

theorem OMA.solution : type_of% @OMA.S_mo_474428.main := by
  intro x y hx hy
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℕ → ℝ → ℂ := fun n t => (pochCoeff y n : ℂ) * (t : ℂ) ^ (x + n - 1)
  have hre : ∀ n : ℕ, 0 < (x + n).re := fun n => by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := by
    intro n
    have hconv := Complex.betaIntegral_convergent (hre n) (by norm_num : (0 : ℝ) < (1 : ℂ).re)
    have hconv' : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (x + n - 1)) volume 0 1 := by
      simpa [sub_self, Complex.cpow_zero, mul_one] using hconv
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp (hconv'.const_mul _)
  have hF_int_eq : ∀ n : ℕ, ∫ t, F n t ∂μ =
      (((ascPochhammer ℝ n).eval (1 - y) : ℝ) : ℂ) / ((n.factorial : ℂ) * (x + n)) := by
    intro n
    have h1 : ∫ t, F n t ∂μ =
        (pochCoeff y n : ℂ) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (x + n - 1) := by
      dsimp only [μ, F]
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_const_mul]
    have hbeta : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (x + n - 1) = 1 / (x + n) := by
      have h := Complex.betaIntegral_eval_one_right (hre n)
      simpa [Complex.betaIntegral, sub_self, Complex.cpow_zero, mul_one] using h
    rw [h1, hbeta]
    unfold pochCoeff
    push_cast
    rw [div_mul_div_comm, mul_one]
  have hF_norm_eq : ∀ n : ℕ, ∫ t, ‖F n t‖ ∂μ = |pochCoeff y n| / (x.re + n) := by
    intro n
    have hcongr : Set.EqOn (fun t : ℝ => ‖F n t‖)
        (fun t : ℝ => |pochCoeff y n| * t ^ (x.re + n - 1)) (Set.Ioc 0 1) := by
      intro t ht
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    have h1 : ∫ t, ‖F n t‖ ∂μ =
        |pochCoeff y n| * ∫ t in (0 : ℝ)..1, t ^ (x.re + n - 1) := by
      dsimp only [μ]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_const_mul]
    rw [h1, integral_rpow (Or.inl (by linarith)), show x.re + n - 1 + 1 = x.re + n by ring]
    have hne : x.re + n ≠ 0 := by linarith
    rw [Real.zero_rpow hne, Real.one_rpow, sub_zero]
    ring
  have hF_sum : Summable (fun n : ℕ => ∫ t, ‖F n t‖ ∂μ) := by
    simp_rw [hF_norm_eq]
    have hbase := summable_abs_pochCoeff_div y hy
    let C : ℝ := max (1 / x.re) 2
    have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ (hbase.mul_left C)
    intro n
    have hden : 0 < x.re + n := by linarith
    have hbound : (n + 1 : ℝ) ≤ C * (x.re + n) := by
      by_cases hn : n = 0
      · subst hn
        simp only [Nat.cast_zero, zero_add, add_zero]
        have : 1 / x.re ≤ C := le_max_left _ _
        calc (1 : ℝ) = (1 / x.re) * x.re := by field_simp [hx.ne']
          _ ≤ C * x.re := mul_le_mul_of_nonneg_right this hx.le
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have h2 : (2 : ℝ) ≤ C := le_max_right _ _
        nlinarith
    have h1 : |pochCoeff y n| * (n + 1 : ℝ) ≤ C * |pochCoeff y n| * (x.re + n) := by
      have habs : 0 ≤ |pochCoeff y n| := abs_nonneg _
      nlinarith
    rw [div_le_iff₀ hden]
    have h2 : (n + 1 : ℝ) > 0 := by positivity
    calc |pochCoeff y n|
        = (|pochCoeff y n| * (n + 1 : ℝ)) / (n + 1 : ℝ) := by field_simp [h2.ne']
      _ ≤ (C * |pochCoeff y n| * (x.re + n)) / (n + 1 : ℝ) :=
          div_le_div_of_nonneg_right h1 h2.le
      _ = C * (|pochCoeff y n| / (n + 1 : ℝ)) * (x.re + n) := by ring
  have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum_ae : (fun t : ℝ => ∑' n, F n t) =ᵐ[μ]
      (fun t : ℝ => (t : ℂ) ^ (x - 1) * ((1 - t : ℝ) : ℂ) ^ ((y : ℂ) - 1)) := by
    have hIoo : ∀ᵐ t ∂μ, t ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [μ]
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hnull : ∀ᵐ t ∂volume, t ∉ ({(1 : ℝ)} : Set ℝ) := by
        rw [ae_iff]
        simp
      filter_upwards [hnull] with t ht hIoc
      exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ht⟩
    filter_upwards [hIoo] with t ⟨ht0, ht1⟩
    have hbin := (hasSum_binomial_one_sub y ht0 ht1).mul_left ((t : ℂ) ^ (x - 1))
    have hEq : (fun n : ℕ => (t : ℂ) ^ (x - 1) * ((pochCoeff y n : ℂ) * (t : ℂ) ^ n)) =
        fun n : ℕ => F n t := by
      ext n
      dsimp only [F]
      have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hpow : (t : ℂ) ^ (x - 1) * (t : ℂ) ^ n = (t : ℂ) ^ (x + n - 1) := by
        rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ htne]
        congr 1
        ring
      rw [← hpow]
      ring
    rw [hEq] at hbin
    exact hbin.tsum_eq
  have hint_eq : ∫ t, (∑' n, F n t) ∂μ =
      Complex.Gamma x * Complex.Gamma y / Complex.Gamma (x + y) := by
    rw [integral_congr_ae htsum_ae]
    dsimp only [μ]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hbeta := Complex.betaIntegral_eq_Gamma_mul_div x (y : ℂ) hx (by simpa using hy)
    simpa [Complex.betaIntegral] using hbeta
  rw [hint_eq] at hhas
  exact hhas.congr_fun fun n => (hF_int_eq n).symm
