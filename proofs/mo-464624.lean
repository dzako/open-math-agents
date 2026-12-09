import OMAStatements.S_mo_464624
import Mathlib

open Real intervalIntegral OMA.S_mo_464624

namespace E10

lemma kcont : Continuous kernel := by
  unfold kernel
  have h1 : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
  have h2 : Continuous fun x : ℝ => (1 - x) * Real.log (1 - x) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_exp.comp (h1.add h2))

noncomputable def J (q : ℕ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..1, y^q * kernel (x*y)

noncomputable def G (q : ℕ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, t^q * kernel t

lemma Jcont (q : ℕ) : Continuous (J q) := by
  unfold J
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (continuous_snd.pow q).mul (kcont.comp (continuous_fst.mul continuous_snd))

lemma JG (q : ℕ) (x : ℝ) (hx : x ≠ 0) : x^(q+1) * J q x = G q x := by
  have h1 : J q x = (x^q)⁻¹ * ∫ y in (0:ℝ)..1, (fun t => t^q * kernel t) (x*y) := by
    rw [J, ← intervalIntegral.integral_const_mul]
    congr 1; ext y; simp only; rw [mul_pow]; field_simp
  rw [h1, intervalIntegral.integral_comp_mul_left (fun t => t^q * kernel t) hx]
  simp only [mul_zero, mul_one, smul_eq_mul, G]
  field_simp
  ring

lemma Gderiv (q : ℕ) (x : ℝ) : HasDerivAt (G q) (x^q * kernel x) x := by
  have hc : Continuous fun t : ℝ => t^q * kernel t := (continuous_pow q).mul kcont
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma Jderiv (q : ℕ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (J q) ((kernel x - (q+1) * J q x) / x) x := by
  have hd : HasDerivAt (fun y => G q y / y^(q+1))
      ((x^q * kernel x * x^(q+1) - G q x * ((q+1:ℕ) * x^q)) / (x^(q+1))^2) x := by
    have := HasDerivAt.div (c := fun y => G q y) (Gderiv q x) (hasDerivAt_pow (q+1) x) (pow_ne_zero _ hx)
    have e : (fun y => G q y / y^(q+1)) = (fun y => G q y) / (fun y => y^(q+1)) := rfl
    rw [e]
    refine this.congr_deriv ?_
    simp
  have hev : (fun y => G q y / y^(q+1)) =ᶠ[nhds x] J q := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [← JG q y hy]; field_simp
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [← JG q x hx]; push_cast; field_simp; ring

lemma mixed_eq (p q : ℕ) : mixed p q = ∫ x in (0:ℝ)..1, x^p * J q x := by
  unfold mixed J
  congr 1; ext x
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext y; ring

lemma part1 (p q : ℕ) (hpq : p ≠ q) : mixed p q = divided p q := by
  have hne : (p:ℝ) - q ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq)
  rw [mixed_eq]
  set Φ : ℝ → ℝ := fun x => x^(p+1) * J q x / ((p:ℝ) - q) with hΦ
  have hcont : Continuous Φ := (((continuous_pow (p+1)).mul (Jcont q)).div_const _)
  have hd : ∀ x ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt Φ (x^p * J q x + x^p * kernel x / ((p:ℝ) - q)) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have := (((hasDerivAt_pow (p+1) x).mul (Jderiv q x hx0)).div_const ((p:ℝ) - q))
    refine this.congr_deriv ?_
    push_cast; field_simp; ring
  have hint : IntervalIntegrable (fun x => x^p * J q x + x^p * kernel x / ((p:ℝ) - q))
      MeasureTheory.volume 0 1 :=
    (((continuous_pow p).mul (Jcont q)).add (((continuous_pow p).mul kcont).div_const _)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hcont.continuousOn hd hint
  have hi1 : IntervalIntegrable (fun x => x^p * J q x) MeasureTheory.volume 0 1 :=
    ((continuous_pow p).mul (Jcont q)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => x^p * kernel x / ((p:ℝ) - q)) MeasureTheory.volume 0 1 :=
    (((continuous_pow p).mul kcont).div_const _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div] at hftc
  have hJ1 : J q 1 = moment q := by simp [J, moment]
  have hM : (∫ x in (0:ℝ)..1, x^p * kernel x) = moment p := rfl
  simp only [hΦ, hJ1, hM, one_pow, one_mul, ne_eq, add_eq_zero, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, zero_mul, zero_div, sub_zero] at hftc
  unfold divided
  rw [eq_div_iff hne]
  field_simp at hftc
  linarith


lemma kernel_nonneg (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ kernel u := by
  unfold kernel
  apply mul_nonneg _ (Real.exp_pos _).le
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  nlinarith [Real.pi_pos]

-- mixed p p = - ∫ x^p K log x, with p = m+1
lemma part2_int (m : ℕ) :
    mixed (m+1) (m+1) = ∫ x in (0:ℝ)..1, x^(m+1) * kernel x * (-Real.log x) := by
  rw [mixed_eq]
  set p := m+1 with hp
  set Ψ : ℝ → ℝ := fun x => x^(p+1) * J p x * Real.log x with hΨ
  have hΨ' : Ψ = fun x => x^p * J p x * (x * Real.log x) := by
    funext x; simp only [hΨ]; ring
  have hcont : Continuous Ψ := by
    rw [hΨ']; exact ((continuous_pow p).mul (Jcont p)).mul Real.continuous_mul_log
  have hd : ∀ x ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt Ψ (x^m * kernel x * (x * Real.log x) + x^p * J p x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have := ((hasDerivAt_pow (p+1) x).mul (Jderiv p x hx0)).mul (Real.hasDerivAt_log hx0)
    refine this.congr_deriv ?_
    simp only [hp, Pi.mul_apply]; push_cast; field_simp; ring
  have hc1 : Continuous fun x : ℝ => x^m * kernel x * (x * Real.log x) :=
    ((continuous_pow m).mul kcont).mul Real.continuous_mul_log
  have hc2 : Continuous fun x : ℝ => x^p * J p x := (continuous_pow p).mul (Jcont p)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hcont.continuousOn hd ((hc1.add hc2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)] at hftc
  simp only [hΨ, Real.log_one, mul_zero, Real.log_zero] at hftc
  have e : (∫ x in (0:ℝ)..1, x^(m+1) * kernel x * (-Real.log x)) =
      -∫ x in (0:ℝ)..1, x^m * kernel x * (x * Real.log x) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext x; ring
  rw [e]; linarith

noncomputable def bb (u : ℝ) (i : ℕ) : ℝ := (1 - u^(i+1)) / ((i:ℝ)+1)

lemma diff_b (u : ℝ) (j : ℕ) : ∀ i, difference (bb u) j i = ∫ t in u..1, t^i * (1-t)^j := by
  induction j with
  | zero => intro i; simp [difference, bb, integral_pow]
  | succ j ih =>
    intro i
    simp only [difference]
    rw [ih, ih, ← intervalIntegral.integral_sub]
    · congr 1; ext t; ring
    · exact (((continuous_pow i).mul ((continuous_const.sub continuous_id).pow j))).intervalIntegrable _ _
    · exact (((continuous_pow (i+1)).mul ((continuous_const.sub continuous_id).pow j))).intervalIntegrable _ _

lemma diff_b0 (u : ℝ) (j : ℕ) : difference (bb u) j 0 = (1-u)^(j+1) / ((j:ℝ)+1) := by
  rw [diff_b]
  simp only [pow_zero, one_mul]
  rw [intervalIntegral.integral_comp_sub_left (fun t => t^j) 1, integral_pow]
  simp

lemma diff_b_cont (j : ℕ) : ∀ i, Continuous fun u => difference (bb u) j i := by
  induction j with
  | zero => intro i; simp only [difference, bb]; fun_prop
  | succ j ih => intro i; simp only [difference]; exact (ih i).sub (ih (i+1))

lemma diff_a (p j : ℕ) : ∀ i, difference (fun i => divided (p+1+i) p) j i =
    ∫ u in (0:ℝ)..1, u^p * kernel u * difference (bb u) j i := by
  induction j with
  | zero =>
    intro i
    simp only [difference, bb, divided]
    have e : ∀ u : ℝ, u^p * kernel u * ((1 - u^(i+1)) / ((i:ℝ)+1)) =
        (u^p * kernel u - u^(p+1+i) * kernel u) / ((i:ℝ)+1) := by
      intro u; rw [show p+1+i = p + (i+1) by ring, pow_add]; ring
    simp_rw [e]
    have hi1 : IntervalIntegrable (fun x : ℝ => x^p * kernel x) MeasureTheory.volume 0 1 :=
      ((continuous_pow p).mul kcont).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ => x^(p+1+i) * kernel x) MeasureTheory.volume 0 1 :=
      ((continuous_pow _).mul kcont).intervalIntegrable _ _
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2]
    have hd : ((p+1+i : ℕ) : ℝ) - (p : ℝ) = (i:ℝ) + 1 := by push_cast; ring
    rw [hd]; rfl
  | succ j ih =>
    intro i
    simp only [difference]
    rw [ih, ih, ← intervalIntegral.integral_sub]
    · congr 1; ext u; ring
    · exact (((continuous_pow p).mul kcont).mul (diff_b_cont j i)).intervalIntegrable _ _
    · exact (((continuous_pow p).mul kcont).mul (diff_b_cont j (i+1))).intervalIntegrable _ _

lemma part2 (p : ℕ) (hp : 0 < p) : HasSum
    (fun j => difference (fun i => divided (p+1+i) p) j 0) (mixed p p) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  rw [part2_int]
  have hterm : (fun j => difference (fun i => divided (m+1+1+i) (m+1)) j 0) =
      fun j : ℕ => ∫ u in (0:ℝ)..1, u^(m+1) * kernel u * ((1-u)^(j+1) / ((j:ℝ)+1)) := by
    funext j; rw [diff_a]; congr 1; ext u; rw [diff_b0]
  rw [hterm]
  set F : ℕ → ℝ → ℝ := fun (j : ℕ) (u : ℝ) => u^(m+1) * kernel u * ((1-u)^(j+1) / ((j:ℝ)+1)) with hF
  have hsum : ∀ u ∈ Set.uIoc (0:ℝ) 1,
      HasSum (fun j => F j u) (u^(m+1) * kernel u * (-Real.log u)) := by
    intro u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - u)
      (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])
    rw [sub_sub_cancel] at h
    exact h.mul_left _
  have hnn : ∀ j, ∀ u ∈ Set.uIoc (0:ℝ) 1, 0 ≤ F j u := by
    intro j u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    have := kernel_nonneg u hu.1.le hu.2
    have h1 : 0 ≤ 1 - u := by linarith [hu.2]
    simp only [hF]
    exact mul_nonneg (mul_nonneg (pow_nonneg hu.1.le _) this) (div_nonneg (pow_nonneg h1 _) (by positivity))
  have hfc : Continuous fun u : ℝ => u^(m+1) * kernel u * (-Real.log u) := by
    have : (fun u : ℝ => u^(m+1) * kernel u * (-Real.log u)) =
        fun u => -(u^m * kernel u * (u * Real.log u)) := by funext u; ring
    rw [this]; exact (((continuous_pow m).mul kcont).mul Real.continuous_mul_log).neg
  apply intervalIntegral.hasSum_integral_of_dominated_convergence F
  · intro j
    exact (((continuous_pow _).mul kcont).mul
      ((((continuous_const.sub continuous_id).pow _)).div_const _)).aestronglyMeasurable
  · intro j
    refine Filter.Eventually.of_forall (fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn j u hu)]
  · exact Filter.Eventually.of_forall (fun u hu => (hsum u hu).summable)
  · refine IntervalIntegrable.congr (f := fun u : ℝ => u^(m+1) * kernel u * (-Real.log u)) ?_
      (hfc.intervalIntegrable _ _)
    intro u hu
    exact ((hsum u hu).tsum_eq).symm
  · exact Filter.Eventually.of_forall (fun u hu => hsum u hu)

end E10

theorem OMA.solution : type_of% @OMA.S_mo_464624.main := by
  refine ⟨fun p q _ _ hpq => E10.part1 p q hpq, fun p hp => E10.part2 p hp⟩
