import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R3
import Mathlib

/-!
# Abel Summation Integrability of the Log-Gamma Mellin–Bessel Theta Profile

Proves `OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R3.H2`:
for any dimension `m : ℕ` (including `m = 0`) and complex sequence `a : ℕ → ℂ` with `a 0 = 0`
satisfying `Summable (fun n ↦ ‖∑ k ∈ Finset.range (n + 1), a k‖ / ((n + 1 : ℝ) ^ 2))`,
the log-gamma theta profile `x ↦ ∑' n : ℕ, a n * (W (n * x) : ℂ)` is integrable on `(0, 1]`.

The proof combines:
1. Monotonicity, continuity on `(0, ∞)`, stretched-exponential decay, unit `L¹(0, ∞)` mass,
   and the `2 / (n + 1)^2` dilation-difference integral bound for the kernel `W m` (`AbelKernel`).
2. Exact Abel summation by parts, stretched-exponential tail convergence, and Tonelli's theorem
   (`lintegral_tsum`) to transfer the `1 / (n + 1)^2` partial-sum summability to `IntegrableOn`
   on `(0, 1]` (`AbelSummation`).
-/

/-
# Mellin–Bessel Kernel Monotonicity, Unit Integral, and Abel Difference Bound

For every `m : ℕ` (including `m = 0`), we analyze
`W m x = ∫ u : Fin m → ℝ, exp (-(x * exp (-(∑ i, u i)) + ∑ i, exp (u i)))`,
proving:
1. `W_antitone`: `W m` is decreasing on `(0, ∞)`.
2. `W_continuousOn`: `W m` is continuous on `(0, ∞)`.
3. `W_decay`: stretched-exponential decay `|W m (n * x)| ≤ C * exp (-((m+1)/2) * (n * x)^(1/(m+1)))`.
4. `lintegral_W_Ioi_eq_one`: `∫⁻ y in Ioi 0, ENNReal.ofReal (W m y) = 1`.
5. `lintegral_W_diff_le`: `∫⁻ x in Ioc 0 1, ENNReal.ofReal (W m (n * x) - W m ((n + 1) * x)) ≤ ENNReal.ofReal (2 / (n + 1)^2)`.
-/

namespace AbelKernel

open MeasureTheory Set Filter

/-- The `m`-dimensional log-gamma Mellin–Bessel kernel `W m x`. -/
noncomputable def W (m : ℕ) (x : ℝ) : ℝ :=
  ∫ u : Fin m → ℝ, Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))

/-- Elementary AM–GM lower bound via `1 + y ≤ exp y`. -/
private lemma amgm_exp_bound {m : ℕ} {x : ℝ} (hx : 0 < x) (u : Fin m → ℝ) :
    ((m : ℝ) + 1) * x ^ (1 / ((m : ℝ) + 1)) ≤
      x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
  set d : ℝ := (m : ℝ) + 1
  have hd_pos : 0 < d := by positivity
  set s : ℝ := Real.log x / d
  have hpow : x ^ (1 / d) = Real.exp s := by
    rw [Real.rpow_def_of_pos hx, mul_one_div]
  have hx_eq : x = Real.exp (d * s) := by
    rw [show d * s = Real.log x by simp only [s]; field_simp [ne_of_gt hd_pos], Real.exp_log hx]
  have h0 : 1 + ((m : ℝ) * s - ∑ i, u i) ≤ Real.exp ((m : ℝ) * s - ∑ i, u i) := by
    linarith [Real.add_one_le_exp ((m : ℝ) * s - ∑ i, u i)]
  have hi : ∀ i : Fin m, 1 + (u i - s) ≤ Real.exp (u i - s) := fun i => by
    linarith [Real.add_one_le_exp (u i - s)]
  have hsum :
      d ≤ Real.exp ((m : ℝ) * s - ∑ i, u i) + ∑ i : Fin m, Real.exp (u i - s) := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    linarith
  have hscale :
      Real.exp s * (Real.exp ((m : ℝ) * s - ∑ i, u i) + ∑ i : Fin m, Real.exp (u i - s)) =
      x * Real.exp (-(∑ i, u i)) + ∑ i : Fin m, Real.exp (u i) := by
    rw [mul_add, ← Real.exp_add, Finset.mul_sum]
    have hfirst : s + ((m : ℝ) * s - ∑ i, u i) = d * s + -(∑ i, u i) := by
      simp only [d]; ring
    rw [hfirst, Real.exp_add, ← hx_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hpow, ← hscale]
  calc d * Real.exp s = Real.exp s * d := mul_comm _ _
    _ ≤ Real.exp s * (Real.exp ((m : ℝ) * s - ∑ i, u i) + ∑ i : Fin m, Real.exp (u i - s)) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt (Real.exp_pos s))

/-- Linear `ℓ¹` lower bound for all `m : ℕ` and `x₀ > 0`. -/
private lemma l1_exp_bound {m : ℕ} {x₀ : ℝ} (hx₀ : 0 < x₀) (u : Fin m → ℝ) :
    (min x₀ 1 / 2) * ∑ i, |u i| ≤
      x₀ * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by
  set β := min x₀ 1
  have hβ_pos : 0 < β := lt_min hx₀ zero_lt_one
  have hβ_x₀ : β ≤ x₀ := min_le_left x₀ 1
  have hβ_1 : β ≤ 1 := min_le_right x₀ 1
  let P : ℝ := ∑ i : Fin m, max (u i) 0
  let N : ℝ := ∑ i : Fin m, max (-(u i)) 0
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun i _ => le_max_right _ _
  have hsum_abs : ∑ i : Fin m, |u i| = P + N := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (u i) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
  have hsum_neg : -(∑ i : Fin m, u i) = N - P := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (u i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_sub]
  have hexp_ge_max : ∀ t : ℝ, max t 0 ≤ Real.exp t := fun t =>
    max_le (by linarith [Real.add_one_le_exp t]) (le_of_lt (Real.exp_pos t))
  have hP_le : P ≤ ∑ i : Fin m, Real.exp (u i) :=
    Finset.sum_le_sum fun i _ => hexp_ge_max (u i)
  have hNP_le : max (N - P) 0 ≤ Real.exp (-(∑ i, u i)) := by
    rw [hsum_neg]; exact hexp_ge_max (N - P)
  have hhalf : (P + N) / 2 ≤ max (N - P) 0 + P := by
    rcases le_total P N with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]; linarith
    · rw [max_eq_right (sub_nonpos.mpr h)]; linarith
  calc (β / 2) * ∑ i, |u i|
      = β * ((P + N) / 2) := by rw [hsum_abs]; ring
    _ ≤ β * (max (N - P) 0 + P) := mul_le_mul_of_nonneg_left hhalf (le_of_lt hβ_pos)
    _ = β * max (N - P) 0 + β * P := mul_add _ _ _
    _ ≤ x₀ * Real.exp (-(∑ i, u i)) + 1 * ∑ i, Real.exp (u i) := by
        apply add_le_add
        · exact mul_le_mul hβ_x₀ hNP_le (le_max_right _ _) (le_of_lt hx₀)
        · exact mul_le_mul hβ_1 hP_le hP_nonneg zero_le_one
    _ = x₀ * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i) := by rw [one_mul]

/-- The 1D Laplace kernel `t ↦ exp (-γ * |t|)` is integrable on `ℝ` for `γ > 0`. -/
private lemma integrable_exp_neg_mul_abs {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun t : ℝ => Real.exp (-γ * |t|)) := by
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-γ * |t|)) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-γ * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by linarith) 0
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [mem_Ioi] at ht; rw [abs_of_pos ht]
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (-γ * |t|)) (Iic 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (γ * t)) (Iic 0) :=
      integrableOn_exp_mul_Iic hγ 0
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Iic
    simp only [mem_Iic] at ht; rw [abs_of_nonpos ht]; ring_nf
  have hunion := hneg.union hpos
  rwa [Iic_union_Ioi, integrableOn_univ] at hunion

/-- Product of 1D Laplace kernels is integrable on `Fin m → ℝ` (for all `m : ℕ`). -/
private lemma integrable_prod_exp_neg_mul_abs (m : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun u : Fin m → ℝ => Real.exp (-γ * ∑ i, |u i|)) := by
  have heq : (fun u : Fin m → ℝ => Real.exp (-γ * ∑ i, |u i|)) =
      (fun u : Fin m → ℝ => ∏ i : Fin m, Real.exp (-γ * |u i|)) := by
    ext u; rw [Finset.mul_sum, Real.exp_sum]
  rw [heq]
  exact Integrable.fintype_prod (f := fun (_ : Fin m) (t : ℝ) => Real.exp (-γ * |t|))
    fun _ => integrable_exp_neg_mul_abs hγ

/-- Integrability of the kernel integrand for any `x > 0` and `m : ℕ`. -/
private lemma integrable_kernel_integrand (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun u : Fin m → ℝ =>
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) := by
  set γ := min x 1 / 2
  have hγ : 0 < γ := half_pos (lt_min hx zero_lt_one)
  refine (integrable_prod_exp_neg_mul_abs m hγ).mono' ?_ (Eventually.of_forall fun u => ?_)
  · exact (by fun_prop : Continuous fun u : Fin m → ℝ =>
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h := l1_exp_bound hx u
    simp only [γ]; linarith

/-- `W m` is nonnegative everywhere. -/
lemma W_nonneg (m : ℕ) (x : ℝ) : 0 ≤ W m x :=
  integral_nonneg fun _ => le_of_lt (Real.exp_pos _)

/-- `W m` is decreasing on `(0, ∞)`. -/
theorem W_antitone (m : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    W m y ≤ W m x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  refine integral_mono (integrable_kernel_integrand m hy) (integrable_kernel_integrand m hx) fun u => ?_
  apply Real.exp_le_exp.mpr
  have hmul : x * Real.exp (-(∑ i, u i)) ≤ y * Real.exp (-(∑ i, u i)) :=
    mul_le_mul_of_nonneg_right hxy (le_of_lt (Real.exp_pos _))
  linarith

/-- Continuity of `W m` on `(0, ∞)` for every `m : ℕ`. -/
theorem W_continuousOn (m : ℕ) : ContinuousOn (W m) (Ioi 0) := by
  intro x hx
  simp only [mem_Ioi] at hx
  set x₀ := x / 2
  have hx₀ : 0 < x₀ := half_pos hx
  set γ := min x₀ 1 / 2
  have hγ : 0 < γ := half_pos (lt_min hx₀ zero_lt_one)
  have hcont_at : ContinuousAt (W m) x := by
    refine continuousAt_of_dominated
      (F := fun x' (u : Fin m → ℝ) =>
        Real.exp (-(x' * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))))
      (bound := fun u : Fin m → ℝ => Real.exp (-γ * ∑ i, |u i|)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x' =>
        (by fun_prop : Continuous fun u : Fin m → ℝ =>
          Real.exp (-(x' * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds (half_lt_self hx)] with x' hx'
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have h1 : x₀ * Real.exp (-(∑ i, u i)) ≤ x' * Real.exp (-(∑ i, u i)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hx') (le_of_lt (Real.exp_pos _))
      have h2 := l1_exp_bound hx₀ u
      simp only [γ]; linarith
    · exact integrable_prod_exp_neg_mul_abs m hγ
    · refine Eventually.of_forall fun u => ?_
      exact (by fun_prop : Continuous fun x' : ℝ =>
        Real.exp (-(x' * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))).continuousAt
  exact hcont_at.continuousWithinAt

/-- Stretched-exponential decay of `W m (n * x)` for `x > 0` and `n ≥ 1`. -/
theorem W_decay (m : ℕ) (x : ℝ) (hx : 0 < x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |W m ((n : ℝ) * x)| ≤
        C * Real.exp (-(((m : ℝ) + 1) / 2) * ((n : ℝ) * x) ^ (1 / ((m : ℝ) + 1))) := by
  set γ := min x 1 / 4
  have hγ : 0 < γ := by positivity
  set C := ∫ u : Fin m → ℝ, Real.exp (-γ * ∑ i, |u i|)
  have hC_nonneg : 0 ≤ C := integral_nonneg fun _ => le_of_lt (Real.exp_pos _)
  refine ⟨C, hC_nonneg, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnx : x ≤ (n : ℝ) * x := by nlinarith
  have hnx_pos : 0 < (n : ℝ) * x := lt_of_lt_of_le hx hnx
  rw [abs_of_nonneg (W_nonneg m _)]
  have hint_bound : Integrable (fun u : Fin m → ℝ =>
      Real.exp (-(((m : ℝ) + 1) / 2) * ((n : ℝ) * x) ^ (1 / ((m : ℝ) + 1))) *
        Real.exp (-γ * ∑ i, |u i|)) :=
    (integrable_prod_exp_neg_mul_abs m hγ).const_mul _
  have hpt : ∀ u : Fin m → ℝ,
      Real.exp (-((n : ℝ) * x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))) ≤
      Real.exp (-(((m : ℝ) + 1) / 2) * ((n : ℝ) * x) ^ (1 / ((m : ℝ) + 1))) *
        Real.exp (-γ * ∑ i, |u i|) := fun u => by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := amgm_exp_bound hnx_pos u
    have h2 := l1_exp_bound hx u
    have h3 : x * Real.exp (-(∑ i, u i)) ≤ (n : ℝ) * x * Real.exp (-(∑ i, u i)) :=
      mul_le_mul_of_nonneg_right hnx (le_of_lt (Real.exp_pos _))
    have hγeq : γ = (min x 1 / 2) / 2 := by simp only [γ]; ring
    rw [hγeq]; linarith
  calc W m ((n : ℝ) * x)
      ≤ ∫ u : Fin m → ℝ,
          Real.exp (-(((m : ℝ) + 1) / 2) * ((n : ℝ) * x) ^ (1 / ((m : ℝ) + 1))) *
            Real.exp (-γ * ∑ i, |u i|) :=
        integral_mono (integrable_kernel_integrand m hnx_pos) hint_bound hpt
    _ = Real.exp (-(((m : ℝ) + 1) / 2) * ((n : ℝ) * x) ^ (1 / ((m : ℝ) + 1))) * C :=
        integral_const_mul _ _
    _ = C * Real.exp (-(((m : ℝ) + 1) / 2) * ((n : ℝ) * x) ^ (1 / ((m : ℝ) + 1))) :=
        mul_comm _ _

/-- Integrability of the 1D Gumbel density `t ↦ exp (t - exp t)` on `ℝ`. -/
private lemma integrable_gumbel :
    Integrable (fun t : ℝ => Real.exp (t - Real.exp t)) := by
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (t - Real.exp t)) (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp 2 * Real.exp (-1 * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (Real.exp 2)
    refine hdom.mono' (by fun_prop : Continuous fun t : ℝ => Real.exp (t - Real.exp t)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [mem_Ioi] at ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hquad : t ^ 2 / 2 ≤ Real.exp t := by
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp t (le_of_lt ht) 2
    nlinarith [sq_nonneg (t - 2)]
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (t - Real.exp t)) (Iic 0) := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (1 * t)) (Iic 0) :=
      integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0
    refine hdom.mono' (by fun_prop : Continuous fun t : ℝ => Real.exp (t - Real.exp t)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    linarith [Real.exp_pos t]
  have hunion := hneg.union hpos
  rwa [Iic_union_Ioi, integrableOn_univ] at hunion

/-- 1D Gumbel integral: `∫ t : ℝ, exp (t - exp t) = 1`. -/
private lemma integral_gumbel :
    (∫ t : ℝ, Real.exp (t - Real.exp t)) = 1 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => -Real.exp (-Real.exp s))
      (Real.exp (t - Real.exp t)) t := fun t => by
    have h1 : HasDerivAt (fun s => -Real.exp s) (-Real.exp t) t := (Real.hasDerivAt_exp t).neg
    have h2 : HasDerivAt (fun s => Real.exp (-Real.exp s))
        (Real.exp (-Real.exp t) * (-Real.exp t)) t := h1.exp
    refine h2.neg.congr_deriv ?_
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    ring
  have htop : Tendsto (fun s : ℝ => -Real.exp (-Real.exp s)) atTop (nhds 0) := by
    have h1 : Tendsto (fun s : ℝ => -Real.exp s) atTop atBot :=
      tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop
    have h2 : Tendsto (fun s : ℝ => Real.exp (-Real.exp s)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.neg
  have hbot : Tendsto (fun s : ℝ => -Real.exp (-Real.exp s)) atBot (nhds (-1)) := by
    have h1 : Tendsto (fun s : ℝ => -Real.exp s) atBot (nhds 0) := by
      simpa using Real.tendsto_exp_atBot.neg
    have h2 : Tendsto (fun s : ℝ => Real.exp (-Real.exp s)) atBot (nhds 1) := by
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h1
    simpa using h2.neg
  have hval := integral_of_hasDerivAt_of_tendsto hderiv integrable_gumbel hbot htop
  linarith

/-- Total `lintegral` of `W m` on `(0, ∞)` is `1` for every `m : ℕ`. -/
theorem lintegral_W_Ioi_eq_one (m : ℕ) :
    (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (W m y)) = 1 := by
  have hstep1 : ∀ y ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (W m y) =
      ∫⁻ u : Fin m → ℝ, ENNReal.ofReal (Real.exp (-(y * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))) := by
    intro y hy
    simp only [mem_Ioi] at hy
    exact ofReal_integral_eq_lintegral_ofReal (integrable_kernel_integrand m hy)
      (Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep1]
  have hmeas : AEMeasurable (Function.uncurry fun (y : ℝ) (u : Fin m → ℝ) =>
      ENNReal.ofReal (Real.exp (-(y * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hc : Continuous (fun p : ℝ × (Fin m → ℝ) =>
        Real.exp (-(p.1 * Real.exp (-(∑ i, p.2 i)) + ∑ i, Real.exp (p.2 i)))) := by
      fun_prop
    exact (ENNReal.continuous_ofReal.comp hc).aemeasurable
  rw [lintegral_lintegral_swap hmeas]
  have hinner : ∀ u : Fin m → ℝ,
      (∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(y * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))))) =
      ENNReal.ofReal (∏ i : Fin m, Real.exp (u i - Real.exp (u i))) := by
    intro u
    set c : ℝ := Real.exp (-(∑ i, u i))
    have hc_pos : 0 < c := Real.exp_pos _
    have hsplit : ∀ y : ℝ,
        ENNReal.ofReal (Real.exp (-(y * c + ∑ i, Real.exp (u i)))) =
        ENNReal.ofReal (Real.exp (-(∑ i, Real.exp (u i)))) * ENNReal.ofReal (Real.exp (-c * y)) := by
      intro y
      rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add]
      congr 2; ring
    simp_rw [hsplit]
    have hmy : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-c * y))) :=
      ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
    rw [lintegral_const_mul _ hmy]
    have hexp_int : (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * y))) =
        ENNReal.ofReal (Real.exp (∑ i, u i)) := by
      have hboch : (∫ y in Ioi (0 : ℝ), Real.exp (-c * y)) = Real.exp (∑ i, u i) := by
        rw [integral_exp_mul_Ioi (by linarith : -c < 0) 0]
        simp only [mul_zero, Real.exp_zero, c, Real.exp_neg]
        field_simp
      rw [← hboch]
      exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0)
        (Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))).symm
    rw [hexp_int, ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), ← Real.exp_add,
      ← Real.exp_sum, Finset.sum_sub_distrib]
    congr 2; ring
  simp_rw [hinner]
  have hgumbel_prod : Integrable (fun u : Fin m → ℝ => ∏ i : Fin m, Real.exp (u i - Real.exp (u i))) :=
    Integrable.fintype_prod (f := fun (_ : Fin m) (t : ℝ) => Real.exp (t - Real.exp t))
      fun _ => integrable_gumbel
  rw [← ofReal_integral_eq_lintegral_ofReal hgumbel_prod
    (Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _))]
  have hpi : (∫ u : Fin m → ℝ, ∏ i : Fin m, Real.exp (u i - Real.exp (u i))) =
      ∏ _i : Fin m, ∫ t : ℝ, Real.exp (t - Real.exp t) := by
    change (∫ u : Fin m → ℝ, ∏ i : Fin m, Real.exp (u i - Real.exp (u i))
      ∂Measure.pi (fun _ : Fin m => (volume : Measure ℝ))) = _
    exact integral_fintype_prod_eq_prod (f := fun (_ : Fin m) (t : ℝ) => Real.exp (t - Real.exp t))
  rw [hpi]
  simp only [integral_gumbel, Finset.prod_const_one, ENNReal.ofReal_one]

/-- Exact Abel difference bound on `(0, 1]`:
`∫⁻ x in Ioc 0 1, ENNReal.ofReal (W m (n * x) - W m ((n + 1) * x)) ≤ ENNReal.ofReal (2 / (n + 1)^2)`. -/
theorem lintegral_W_diff_le (m : ℕ) (n : ℕ) (hn : 1 ≤ n) :
    (∫⁻ x in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (W m ((n : ℝ) * x) - W m (((n + 1 : ℕ) : ℝ) * x))) ≤
    ENNReal.ofReal (2 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  have hint_Ioc : ∀ a : ℝ, 0 < a → IntegrableOn (W m) (Ioc 0 a) := fun a _ => by
    refine ⟨((W_continuousOn m).aestronglyMeasurable measurableSet_Ioi).mono_set Ioc_subset_Ioi_self, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ y in Ioc (0 : ℝ) a, ‖W m y‖ₑ
        = ∫⁻ y in Ioc (0 : ℝ) a, ENNReal.ofReal (W m y) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun y _ => ?_
          rw [Real.enorm_eq_ofReal (W_nonneg m y)]
      _ ≤ ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (W m y) :=
          lintegral_mono_set Ioc_subset_Ioi_self
      _ = 1 := lintegral_W_Ioi_eq_one m
      _ < ⊤ := ENNReal.one_lt_top
  have hle1 : ∀ a : ℝ, 0 < a → (∫ y in Ioc (0 : ℝ) a, W m y) ≤ 1 := fun a ha => by
    have h1 : ENNReal.ofReal (∫ y in Ioc (0 : ℝ) a, W m y) ≤ 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint_Ioc a ha) (Eventually.of_forall fun _ => W_nonneg m _)]
      calc ∫⁻ y in Ioc (0 : ℝ) a, ENNReal.ofReal (W m y)
          ≤ ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (W m y) := lintegral_mono_set Ioc_subset_Ioi_self
        _ = 1 := lintegral_W_Ioi_eq_one m
    exact (ENNReal.ofReal_le_one).mp h1
  have hscale : ∀ c : ℝ, 0 < c →
      IntegrableOn (fun x => W m (c * x)) (Ioc (0 : ℝ) 1) ∧
      (∫ x in Ioc (0 : ℝ) 1, W m (c * x)) = c⁻¹ * ∫ y in Ioc (0 : ℝ) c, W m y := by
    intro c hc
    have hind_eq : (fun x : ℝ => (Ioc (0 : ℝ) c).indicator (W m) (c * x)) =
        (Ioc (0 : ℝ) 1).indicator (fun x => W m (c * x)) := by
      ext x
      by_cases hx : x ∈ Ioc (0 : ℝ) 1
      · have hcx : c * x ∈ Ioc (0 : ℝ) c := by
          simp only [mem_Ioc] at hx ⊢
          exact ⟨mul_pos hc hx.1, by nlinarith⟩
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem hcx]
      · have hcx : c * x ∉ Ioc (0 : ℝ) c := by
          simp only [mem_Ioc] at hx ⊢
          intro ⟨h1, h2⟩
          exact hx ⟨pos_of_mul_pos_right h1 (le_of_lt hc), by nlinarith⟩
        simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hcx]
    have hint_ind : Integrable ((Ioc (0 : ℝ) c).indicator (W m)) :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (hint_Ioc c hc)
    have hint_c : IntegrableOn (fun x => W m (c * x)) (Ioc (0 : ℝ) 1) := by
      rw [← integrable_indicator_iff measurableSet_Ioc, ← hind_eq]
      exact hint_ind.comp_mul_left' (ne_of_gt hc)
    have hval : (∫ x in Ioc (0 : ℝ) 1, W m (c * x)) = c⁻¹ * ∫ y in Ioc (0 : ℝ) c, W m y := by
      rw [← integral_indicator measurableSet_Ioc, ← hind_eq,
        Measure.integral_comp_mul_left (fun y => (Ioc (0 : ℝ) c).indicator (W m) y) c,
        integral_indicator measurableSet_Ioc, abs_of_pos (inv_pos.mpr hc), smul_eq_mul]
    exact ⟨hint_c, hval⟩
  obtain ⟨hint_n, hval_n⟩ := hscale (n : ℝ) hn_pos
  obtain ⟨hint_n1, hval_n1⟩ := hscale ((n + 1 : ℕ) : ℝ) hn1_pos
  have hdiff_nonneg : ∀ x ∈ Ioc (0 : ℝ) 1,
      0 ≤ W m ((n : ℝ) * x) - W m (((n + 1 : ℕ) : ℝ) * x) := by
    intro x hx
    simp only [mem_Ioc] at hx
    have hnx : 0 < (n : ℝ) * x := mul_pos hn_pos hx.1
    have hle : (n : ℝ) * x ≤ ((n + 1 : ℕ) : ℝ) * x := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hx.1)
      exact_mod_cast (by omega : n ≤ n + 1)
    linarith [W_antitone m hnx hle]
  have hint_diff : IntegrableOn (fun x => W m ((n : ℝ) * x) - W m (((n + 1 : ℕ) : ℝ) * x)) (Ioc (0 : ℝ) 1) :=
    hint_n.sub hint_n1
  rw [← ofReal_integral_eq_lintegral_ofReal hint_diff
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact hdiff_nonneg x hx)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_sub hint_n hint_n1, hval_n, hval_n1]
  have hmono_int : (∫ y in Ioc (0 : ℝ) (n : ℝ), W m y) ≤
      ∫ y in Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ), W m y := by
    apply setIntegral_mono_set (hint_Ioc _ hn1_pos)
      (Eventually.of_forall fun _ => W_nonneg m _)
    exact Eventually.of_forall (Ioc_subset_Ioc_right (by exact_mod_cast (by omega : n ≤ n + 1)))
  have hI_nonneg : 0 ≤ ∫ y in Ioc (0 : ℝ) (n : ℝ), W m y :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => W_nonneg m _
  have hI_le1 : (∫ y in Ioc (0 : ℝ) (n : ℝ), W m y) ≤ 1 := hle1 (n : ℝ) hn_pos
  have hcoeff : (n : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ))⁻¹ ≤ 2 / (((n + 1 : ℕ) : ℝ) ^ 2) := by
    push_cast
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (ne_of_gt hn_pos) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsub_nonneg : 0 ≤ (n : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ))⁻¹ := by
    have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
    linarith [inv_anti₀ hn_pos this]
  calc (n : ℝ)⁻¹ * (∫ y in Ioc (0 : ℝ) (n : ℝ), W m y) -
        (((n + 1 : ℕ) : ℝ))⁻¹ * (∫ y in Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ), W m y)
      ≤ (n : ℝ)⁻¹ * (∫ y in Ioc (0 : ℝ) (n : ℝ), W m y) -
        (((n + 1 : ℕ) : ℝ))⁻¹ * (∫ y in Ioc (0 : ℝ) (n : ℝ), W m y) := by
        linarith [mul_le_mul_of_nonneg_left hmono_int (inv_nonneg.mpr (le_of_lt hn1_pos))]
    _ = ((n : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ))⁻¹) * (∫ y in Ioc (0 : ℝ) (n : ℝ), W m y) := by ring
    _ ≤ ((n : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ))⁻¹) * 1 :=
        mul_le_mul_of_nonneg_left hI_le1 hsub_nonneg
    _ = (n : ℝ)⁻¹ - (((n + 1 : ℕ) : ℝ))⁻¹ := mul_one _
    _ ≤ 2 / (((n + 1 : ℕ) : ℝ) ^ 2) := hcoeff

end AbelKernel

namespace AbelSummation

open MeasureTheory Set Filter Topology

private def partialSum (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), a k

private lemma partialSum_zero {a : ℕ → ℂ} (ha0 : a 0 = 0) : partialSum a 0 = 0 := by
  simp [partialSum, ha0]

private lemma partialSum_succ (a : ℕ → ℂ) (n : ℕ) :
    partialSum a (n + 1) = partialSum a n + a (n + 1) := by
  simp [partialSum, Finset.sum_range_succ]

private lemma abel_sum_eq (a : ℕ → ℂ) (w : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), a n * w n =
      partialSum a N * w N +
        ∑ n ∈ Finset.range N, partialSum a n * (w n - w (n + 1)) := by
  induction N with
  | zero =>
    simp [partialSum]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, partialSum_succ]
    ring

private lemma summable_sq_mul_stretched_exp (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦
      ((n : ℝ) + 1) ^ 2 * Real.exp (-c * (n : ℝ) ^ (1 / ((m : ℝ) + 1)))) := by
  set K : ℕ := 4 * (m + 1)
  have hK_pos : (0 : ℝ) < c ^ K := pow_pos hc K
  have hdom : Summable (fun n : ℕ ↦ (4 * (K.factorial : ℝ) / c ^ K) * (1 / ((n : ℝ) ^ 2))) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  set y : ℝ := c * (n : ℝ) ^ (1 / ((m : ℝ) + 1))
  have hy_pos : 0 < y := mul_pos hc (Real.rpow_pos_of_pos hn_pos _)
  have hy_pow : y ^ K = c ^ K * (n : ℝ) ^ 4 := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / ((m : ℝ) + 1))) K,
      ← Real.rpow_mul hn_pos.le]
    have hexp : 1 / ((m : ℝ) + 1) * (K : ℝ) = (4 : ℝ) := by
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      simp only [K, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      field_simp [hm1]
    rw [hexp, Real.rpow_ofNat]
  have hfact_le : y ^ K / (K.factorial : ℝ) ≤ Real.exp y :=
    Real.pow_div_factorial_le_exp y hy_pos.le K
  have hfact_pos : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
  have hexp_inv : Real.exp (-y) ≤ (K.factorial : ℝ) / (c ^ K * (n : ℝ) ^ 4) := by
    rw [Real.exp_neg, ← hy_pow, ← one_div, div_le_div_iff₀ (Real.exp_pos y) (pow_pos hy_pos K)]
    have := (div_le_iff₀ hfact_pos).mp hfact_le
    linarith
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  have hterm_nonneg : 0 ≤ ((n : ℝ) + 1) ^ 2 * Real.exp (-y) := by positivity
  rw [Real.norm_of_nonneg (by simpa [y, neg_mul] using hterm_nonneg)]
  have h1 : ((n : ℝ) + 1) ^ 2 * Real.exp (-c * (n : ℝ) ^ (1 / ((m : ℝ) + 1))) =
      ((n : ℝ) + 1) ^ 2 * Real.exp (-y) := by
    simp only [y, neg_mul]
  rw [h1]
  calc
    ((n : ℝ) + 1) ^ 2 * Real.exp (-y)
        ≤ (4 * (n : ℝ) ^ 2) * ((K.factorial : ℝ) / (c ^ K * (n : ℝ) ^ 4)) := by
          gcongr
    _ = (4 * (K.factorial : ℝ) / c ^ K) * (1 / ((n : ℝ) ^ 2)) := by
          field_simp [hn_pos.ne', hK_pos.ne']

private lemma norm_partialSum_le {a : ℕ → ℂ}
    (hsum : Summable (fun n : ℕ ↦ ‖partialSum a n‖ / (((n : ℝ) + 1) ^ 2))) (n : ℕ) :
    ‖partialSum a n‖ ≤ (∑' k : ℕ, ‖partialSum a k‖ / (((k : ℝ) + 1) ^ 2)) * ((n : ℝ) + 1) ^ 2 := by
  have hle : ‖partialSum a n‖ / (((n : ℝ) + 1) ^ 2) ≤
      ∑' k : ℕ, ‖partialSum a k‖ / (((k : ℝ) + 1) ^ 2) :=
    hsum.le_tsum n (fun _ _ ↦ by positivity)
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  exact (div_le_iff₀ hpos).mp hle

private lemma norm_coeff_le {a : ℕ → ℂ}
    (hsum : Summable (fun n : ℕ ↦ ‖partialSum a n‖ / (((n : ℝ) + 1) ^ 2)))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖a n‖ ≤ (2 * ∑' k : ℕ, ‖partialSum a k‖ / (((k : ℝ) + 1) ^ 2)) * ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have ha_eq : a (k + 1) = partialSum a (k + 1) - partialSum a k := by
    rw [partialSum_succ]; ring
  have hB_nonneg : 0 ≤ ∑' j : ℕ, ‖partialSum a j‖ / (((j : ℝ) + 1) ^ 2) :=
    tsum_nonneg (fun _ ↦ by positivity)
  have h1 := norm_partialSum_le hsum (k + 1)
  have h2 := norm_partialSum_le hsum k
  have hsq : ((k : ℝ) + 1) ^ 2 ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast
    nlinarith
  calc
    ‖a (k + 1)‖ = ‖partialSum a (k + 1) - partialSum a k‖ := by rw [ha_eq]
    _ ≤ ‖partialSum a (k + 1)‖ + ‖partialSum a k‖ := norm_sub_le _ _
    _ ≤ (∑' j : ℕ, ‖partialSum a j‖ / (((j : ℝ) + 1) ^ 2)) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 +
        (∑' j : ℕ, ‖partialSum a j‖ / (((j : ℝ) + 1) ^ 2)) * ((k : ℝ) + 1) ^ 2 :=
      add_le_add h1 h2
    _ ≤ (∑' j : ℕ, ‖partialSum a j‖ / (((j : ℝ) + 1) ^ 2)) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 +
        (∑' j : ℕ, ‖partialSum a j‖ / (((j : ℝ) + 1) ^ 2)) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      gcongr
    _ = (2 * ∑' j : ℕ, ‖partialSum a j‖ / (((j : ℝ) + 1) ^ 2)) * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      ring

private lemma summable_and_tsum_abel (m : ℕ) (W : ℝ → ℝ)
    (hW_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ W x)
    (hW_anti : ∀ {x y : ℝ}, 0 < x → x ≤ y → W y ≤ W x)
    (hW_decay : ∀ x : ℝ, 0 < x → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n →
        |W ((n : ℝ) * x)| ≤ C * Real.exp (-(((m : ℝ) + 1) / 2) *
          ((n : ℝ) * x) ^ (1 / ((m : ℝ) + 1))))
    (a : ℕ → ℂ)
    (hsum : Summable (fun n : ℕ ↦ ‖partialSum a n‖ / (((n : ℝ) + 1) ^ 2)))
    {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ a n * (W ((n : ℝ) * x) : ℂ)) ∧
      (∑' n : ℕ, a n * (W ((n : ℝ) * x) : ℂ)) =
        ∑' n : ℕ, partialSum a n * ((W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) := by
  obtain ⟨C, hC_nonneg, hC⟩ := hW_decay x hx
  set B : ℝ := ∑' k : ℕ, ‖partialSum a k‖ / (((k : ℝ) + 1) ^ 2)
  have hB_nonneg : 0 ≤ B := tsum_nonneg (fun _ ↦ by positivity)
  set c : ℝ := (((m : ℝ) + 1) / 2) * x ^ (1 / ((m : ℝ) + 1))
  have hc_pos : 0 < c := by positivity
  have hbase : Summable (fun n : ℕ ↦
      ((n : ℝ) + 1) ^ 2 * Real.exp (-c * (n : ℝ) ^ (1 / ((m : ℝ) + 1)))) :=
    summable_sq_mul_stretched_exp m hc_pos
  have hW_bound : ∀ n : ℕ, 1 ≤ n →
      |W ((n : ℝ) * x)| ≤ C * Real.exp (-c * (n : ℝ) ^ (1 / ((m : ℝ) + 1))) := by
    intro n hn
    have h1 := hC n hn
    have hrpow : ((n : ℝ) * x) ^ (1 / ((m : ℝ) + 1)) =
        (n : ℝ) ^ (1 / ((m : ℝ) + 1)) * x ^ (1 / ((m : ℝ) + 1)) :=
      Real.mul_rpow (Nat.cast_nonneg n) hx.le
    rw [hrpow] at h1
    have hmul : -(((m : ℝ) + 1) / 2) * ((n : ℝ) ^ (1 / ((m : ℝ) + 1)) * x ^ (1 / ((m : ℝ) + 1))) =
        -c * (n : ℝ) ^ (1 / ((m : ℝ) + 1)) := by
      simp only [c]; ring
    rwa [hmul] at h1
  have hsum_orig : Summable (fun n : ℕ ↦ a n * (W ((n : ℝ) * x) : ℂ)) := by
    refine Summable.of_norm_bounded_eventually_nat (hbase.mul_left (2 * B * C)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖a n‖ * |W ((n : ℝ) * x)|
          ≤ (2 * B * ((n : ℝ) + 1) ^ 2) * (C * Real.exp (-c * (n : ℝ) ^ (1 / ((m : ℝ) + 1)))) := by
            gcongr
            · exact norm_coeff_le hsum hn
            · exact hW_bound n hn
      _ = 2 * B * C * (((n : ℝ) + 1) ^ 2 * Real.exp (-c * (n : ℝ) ^ (1 / ((m : ℝ) + 1)))) := by
            ring
  have hsum_abel : Summable (fun n : ℕ ↦
      partialSum a n * ((W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded_eventually_nat (hbase.mul_left (B * C)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnx_pos : 0 < (n : ℝ) * x := mul_pos (Nat.cast_pos.mpr (by omega)) hx
    have hnx_le : (n : ℝ) * x ≤ ((n + 1 : ℕ) : ℝ) * x := by
      gcongr; exact_mod_cast Nat.le_succ n
    have hdiff_nonneg : 0 ≤ W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x) :=
      sub_nonneg.mpr (hW_anti hnx_pos hnx_le)
    have hW_next_nonneg : 0 ≤ W (((n + 1 : ℕ) : ℝ) * x) :=
      hW_nonneg _ (lt_of_lt_of_le hnx_pos hnx_le)
    have habs_diff : |W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x)| ≤ |W ((n : ℝ) * x)| := by
      rw [abs_of_nonneg hdiff_nonneg, abs_of_nonneg (hW_nonneg _ hnx_pos)]
      linarith
    calc
      ‖partialSum a n‖ * |W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x)|
          ≤ (B * ((n : ℝ) + 1) ^ 2) * (C * Real.exp (-c * (n : ℝ) ^ (1 / ((m : ℝ) + 1)))) := by
            gcongr
            · exact norm_partialSum_le hsum n
            · exact habs_diff.trans (hW_bound n hn)
      _ = B * C * (((n : ℝ) + 1) ^ 2 * Real.exp (-c * (n : ℝ) ^ (1 / ((m : ℝ) + 1)))) := by
            ring
  have hbdry : Tendsto (fun N : ℕ ↦ partialSum a N * (W ((N : ℝ) * x) : ℂ)) atTop (𝓝 0) := by
    have hzero : Tendsto (fun N : ℕ ↦
        B * C * (((N : ℝ) + 1) ^ 2 * Real.exp (-c * (N : ℝ) ^ (1 / ((m : ℝ) + 1)))))
        atTop (𝓝 0) := (hbase.mul_left (B * C)).tendsto_atTop_zero
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖partialSum a N‖ * |W ((N : ℝ) * x)|
          ≤ (B * ((N : ℝ) + 1) ^ 2) * (C * Real.exp (-c * (N : ℝ) ^ (1 / ((m : ℝ) + 1)))) := by
            gcongr
            · exact norm_partialSum_le hsum N
            · exact hW_bound N hN
      _ = B * C * (((N : ℝ) + 1) ^ 2 * Real.exp (-c * (N : ℝ) ^ (1 / ((m : ℝ) + 1)))) := by
            ring
  have hLHS : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), a n * (W ((n : ℝ) * x) : ℂ))
      atTop (𝓝 (∑' n : ℕ, a n * (W ((n : ℝ) * x) : ℂ))) :=
    hsum_orig.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hRHS : Tendsto (fun N : ℕ ↦
      partialSum a N * (W ((N : ℝ) * x) : ℂ) +
        ∑ n ∈ Finset.range N,
          partialSum a n * ((W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ))
      atTop (𝓝 (0 + ∑' n : ℕ,
        partialSum a n * ((W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ))) :=
    hbdry.add hsum_abel.hasSum.tendsto_sum_nat
  have hRHS' : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), a n * (W ((n : ℝ) * x) : ℂ))
      atTop (𝓝 (∑' n : ℕ,
        partialSum a n * ((W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ))) := by
    rw [zero_add] at hRHS
    refine hRHS.congr (fun N ↦ ?_)
    have h := abel_sum_eq a (fun n ↦ (W ((n : ℝ) * x) : ℂ)) N
    simpa only [Complex.ofReal_sub] using h.symm
  exact ⟨hsum_orig, tendsto_nhds_unique hLHS hRHS'⟩

theorem integrableOn_abel (m : ℕ) (W : ℝ → ℝ)
    (hW_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ W x)
    (hW_anti : ∀ {x y : ℝ}, 0 < x → x ≤ y → W y ≤ W x)
    (hW_cont : ContinuousOn W (Set.Ioi 0))
    (hW_decay : ∀ x : ℝ, 0 < x → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n →
        |W ((n : ℝ) * x)| ≤ C * Real.exp (-(((m : ℝ) + 1) / 2) *
          ((n : ℝ) * x) ^ (1 / ((m : ℝ) + 1))))
    (hW_diff_int : ∀ n : ℕ, 1 ≤ n →
      ∫⁻ x in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x)) ≤
        ENNReal.ofReal (2 / (((n : ℝ) + 1) ^ 2)))
    (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (hsum : Summable (fun n : ℕ ↦
      ‖∑ k ∈ Finset.range (n + 1), a k‖ / (((n : ℝ) + 1) ^ 2))) :
    IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, a n * (W ((n : ℝ) * x) : ℂ)) (Set.Ioc 0 1) := by
  have hsum' : Summable (fun n : ℕ ↦ ‖partialSum a n‖ / (((n : ℝ) + 1) ^ 2)) := hsum
  have hterm_cont : ∀ n : ℕ, ContinuousOn (fun x : ℝ ↦ a n * (W ((n : ℝ) * x) : ℂ)) (Set.Ioc 0 1) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [ha0, zero_mul]
      exact continuousOn_const
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hmul_cont : ContinuousOn (fun x : ℝ ↦ (n : ℝ) * x) (Set.Ioc 0 1) :=
        continuousOn_const.mul continuousOn_id
      have hmaps : Set.MapsTo (fun x : ℝ ↦ (n : ℝ) * x) (Set.Ioc 0 1) (Set.Ioi 0) := by
        intro x hx
        exact mul_pos hn_pos hx.1
      have hW_comp : ContinuousOn (fun x : ℝ ↦ W ((n : ℝ) * x)) (Set.Ioc 0 1) :=
        hW_cont.comp hmul_cont hmaps
      exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hW_comp)
  have haesm : AEStronglyMeasurable
      (fun x : ℝ ↦ ∑' n : ℕ, a n * (W ((n : ℝ) * x) : ℂ))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N x ↦ ∑ n ∈ Finset.range N, a n * (W ((n : ℝ) * x) : ℂ)) ?_ ?_
    · intro N
      have hcont : ContinuousOn (fun x : ℝ ↦ ∑ n ∈ Finset.range N, a n * (W ((n : ℝ) * x) : ℂ))
          (Set.Ioc 0 1) :=
        continuousOn_finsetSum _ (fun n _ ↦ hterm_cont n)
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Eventually.of_forall (fun x hx ↦ ?_)
      exact (summable_and_tsum_abel m W hW_nonneg hW_anti hW_decay a hsum' hx.1).1.hasSum.tendsto_sum_nat
  have hfin : HasFiniteIntegral
      (fun x : ℝ ↦ ∑' n : ℕ, a n * (W ((n : ℝ) * x) : ℂ))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [HasFiniteIntegral]
    have hpt : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        ‖∑' n : ℕ, a n * (W ((n : ℝ) * x) : ℂ)‖ₑ ≤
          ∑' n : ℕ, ‖partialSum a n‖ₑ *
            ENNReal.ofReal (W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x)) := by
      intro x hx
      rw [(summable_and_tsum_abel m W hW_nonneg hW_anti hW_decay a hsum' hx.1).2]
      calc
        ‖∑' n : ℕ, partialSum a n * ((W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ)‖ₑ
            ≤ ∑' n : ℕ,
                ‖partialSum a n * ((W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ)‖ₑ :=
              enorm_tsum_le_tsum_enorm
        _ = ∑' n : ℕ, ‖partialSum a n‖ₑ *
              ENNReal.ofReal (W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x)) := by
            refine tsum_congr (fun n ↦ ?_)
            rcases eq_or_ne n 0 with rfl | hn
            · simp [partialSum_zero ha0]
            · have hnx_pos : 0 < (n : ℝ) * x := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx.1
              have hnx_le : (n : ℝ) * x ≤ ((n + 1 : ℕ) : ℝ) * x :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hx.1.le
              have hdiff_nonneg : 0 ≤ W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x) :=
                sub_nonneg.mpr (hW_anti hnx_pos hnx_le)
              rw [enorm_mul]
              congr 1
              rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hdiff_nonneg]
    have hmeas_term : ∀ n : ℕ, AEMeasurable
        (fun x : ℝ ↦ ‖partialSum a n‖ₑ *
          ENNReal.ofReal (W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x)))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [partialSum_zero ha0]
      · have hW_cont_n : ContinuousOn (fun x : ℝ ↦ W ((n : ℝ) * x)) (Set.Ioc 0 1) := by
          refine hW_cont.comp (continuousOn_const.mul continuousOn_id) (fun x hx ↦ ?_)
          exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx.1
        have hW_cont_succ : ContinuousOn (fun x : ℝ ↦ W (((n + 1 : ℕ) : ℝ) * x)) (Set.Ioc 0 1) := by
          refine hW_cont.comp (continuousOn_const.mul continuousOn_id) (fun x hx ↦ ?_)
          exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hx.1
        have hdiff_meas : AEMeasurable
            (fun x : ℝ ↦ W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x))
            (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          (hW_cont_n.sub hW_cont_succ).aemeasurable measurableSet_Ioc
        exact (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hdiff_meas).const_mul _
    have hle1 : ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖∑' n : ℕ, a n * (W ((n : ℝ) * x) : ℂ)‖ₑ ≤
        ∫⁻ x in Set.Ioc (0 : ℝ) 1,
          ∑' n : ℕ, ‖partialSum a n‖ₑ *
            ENNReal.ofReal (W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x)) := by
      refine lintegral_mono_ae ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall hpt
    have htonelli : ∫⁻ x in Set.Ioc (0 : ℝ) 1,
          ∑' n : ℕ, ‖partialSum a n‖ₑ *
            ENNReal.ofReal (W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x)) =
        ∑' n : ℕ, ‖partialSum a n‖ₑ *
          ∫⁻ x in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x)) := by
      rw [lintegral_tsum hmeas_term]
      refine tsum_congr (fun n ↦ ?_)
      rcases eq_or_ne n 0 with rfl | hn
      · simp [partialSum_zero ha0]
      · refine lintegral_const_mul'' _ ?_
        have hW_cont_n : ContinuousOn (fun x : ℝ ↦ W ((n : ℝ) * x)) (Set.Ioc 0 1) := by
          refine hW_cont.comp (continuousOn_const.mul continuousOn_id) (fun x hx ↦ ?_)
          exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx.1
        have hW_cont_succ : ContinuousOn (fun x : ℝ ↦ W (((n + 1 : ℕ) : ℝ) * x)) (Set.Ioc 0 1) := by
          refine hW_cont.comp (continuousOn_const.mul continuousOn_id) (fun x hx ↦ ?_)
          exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hx.1
        exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          ((hW_cont_n.sub hW_cont_succ).aemeasurable measurableSet_Ioc)
    have hle2 : ∑' n : ℕ, ‖partialSum a n‖ₑ *
          ∫⁻ x in Set.Ioc (0 : ℝ) 1,
            ENNReal.ofReal (W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x)) ≤
        ∑' n : ℕ, ENNReal.ofReal (2 * (‖partialSum a n‖ / (((n : ℝ) + 1) ^ 2))) := by
      refine ENNReal.tsum_le_tsum (fun n ↦ ?_)
      rcases eq_or_ne n 0 with rfl | hn
      · simp [partialSum_zero ha0]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        calc
          ‖partialSum a n‖ₑ *
              ∫⁻ x in Set.Ioc (0 : ℝ) 1,
                ENNReal.ofReal (W ((n : ℝ) * x) - W (((n + 1 : ℕ) : ℝ) * x))
              ≤ ‖partialSum a n‖ₑ * ENNReal.ofReal (2 / (((n : ℝ) + 1) ^ 2)) := by
            gcongr
            exact hW_diff_int n hn1
          _ = ENNReal.ofReal (‖partialSum a n‖ * (2 / (((n : ℝ) + 1) ^ 2))) := by
            rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
          _ = ENNReal.ofReal (2 * (‖partialSum a n‖ / (((n : ℝ) + 1) ^ 2))) := by
            congr 1; ring
    have hlt : ∑' n : ℕ, ENNReal.ofReal (2 * (‖partialSum a n‖ / (((n : ℝ) + 1) ^ 2))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) (hsum'.mul_left 2)]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt (hle1.trans (htonelli.le.trans hle2)) hlt
  exact ⟨haesm, hfin⟩

end AbelSummation


theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R3.H2 := by
  intro m a ha0 hsum
  exact AbelSummation.integrableOn_abel m (AbelKernel.W m)
    (fun x _ ↦ AbelKernel.W_nonneg m x)
    (fun hx hxy ↦ AbelKernel.W_antitone m hx hxy)
    (AbelKernel.W_continuousOn m)
    (fun x hx ↦ AbelKernel.W_decay m x hx)
    (fun n hn ↦ by simpa [Nat.cast_add, Nat.cast_one] using AbelKernel.lintegral_W_diff_le m n hn)
    a ha0 hsum
