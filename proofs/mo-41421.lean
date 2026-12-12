import OMAStatements.S_mo_41421

/-!
# MathOverflow 41421: proof

The solution is the Fourier sine series
`u(t, x) = ∑_{k ≥ 0} b_k e^{-λ_k t} sin(ω_k x)`, with `ω_k = (2k+1)π`, `λ_k = ω_k²` and
`b_k = 4/ω_k` (the sine coefficients of the constant `1` on `[0, 1]`).

* Boundary values: `sin 0 = 0` and `sin((2k+1)π) = 0`.
* Heat equation: for `t > 0` the series may be differentiated termwise (the derivatives are
  dominated by `ω_k^2 e^{-λ_k τ}`, `τ > 0`, which is summable), and both `∂_t` and `∂_x²`
  multiply the `k`-th term by `-λ_k`.
* Smoothness up to the boundary: near a time `t₁ > 0`, multiply each term by a smooth cutoff
  `χ(t)` equal to `1` near `t₁` and supported in `t ≥ t₁/2`. By the Leibniz rule every
  derivative of order `n` of the `k`-th term is bounded on all of `ℝ²` by
  `C_n (1 + ω_k)^{3n} e^{-λ_k t₁/2}`, which is summable in `k`, so the series of cutoff terms is
  `C^∞` on `ℝ²` (`contDiff_tsum`); it agrees with `u` near `(t₁, x)`.
* Initial value in `L²`: by orthogonality of `sin(ω_k x)` on `[0, 1]` and
  `∑ b_k²/2 = (8/π²) ∑ 1/(2k+1)² = 1` (from `∑ 1/n² = π²/6`),
  `∫_0^1 (u(t, x) - 1)² dx = ∑_k b_k² (1 - e^{-λ_k t})² / 2`, which tends to `0` as `t → 0⁺` by
  dominated convergence.
-/

open Filter Topology Real
open scoped ContDiff

namespace OMA.P_mo_41421

/-- Frequencies `ω_k = (2k+1)π`. -/
noncomputable def om (k : ℕ) : ℝ := (2 * k + 1) * π
/-- Decay rates `λ_k = ω_k^2`. -/
noncomputable def lam (k : ℕ) : ℝ := om k ^ 2
/-- Sine coefficients of the constant `1` on `[0,1]`: `b_k = 4 / ω_k`. -/
noncomputable def coef (k : ℕ) : ℝ := 4 / om k
/-- The `k`-th term of the series solution. -/
noncomputable def term (k : ℕ) (t x : ℝ) : ℝ :=
  coef k * Real.exp (-lam k * t) * Real.sin (om k * x)
/-- The series solution `u(t,x) = ∑ b_k e^{-λ_k t} sin(ω_k x)`. -/
noncomputable def U (t x : ℝ) : ℝ := ∑' k, term k t x

lemma om_pos (k : ℕ) : 0 < om k := by unfold om; positivity

lemma om_ge (k : ℕ) : π ≤ om k := by
  unfold om
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  nlinarith [pi_pos]

lemma coef_pos (k : ℕ) : 0 < coef k := div_pos (by norm_num) (om_pos k)

lemma coef_le (k : ℕ) : coef k ≤ 2 := by
  unfold coef
  rw [div_le_iff₀ (om_pos k)]
  nlinarith [om_ge k, pi_gt_three]

lemma coef_mul_om (k : ℕ) : coef k * om k = 4 := by
  unfold coef
  field_simp [(om_pos k).ne']

lemma lam_pos (k : ℕ) : 0 < lam k := by unfold lam; exact pow_pos (om_pos k) 2

lemma lam_ge (k : ℕ) : π ^ 2 * ((k : ℝ) + 1) ≤ lam k := by
  unfold lam om
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have : ((k : ℝ) + 1) ≤ (2 * k + 1) ^ 2 := by nlinarith
  calc π ^ 2 * ((k : ℝ) + 1) ≤ π ^ 2 * (2 * k + 1) ^ 2 := by gcongr
    _ = ((2 * k + 1) * π) ^ 2 := by ring

lemma one_add_om_le (k : ℕ) : 1 + om k ≤ 8 * ((k : ℝ) + 1) := by
  unfold om
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  nlinarith [pi_lt_four, pi_pos]

lemma lam_le (k : ℕ) : lam k ≤ (1 + om k) ^ 2 := by
  unfold lam
  nlinarith [om_pos k]

/-- The basic summability estimate: polynomial growth in `ω_k` against `e^{-λ_k τ}`. -/
lemma summable_main (p : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun k : ℕ => (1 + om k) ^ p * Real.exp (-lam k * τ)) := by
  have hr : 0 < π ^ 2 * τ := by positivity
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p * Real.exp (-(π ^ 2 * τ) * ((n : ℝ) + 1))) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul p hr)
    simpa using this
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (by linarith [om_pos k]) _) (Real.exp_pos _).le)
    (fun k => ?_) (hs.mul_left (8 ^ p))
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : (1 + om k) ^ p ≤ 8 ^ p * ((k : ℝ) + 1) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [om_pos k]) (one_add_om_le k) p
  have h2 : Real.exp (-lam k * τ) ≤ Real.exp (-(π ^ 2 * τ) * ((k : ℝ) + 1)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [lam_ge k]
  calc (1 + om k) ^ p * Real.exp (-lam k * τ)
      ≤ (8 ^ p * ((k : ℝ) + 1) ^ p) * Real.exp (-(π ^ 2 * τ) * ((k : ℝ) + 1)) := by
        gcongr
    _ = 8 ^ p * (((k : ℝ) + 1) ^ p * Real.exp (-(π ^ 2 * τ) * ((k : ℝ) + 1))) := by ring

lemma summable_exp {τ : ℝ} (hτ : 0 < τ) : Summable (fun k : ℕ => Real.exp (-lam k * τ)) := by
  simpa using summable_main 0 hτ

/-! ### Boundary values -/

lemma U_zero (t : ℝ) : U t 0 = 0 := by simp [U, term]

lemma sin_om (k : ℕ) : Real.sin (om k) = 0 := by
  have := Real.sin_nat_mul_pi (2 * k + 1)
  unfold om
  push_cast at this
  exact this

lemma U_one (t : ℝ) : U t 1 = 0 := by
  have : ∀ k, term k t 1 = 0 := fun k => by
    unfold term
    rw [mul_one, sin_om, mul_zero]
  simp [U, this]

lemma term_abs_le (k : ℕ) (t x : ℝ) : |term k t x| ≤ coef k * Real.exp (-lam k * t) := by
  unfold term
  rw [abs_mul, abs_mul, abs_of_pos (coef_pos k), abs_of_pos (Real.exp_pos _)]
  have h1 : |Real.sin (om k * x)| ≤ 1 := abs_sin_le_one _
  have h2 : 0 ≤ coef k * Real.exp (-lam k * t) := (mul_pos (coef_pos k) (Real.exp_pos _)).le
  nlinarith

lemma summable_term {t : ℝ} (ht : 0 < t) (x : ℝ) : Summable (fun k => term k t x) := by
  refine ((summable_exp ht).mul_left 2).of_norm_bounded (fun k => ?_)
  rw [Real.norm_eq_abs]
  have := term_abs_le k t x
  have := coef_le k
  have := Real.exp_pos (-lam k * t)
  nlinarith

/-! ### Derivatives in `x` -/

lemma hasDerivAt_sin_om (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y => Real.sin (om k * y)) (Real.cos (om k * y) * om k) y := by
  have h := ((hasDerivAt_id' y).const_mul (om k)).sin
  simpa using h

lemma hasDerivAt_cos_om (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y => Real.cos (om k * y)) (-Real.sin (om k * y) * om k) y := by
  have h := ((hasDerivAt_id' y).const_mul (om k)).cos
  simpa using h

lemma deriv_U_x {t : ℝ} (ht : 0 < t) :
    deriv (fun y => U t y) =
      fun y => ∑' k, coef k * Real.exp (-lam k * t) * (Real.cos (om k * y) * om k) := by
  have hd : ∀ k y, HasDerivAt (fun y => term k t y)
      (coef k * Real.exp (-lam k * t) * (Real.cos (om k * y) * om k)) y := fun k y =>
    (hasDerivAt_sin_om k y).const_mul (coef k * Real.exp (-lam k * t))
  have key := deriv_tsum (𝕜 := ℝ) (u := fun k => 4 * Real.exp (-lam k * t)) (y₀ := 0)
    (g := fun k y => term k t y) ((summable_exp ht).mul_left 4)
    (fun k => fun y => (hd k y).differentiableAt)
    (fun k y => by
      rw [(hd k y).deriv, Real.norm_eq_abs]
      have h1 : |Real.cos (om k * y)| ≤ 1 := abs_cos_le_one _
      have h2 : coef k * Real.exp (-lam k * t) * om k = 4 * Real.exp (-lam k * t) := by
        rw [mul_right_comm, coef_mul_om]
      have h3 : 0 ≤ coef k * Real.exp (-lam k * t) * om k := by
        rw [h2]; exact (mul_pos (by norm_num) (Real.exp_pos _)).le
      have h4 : |coef k * Real.exp (-lam k * t) * (Real.cos (om k * y) * om k)|
          = coef k * Real.exp (-lam k * t) * om k * |Real.cos (om k * y)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (coef_pos k), abs_of_pos (Real.exp_pos _),
          abs_of_pos (om_pos k)]
        ring
      rw [h4, ← h2]
      exact mul_le_of_le_one_right h3 h1)
    (by simp [term])
  have hU : (fun y => U t y) = fun y => ∑' k, term k t y := rfl
  rw [hU, key]
  funext y
  exact tsum_congr fun k => (hd k y).deriv

lemma deriv_deriv_U_x {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (deriv (fun y => U t y)) x = ∑' k, -lam k * term k t x := by
  rw [deriv_U_x ht]
  have hd : ∀ k y, HasDerivAt
      (fun y => coef k * Real.exp (-lam k * t) * (Real.cos (om k * y) * om k))
      (coef k * Real.exp (-lam k * t) * ((-Real.sin (om k * y) * om k) * om k)) y := fun k y =>
    ((hasDerivAt_cos_om k y).mul_const (om k)).const_mul (coef k * Real.exp (-lam k * t))
  have key := deriv_tsum (𝕜 := ℝ) (u := fun k => 4 * ((1 + om k) ^ 1 * Real.exp (-lam k * t)))
    (y₀ := 0)
    (g := fun k y => coef k * Real.exp (-lam k * t) * (Real.cos (om k * y) * om k))
    ((summable_main 1 ht).mul_left 4)
    (fun k => fun y => (hd k y).differentiableAt)
    (fun k y => by
      rw [(hd k y).deriv, Real.norm_eq_abs]
      have h1 : |Real.sin (om k * y)| ≤ 1 := abs_sin_le_one _
      have h2 : coef k * om k = 4 := coef_mul_om k
      have he := Real.exp_pos (-lam k * t)
      have ho := om_pos k
      have h4 : |coef k * Real.exp (-lam k * t) * ((-Real.sin (om k * y) * om k) * om k)|
          = 4 * Real.exp (-lam k * t) * om k * |Real.sin (om k * y)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (coef_pos k),
          abs_of_pos he, abs_of_pos ho, ← h2]
        ring
      rw [h4, pow_one]
      have h5 : 0 ≤ 4 * Real.exp (-lam k * t) * om k := by positivity
      have h6 : 4 * Real.exp (-lam k * t) * om k * |Real.sin (om k * y)|
          ≤ 4 * Real.exp (-lam k * t) * om k := mul_le_of_le_one_right h5 h1
      nlinarith)
    (by
      have hz : ∀ k, coef k * Real.exp (-lam k * t) * (Real.cos (om k * 0) * om k)
          = 4 * Real.exp (-lam k * t) := fun k => by
        rw [mul_zero, Real.cos_zero, one_mul, mul_right_comm, coef_mul_om]
      simp_rw [hz]
      exact (summable_exp ht).mul_left 4)
  rw [key]
  refine tsum_congr fun k => ?_
  rw [(hd k x).deriv]
  unfold term lam
  ring

/-! ### Derivative in `t` -/

lemma hasDerivAt_U_t {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => U s x) (∑' k, -lam k * term k t x) t := by
  have hd : ∀ k s, HasDerivAt (fun s => term k s x)
      (-lam k * term k s x) s := by
    intro k s
    have h := ((hasDerivAt_id' s).const_mul (-lam k)).exp
    have h2 := (h.const_mul (coef k)).mul_const (Real.sin (om k * x))
    have hf : (fun s => term k s x) =
        fun y => coef k * Real.exp (-lam k * y) * Real.sin (om k * x) := rfl
    rw [hf]
    refine h2.congr_deriv ?_
    show coef k * (Real.exp (-lam k * s) * (-lam k * 1)) * Real.sin (om k * x)
      = -lam k * (coef k * Real.exp (-lam k * s) * Real.sin (om k * x))
    ring
  have hτ : 0 < t / 2 := by positivity
  have key := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
    (u := fun k => 2 * ((1 + om k) ^ 2 * Real.exp (-lam k * (t / 2))))
    (g := fun k s => term k s x) (g' := fun k s => -lam k * term k s x)
    (t := Set.Ioi (t / 2)) (y₀ := t) (y := t)
    ((summable_main 2 hτ).mul_left 2) isOpen_Ioi isPreconnected_Ioi
    (fun k s _ => hd k s)
    (fun k s hs => by
      have hs' : t / 2 < s := hs
      rw [Real.norm_eq_abs]
      unfold term
      have h1 : |Real.sin (om k * x)| ≤ 1 := abs_sin_le_one _
      have he : Real.exp (-lam k * s) ≤ Real.exp (-lam k * (t / 2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [lam_pos k]
      have hl := lam_le k
      have hc := coef_le k
      have hc0 := coef_pos k
      have hl0 := lam_pos k
      have he0 := Real.exp_pos (-lam k * s)
      calc |-lam k * (coef k * Real.exp (-lam k * s) * Real.sin (om k * x))|
          = lam k * coef k * Real.exp (-lam k * s) * |Real.sin (om k * x)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hl0, abs_of_pos hc0,
              abs_of_pos he0]
            ring
        _ ≤ lam k * coef k * Real.exp (-lam k * s) * 1 := by gcongr
        _ ≤ (1 + om k) ^ 2 * 2 * Real.exp (-lam k * (t / 2)) := by
            rw [mul_one]
            gcongr
        _ = 2 * ((1 + om k) ^ 2 * Real.exp (-lam k * (t / 2))) := by ring)
    (by show t / 2 < t; linarith)
    ((summable_exp ht).mul_left 2 |>.of_norm_bounded (fun k => by
      rw [Real.norm_eq_abs]
      unfold term
      have h1 : |Real.sin (om k * x)| ≤ 1 := abs_sin_le_one _
      have hc := coef_le k
      have hc0 := coef_pos k
      have he0 := Real.exp_pos (-lam k * t)
      calc |coef k * Real.exp (-lam k * t) * Real.sin (om k * x)|
          = coef k * Real.exp (-lam k * t) * |Real.sin (om k * x)| := by
            rw [abs_mul, abs_mul, abs_of_pos hc0, abs_of_pos he0]
        _ ≤ coef k * Real.exp (-lam k * t) * 1 := by gcongr
        _ ≤ 2 * Real.exp (-lam k * t) := by nlinarith))
    (by show t / 2 < t; linarith)
  exact key

lemma heat_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun s => U s x) t = deriv (deriv (fun y => U t y)) x := by
  rw [(hasDerivAt_U_t ht x).deriv, deriv_deriv_U_x ht x]


/-! ### The initial value in `L²` -/

lemma integral_tsum_of_bound {f : ℕ → ℝ → ℝ} (hf : ∀ k, Continuous (f k)) {u : ℕ → ℝ}
    (hu : Summable u) (hb : ∀ k x, |f k x| ≤ u k) :
    ∫ x in (0 : ℝ)..1, ∑' k, f k x = ∑' k, ∫ x in (0 : ℝ)..1, f k x := by
  have h := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm (a := 0) (b := 1)
    (f := fun k => (⟨f k, hf k⟩ : C(ℝ, ℝ))) (by
      refine hu.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      have hu0 : 0 ≤ u k := (abs_nonneg _).trans (hb k 0)
      refine (ContinuousMap.norm_le _ hu0).mpr (fun x => ?_)
      simpa [Real.norm_eq_abs] using hb k x)
  simpa using h.symm

lemma cos_om (k : ℕ) : Real.cos (om k) = -1 := by
  have := Real.cos_nat_mul_pi (2 * k + 1)
  unfold om
  push_cast at this
  rw [this, pow_succ, pow_mul]
  norm_num

lemma integral_sin_mul (c : ℝ) (hc : c ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.sin (c * x) = (1 - Real.cos c) / c := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) hc, integral_sin]
  simp only [mul_zero, mul_one, Real.cos_zero, smul_eq_mul]
  field_simp

lemma integral_cos_mul (c : ℝ) (hc : c ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (c * x) = Real.sin c / c := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
  simp only [mul_zero, mul_one, Real.sin_zero, sub_zero, smul_eq_mul]
  field_simp

lemma integral_sin_om (k : ℕ) : ∫ x in (0 : ℝ)..1, Real.sin (om k * x) = 2 / om k := by
  rw [integral_sin_mul _ (om_pos k).ne', cos_om]
  ring

lemma integral_sin_om_mul_sin_om (j k : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.sin (om j * x) * Real.sin (om k * x) = if j = k then 1 / 2 else 0 := by
  have hprod : ∀ x, Real.sin (om j * x) * Real.sin (om k * x)
      = (Real.cos ((om j - om k) * x) - Real.cos ((om j + om k) * x)) / 2 := by
    intro x
    rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun x => Real.cos ((om j - om k) * x))).intervalIntegrable 0 1)
    ((by fun_prop : Continuous (fun x => Real.cos ((om j + om k) * x))).intervalIntegrable 0 1)]
  have hsum : om j + om k ≠ 0 := by linarith [om_pos j, om_pos k]
  have hplus : ∫ x in (0 : ℝ)..1, Real.cos ((om j + om k) * x) = 0 := by
    rw [integral_cos_mul _ hsum]
    have : Real.sin (om j + om k) = 0 := by
      have h := Real.sin_nat_mul_pi (2 * (j + k + 1))
      unfold om
      push_cast at h
      rw [show (2 * (j : ℝ) + 1) * π + (2 * k + 1) * π = (2 * ((j : ℝ) + k + 1)) * π by ring]
      exact h
    rw [this, zero_div]
  rw [hplus, sub_zero]
  split_ifs with hjk
  · subst hjk
    simp
  · have hne : om j - om k ≠ 0 := by
      unfold om
      intro h
      apply hjk
      have : (j : ℝ) = k := by nlinarith [pi_pos]
      exact_mod_cast this
    rw [integral_cos_mul _ hne]
    have : Real.sin (om j - om k) = 0 := by
      have h := Real.sin_int_mul_pi (2 * ((j : ℤ) - k))
      unfold om
      push_cast at h
      rw [show (2 * (j : ℝ) + 1) * π - (2 * k + 1) * π = (2 * ((j : ℝ) - k)) * π by ring]
      exact h
    rw [this]
    simp

/-- `∑ 1/(2k+1)^2 = π^2/8`. -/
lemma hasSum_odd_inv_sq : HasSum (fun k : ℕ => 1 / ((2 * (k : ℝ) + 1)) ^ 2) (π ^ 2 / 8) := by
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2 with hfdef
  have hz : HasSum f (π ^ 2 / 6) := hasSum_zeta_two
  have he : HasSum (fun k : ℕ => f (2 * k)) (π ^ 2 / 24) := by
    have e1 : (fun k : ℕ => f (2 * k)) = fun k : ℕ => 1 / 4 * f k := by
      funext k
      simp only [hfdef, Nat.cast_mul, Nat.cast_ofNat]
      rcases eq_or_ne (k : ℝ) 0 with h0 | h0
      · simp [h0]
      · field_simp
        ring
    rw [e1, show (π ^ 2 / 24 : ℝ) = 1 / 4 * (π ^ 2 / 6) by ring]
    exact hz.mul_left (1 / 4)
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by
    simp only at h
    omega
  have hos : Summable (fun k : ℕ => f (2 * k + 1)) := hz.summable.comp_injective hinj
  have hall : HasSum f (π ^ 2 / 24 + ∑' k : ℕ, f (2 * k + 1)) :=
    HasSum.even_add_odd he hos.hasSum
  have huniq : π ^ 2 / 6 = π ^ 2 / 24 + ∑' k : ℕ, f (2 * k + 1) := hz.unique hall
  have hval : ∑' k : ℕ, f (2 * k + 1) = π ^ 2 / 8 := by linarith
  have h2 : HasSum (fun k : ℕ => f (2 * k + 1)) (π ^ 2 / 8) := hval ▸ hos.hasSum
  have hfo : (fun k : ℕ => f (2 * k + 1)) = fun k : ℕ => 1 / ((2 * (k : ℝ) + 1)) ^ 2 := by
    funext k
    simp [hfdef]
  rw [hfo] at h2
  exact h2

lemma hasSum_coef_sq : HasSum (fun k => coef k ^ 2 / 2) 1 := by
  have h := hasSum_odd_inv_sq.mul_left (8 / π ^ 2)
  have hπ : π ≠ 0 := pi_pos.ne'
  have hf : (fun k => coef k ^ 2 / 2) = fun k : ℕ => 8 / π ^ 2 * (1 / ((2 * (k : ℝ) + 1)) ^ 2) := by
    funext k
    unfold coef om
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hv : (8 / π ^ 2 * (π ^ 2 / 8) : ℝ) = 1 := by field_simp
  rw [hv] at h
  rw [hf]
  exact h

lemma continuous_term (k : ℕ) (t : ℝ) : Continuous (fun x => term k t x) := by
  unfold term
  fun_prop

lemma continuous_U {t : ℝ} (ht : 0 < t) : Continuous (fun x => U t x) :=
  continuous_tsum (fun k => continuous_term k t) ((summable_exp ht).mul_left 2)
    (fun k x => by
      rw [Real.norm_eq_abs]
      have := term_abs_le k t x
      have := coef_le k
      have := Real.exp_pos (-lam k * t)
      nlinarith)

lemma U_abs_le {t : ℝ} (ht : 0 < t) (x : ℝ) :
    |U t x| ≤ ∑' k, coef k * Real.exp (-lam k * t) := by
  have hs : Summable (fun k => coef k * Real.exp (-lam k * t)) :=
    ((summable_exp ht).mul_left 2).of_nonneg_of_le
      (fun k => (mul_pos (coef_pos k) (Real.exp_pos _)).le)
      (fun k => by have := coef_le k; have := Real.exp_pos (-lam k * t); nlinarith)
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (summable_term ht x).norm).trans ?_
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_term ht x).norm hs
  rw [Real.norm_eq_abs]
  exact term_abs_le k t x


lemma summable_c {t : ℝ} (ht : 0 < t) : Summable (fun k => coef k * Real.exp (-lam k * t)) :=
  ((summable_exp ht).mul_left 2).of_nonneg_of_le
    (fun k => (mul_pos (coef_pos k) (Real.exp_pos _)).le)
    (fun k => by have := coef_le k; have := Real.exp_pos (-lam k * t); nlinarith)

lemma integral_term (k : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, term k t x = coef k * Real.exp (-lam k * t) * (2 / om k) := by
  unfold term
  rw [intervalIntegral.integral_const_mul, integral_sin_om]

lemma integral_U {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..1, U t x = ∑' k, coef k * Real.exp (-lam k * t) * (2 / om k) := by
  unfold U
  rw [integral_tsum_of_bound (fun k => continuous_term k t) (summable_c ht)
    (fun k x => term_abs_le k t x)]
  exact tsum_congr fun k => integral_term k t

lemma integral_term_mul_sin (k j : ℕ) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, term k t x * Real.sin (om j * x)
      = if k = j then coef k * Real.exp (-lam k * t) / 2 else 0 := by
  have h : ∀ x, term k t x * Real.sin (om j * x)
      = coef k * Real.exp (-lam k * t) * (Real.sin (om k * x) * Real.sin (om j * x)) := by
    intro x; unfold term; ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_sin_om_mul_sin_om]
  split_ifs <;> ring

lemma integral_U_mul_sin {t : ℝ} (ht : 0 < t) (j : ℕ) :
    ∫ x in (0 : ℝ)..1, U t x * Real.sin (om j * x) = coef j * Real.exp (-lam j * t) / 2 := by
  have h : ∀ x, U t x * Real.sin (om j * x) = ∑' k, term k t x * Real.sin (om j * x) := by
    intro x; unfold U; rw [tsum_mul_right]
  simp_rw [h]
  rw [integral_tsum_of_bound (u := fun k => coef k * Real.exp (-lam k * t))
    (f := fun k x => term k t x * Real.sin (om j * x))
    (fun k => (continuous_term k t).mul (by fun_prop)) (summable_c ht)
    (fun k x => by
      rw [abs_mul]
      have h1 := term_abs_le k t x
      have h2 : |Real.sin (om j * x)| ≤ 1 := abs_sin_le_one _
      have h3 := abs_nonneg (term k t x)
      nlinarith)]
  simp_rw [integral_term_mul_sin]
  rw [tsum_ite_eq]

lemma integral_U_sq {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..1, U t x ^ 2 = ∑' k, (coef k * Real.exp (-lam k * t)) ^ 2 / 2 := by
  set S := ∑' k, coef k * Real.exp (-lam k * t) with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun k => (mul_pos (coef_pos k) (Real.exp_pos _)).le
  have h : ∀ x, U t x ^ 2 = ∑' j, term j t x * U t x := by
    intro x
    rw [sq, tsum_mul_right]
    rfl
  simp_rw [h]
  rw [integral_tsum_of_bound (u := fun j => coef j * Real.exp (-lam j * t) * S)
    (f := fun j x => term j t x * U t x)
    (fun j => (continuous_term j t).mul (continuous_U ht)) ((summable_c ht).mul_right S)
    (fun j x => by
      rw [abs_mul]
      have h1 := term_abs_le j t x
      have h2 := U_abs_le ht x
      have h3 := abs_nonneg (term j t x)
      have h4 := abs_nonneg (U t x)
      have h5 : 0 ≤ coef j * Real.exp (-lam j * t) := (mul_pos (coef_pos j) (Real.exp_pos _)).le
      calc |term j t x| * |U t x| ≤ (coef j * Real.exp (-lam j * t)) * |U t x| := by gcongr
        _ ≤ (coef j * Real.exp (-lam j * t)) * S := by gcongr)]
  refine tsum_congr fun j => ?_
  have hj : ∀ x, term j t x * U t x
      = coef j * Real.exp (-lam j * t) * (U t x * Real.sin (om j * x)) := by
    intro x; unfold term; ring
  simp_rw [hj]
  rw [intervalIntegral.integral_const_mul, integral_U_mul_sin ht j]
  ring

lemma integral_sq_sub_one {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..1, (U t x - 1) ^ 2
      = ∑' k, (coef k * (1 - Real.exp (-lam k * t))) ^ 2 / 2 := by
  have hc : Continuous (fun x => U t x) := continuous_U ht
  have hexp : ∀ x, (U t x - 1) ^ 2 = U t x ^ 2 - 2 * U t x + 1 := fun x => by ring
  simp_rw [hexp]
  have hc1 : Continuous (fun x => U t x ^ 2 - 2 * U t x) := by fun_prop
  have hc2 : Continuous (fun x => U t x ^ 2) := by fun_prop
  have hc3 : Continuous (fun x => 2 * U t x) := by fun_prop
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1),
    intervalIntegral.integral_sub (hc2.intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, integral_U_sq ht, integral_U ht]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hs1 : Summable (fun k => (coef k * Real.exp (-lam k * t)) ^ 2 / 2) :=
    hasSum_coef_sq.summable.of_nonneg_of_le (fun k => by positivity) (fun k => by
      have h1 : 0 < Real.exp (-lam k * t) := Real.exp_pos _
      have h2 : Real.exp (-lam k * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [lam_pos k]
      have h3 := coef_pos k
      have : (coef k * Real.exp (-lam k * t)) ^ 2 ≤ coef k ^ 2 := by
        rw [mul_pow]; nlinarith [pow_le_one₀ h1.le h2 (n := 2), sq_nonneg (coef k)]
      linarith)
  have hs2 : Summable (fun k => coef k * Real.exp (-lam k * t) * (2 / om k)) := by
    have : ∀ k, coef k * Real.exp (-lam k * t) * (2 / om k)
        = coef k ^ 2 / 2 * Real.exp (-lam k * t) := fun k => by
      unfold coef; field_simp [(om_pos k).ne']; ring
    simp_rw [this]
    exact hasSum_coef_sq.summable.of_nonneg_of_le
      (fun k => by have := coef_pos k; have := Real.exp_pos (-lam k * t); positivity)
      (fun k => by
        have h1 : Real.exp (-lam k * t) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [lam_pos k]
        have : 0 ≤ coef k ^ 2 / 2 := by positivity
        exact mul_le_of_le_one_right this h1)
  have hA := hs1.hasSum
  have hB := hs2.hasSum
  have hC := hasSum_coef_sq
  have hall := (hA.sub (hB.mul_left 2)).add hC
  rw [← hall.tsum_eq]
  refine tsum_congr fun k => ?_
  have ho := (om_pos k).ne'
  unfold coef
  field_simp
  ring

lemma tendsto_L2 :
    Tendsto (fun t => ∫ x in (0 : ℝ)..1, (U t x - 1) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t => ∑' k, (coef k * (1 - Real.exp (-lam k * t))) ^ 2 / 2)
      (𝓝[>] 0) (𝓝 (∑' k : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => coef k ^ 2 / 2)
      hasSum_coef_sq.summable (fun k => ?_) ?_
    · have hcont : Continuous (fun t : ℝ => (coef k * (1 - Real.exp (-lam k * t))) ^ 2 / 2) := by
        fun_prop
      have h0 : (coef k * (1 - Real.exp (-lam k * 0))) ^ 2 / 2 = 0 := by simp
      have := hcont.tendsto 0
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      intro k
      have ht' : 0 < t := ht
      have h1 : 0 < Real.exp (-lam k * t) := Real.exp_pos _
      have h2 : Real.exp (-lam k * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [lam_pos k]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h3 : (1 - Real.exp (-lam k * t)) ^ 2 ≤ 1 := by nlinarith
      have h4 : 0 ≤ coef k ^ 2 := sq_nonneg _
      rw [mul_pow]
      nlinarith
  rw [tsum_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (integral_sq_sub_one ht).symm


/-! ### Smoothness for positive times -/

lemma natCast_le_infty (m : ℕ) : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast le_top

lemma abs_iteratedDeriv_sin_le (m : ℕ) (y : ℝ) : |iteratedDeriv m Real.sin y| ≤ 1 := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [Real.iteratedDeriv_even_sin]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_sin_le_one y
  · rw [Real.iteratedDeriv_odd_sin]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact abs_cos_le_one y

lemma norm_iteratedFDeriv_sin_om_le (k m : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ m (fun x => Real.sin (om k * x)) x‖ ≤ om k ^ m := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_comp_const_mul Real.contDiff_sin (om k)]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (om_pos k)]
  exact mul_le_of_le_one_right (pow_nonneg (om_pos k).le _) (abs_iteratedDeriv_sin_le m _)

lemma norm_iteratedFDeriv_exp_eq (k m : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ m (fun t => coef k * Real.exp (-lam k * t)) t‖
      = coef k * lam k ^ m * Real.exp (-lam k * t) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_field,
    iteratedDeriv_exp_const_mul]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos (coef_pos k),
    abs_of_pos (lam_pos k), abs_of_pos (Real.exp_pos _)]
  ring

lemma contDiffAt_U {t1 : ℝ} (ht1 : 0 < t1) (x1 : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => U p.1 p.2) (t1, x1) := by
  -- a cutoff in time, equal to `1` near `t1` and supported in `[t1/2, 3 t1/2]`
  let χ : ContDiffBump t1 := ⟨t1 / 4, t1 / 2, by positivity, by linarith⟩
  have hχc : ContDiff ℝ ∞ (fun t => χ t) := χ.contDiff (n := ⊤)
  have hM : ∀ j : ℕ, ∃ M : ℝ, ∀ t, ‖iteratedFDeriv ℝ j (fun t => χ t) t‖ ≤ M := fun j =>
    (χ.hasCompactSupport.iteratedFDeriv j).exists_bound_of_continuous
      (hχc.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose M hMb using hM
  have hM0 : ∀ j, 0 ≤ M j := fun j => (norm_nonneg _).trans (hMb j 0)
  have hsupp : ∀ j t, iteratedFDeriv ℝ j (fun t => χ t) t ≠ 0 → t1 / 2 ≤ t := by
    intro j t ht
    have h1 : t ∈ tsupport (fun t => χ t) := support_iteratedFDeriv_subset j ht
    have h2 : tsupport (fun t => χ t) = Metric.closedBall t1 (t1 / 2) := χ.tsupport_eq
    rw [h2, Metric.mem_closedBall, Real.dist_eq] at h1
    have := (abs_le.mp h1).1
    linarith
  -- the time factors
  set A : ℕ → ℝ → ℝ := fun k t => χ t * (coef k * Real.exp (-lam k * t)) with hAdef
  have hEc : ∀ k, ContDiff ℝ ∞ (fun t => coef k * Real.exp (-lam k * t)) := fun k => by
    fun_prop
  have hAc : ∀ k, ContDiff ℝ ∞ (A k) := fun k => hχc.mul (hEc k)
  set MA : ℕ → ℝ := fun i => ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * M j with hMAdef
  have hMA0 : ∀ i, 0 ≤ MA i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hM0 j)
  have hAb : ∀ k i t, ‖iteratedFDeriv ℝ i (A k) t‖
      ≤ MA i * (coef k * ((1 + lam k) ^ i * Real.exp (-lam k * (t1 / 2)))) := by
    intro k i t
    have h1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) hχc (hEc k) t (n := i)
      (by exact_mod_cast le_top)
    refine h1.trans ?_
    rw [hMAdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_iteratedFDeriv_exp_eq]
    have hc0 := coef_pos k
    have hl0 := lam_pos k
    have hP : 0 ≤ coef k * ((1 + lam k) ^ i * Real.exp (-lam k * (t1 / 2))) := by positivity
    by_cases hz : iteratedFDeriv ℝ j (fun t => χ t) t = 0
    · rw [hz, norm_zero, mul_zero, zero_mul]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0 j)) hP
    · have ht := hsupp j t hz
      have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have he : Real.exp (-lam k * t) ≤ Real.exp (-lam k * (t1 / 2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have hpow : lam k ^ (i - j) ≤ (1 + lam k) ^ i := by
        calc lam k ^ (i - j) ≤ (1 + lam k) ^ (i - j) := by
              gcongr; linarith
          _ ≤ (1 + lam k) ^ i := pow_le_pow_right₀ (by linarith) (Nat.sub_le i j)
      have hMj := hMb j t
      have hn : 0 ≤ ‖iteratedFDeriv ℝ j (fun t => χ t) t‖ := norm_nonneg _
      have hE : coef k * lam k ^ (i - j) * Real.exp (-lam k * t)
          ≤ coef k * ((1 + lam k) ^ i * Real.exp (-lam k * (t1 / 2))) := by
        rw [mul_assoc]
        gcongr
      have hcM : 0 ≤ (i.choose j : ℝ) * M j := mul_nonneg (Nat.cast_nonneg _) (hM0 j)
      have hch : (0 : ℝ) ≤ (i.choose j : ℝ) := Nat.cast_nonneg _
      calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun t => χ t) t‖
            * (coef k * lam k ^ (i - j) * Real.exp (-lam k * t))
          ≤ (i.choose j : ℝ) * M j * (coef k * ((1 + lam k) ^ i * Real.exp (-lam k * (t1 / 2)))) := by
            gcongr
        _ = _ := by ring
  -- the full terms
  set F : ℕ → ℝ × ℝ → ℝ := fun k p => A k p.1 * Real.sin (om k * p.2) with hFdef
  have hFc : ∀ k, ContDiff ℝ ∞ (F k) := fun k =>
    ((hAc k).comp contDiff_fst).mul (by fun_prop)
  set MF : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * MA i with hMFdef
  have hMF0 : ∀ n, 0 ≤ MF n := fun n =>
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hMA0 i)
  have hFb : ∀ n k p, ‖iteratedFDeriv ℝ n (F k) p‖
      ≤ MF n * (coef k * ((1 + om k) ^ (3 * n) * Real.exp (-lam k * (t1 / 2)))) := by
    intro n k p
    have hg1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => A k p.1) := (hAc k).comp contDiff_fst
    have hg2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.sin (om k * p.2)) := by fun_prop
    have h1 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) hg1 hg2 p (n := n)
      (by exact_mod_cast le_top)
    refine h1.trans ?_
    rw [hMFdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e1 : ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => A k p.1) p‖
        ≤ ‖iteratedFDeriv ℝ i (A k) p.1‖ := by
      have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (hAc k) p (i := i) (by exact_mod_cast le_top)
      rw [show (fun p : ℝ × ℝ => A k p.1) = A k ∘ ⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) from rfl,
        hcomp]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : ∏ _j : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
        Finset.prod_le_one (fun _ _ => norm_nonneg _)
          (fun _ _ => ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
      calc ‖iteratedFDeriv ℝ i (A k) ((ContinuousLinearMap.fst ℝ ℝ ℝ) p)‖
            * ∏ _j : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖
          ≤ ‖iteratedFDeriv ℝ i (A k) ((ContinuousLinearMap.fst ℝ ℝ ℝ) p)‖ * 1 := by
            gcongr
        _ = ‖iteratedFDeriv ℝ i (A k) p.1‖ := by simp
    have e2 : ‖iteratedFDeriv ℝ (n - i) (fun p : ℝ × ℝ => Real.sin (om k * p.2)) p‖
        ≤ om k ^ (n - i) := by
      have hsc : ContDiff ℝ ∞ (fun x => Real.sin (om k * x)) := by fun_prop
      have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
        (ContinuousLinearMap.snd ℝ ℝ ℝ) hsc p (i := n - i) (natCast_le_infty (n - i))
      rw [show (fun p : ℝ × ℝ => Real.sin (om k * p.2))
          = (fun x => Real.sin (om k * x)) ∘ ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ) from rfl, hcomp]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : ∏ _j : Fin (n - i), ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
        Finset.prod_le_one (fun _ _ => norm_nonneg _)
          (fun _ _ => ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
      calc ‖iteratedFDeriv ℝ (n - i) (fun x => Real.sin (om k * x))
              ((ContinuousLinearMap.snd ℝ ℝ ℝ) p)‖ * ∏ _j : Fin (n - i), ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
          ≤ ‖iteratedFDeriv ℝ (n - i) (fun x => Real.sin (om k * x))
              ((ContinuousLinearMap.snd ℝ ℝ ℝ) p)‖ * 1 := by gcongr
        _ ≤ om k ^ (n - i) := by rw [mul_one]; exact norm_iteratedFDeriv_sin_om_le k (n - i) _
    have e3 := hAb k i p.1
    have ho0 := om_pos k
    have hc0 := coef_pos k
    have hl := lam_le k
    have h1o : 1 ≤ 1 + om k := by linarith
    have hpow1 : (1 + lam k) ^ i ≤ (1 + om k) ^ (2 * n) := by
      have hlo : 1 + lam k ≤ (1 + om k) ^ 2 := by unfold lam; nlinarith [om_pos k]
      have hl0' : 0 ≤ 1 + lam k := by linarith [lam_pos k]
      calc (1 + lam k) ^ i ≤ ((1 + om k) ^ 2) ^ i := pow_le_pow_left₀ hl0' hlo i
        _ = (1 + om k) ^ (2 * i) := by rw [← pow_mul, mul_comm]
        _ ≤ (1 + om k) ^ (2 * n) := pow_le_pow_right₀ h1o (by omega)
    have hpow2 : om k ^ (n - i) ≤ (1 + om k) ^ n := by
      calc om k ^ (n - i) ≤ (1 + om k) ^ (n - i) := by gcongr; linarith
        _ ≤ (1 + om k) ^ n := pow_le_pow_right₀ h1o (Nat.sub_le n i)
    have hpow3 : (1 + lam k) ^ i * om k ^ (n - i) ≤ (1 + om k) ^ (3 * n) := by
      calc (1 + lam k) ^ i * om k ^ (n - i) ≤ (1 + om k) ^ (2 * n) * (1 + om k) ^ n := by
            gcongr
        _ = (1 + om k) ^ (3 * n) := by rw [← pow_add]; ring_nf
    have he0 := Real.exp_pos (-lam k * (t1 / 2))
    have hMAi := hMA0 i
    have hch : (0 : ℝ) ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
    have hD1 : 0 ≤ ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => A k p.1) p‖ := norm_nonneg _
    have hD2 : 0 ≤ ‖iteratedFDeriv ℝ (n - i) (fun p : ℝ × ℝ => Real.sin (om k * p.2)) p‖ :=
      norm_nonneg _
    calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => A k p.1) p‖
          * ‖iteratedFDeriv ℝ (n - i) (fun p : ℝ × ℝ => Real.sin (om k * p.2)) p‖
        ≤ (n.choose i : ℝ) * (MA i * (coef k * ((1 + lam k) ^ i * Real.exp (-lam k * (t1 / 2)))))
          * om k ^ (n - i) := by
          have hX : 0 ≤ (n.choose i : ℝ) * (MA i * (coef k * ((1 + lam k) ^ i
              * Real.exp (-lam k * (t1 / 2))))) := by
            have : 0 ≤ (1 + lam k) ^ i := pow_nonneg (by linarith [lam_pos k]) _
            positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left (e1.trans e3) hch) e2 hD2 hX
      _ = (n.choose i : ℝ) * MA i * (coef k * (((1 + lam k) ^ i * om k ^ (n - i))
          * Real.exp (-lam k * (t1 / 2)))) := by ring
      _ ≤ (n.choose i : ℝ) * MA i * (coef k * ((1 + om k) ^ (3 * n)
          * Real.exp (-lam k * (t1 / 2)))) := by gcongr
  have hv : ∀ n, Summable (fun k => MF n * (coef k * ((1 + om k) ^ (3 * n)
      * Real.exp (-lam k * (t1 / 2))))) := by
    intro n
    have hs := summable_main (3 * n) (by positivity : 0 < t1 / 2)
    refine ((hs.mul_left 2).mul_left (MF n)).of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    · have := coef_pos k
      have := hMF0 n
      have : 0 ≤ (1 + om k) ^ (3 * n) * Real.exp (-lam k * (t1 / 2)) :=
        mul_nonneg (pow_nonneg (by linarith [om_pos k]) _) (Real.exp_pos _).le
      positivity
    · have hc := coef_le k
      have h0 : 0 ≤ (1 + om k) ^ (3 * n) * Real.exp (-lam k * (t1 / 2)) :=
        mul_nonneg (pow_nonneg (by linarith [om_pos k]) _) (Real.exp_pos _).le
      have := hMF0 n
      gcongr
  have hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ∑' k, F k p) :=
    contDiff_tsum (fun k => hFc k) (fun n _ => hv n) (fun n k p _ => hFb n k p)
  have hev : (fun p : ℝ × ℝ => U p.1 p.2) =ᶠ[𝓝 (t1, x1)] (fun p => ∑' k, F k p) := by
    have hball : ∀ᶠ p in 𝓝 ((t1, x1) : ℝ × ℝ), p.1 ∈ Metric.ball t1 (t1 / 4) :=
      continuous_fst.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [hball] with p hp
    have hχ1 : χ p.1 = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hp)
    show ∑' k, term k p.1 p.2 = ∑' k, F k p
    refine tsum_congr fun k => ?_
    simp only [hFdef, hAdef, hχ1, term, one_mul]
  exact hG.contDiffAt.congr_of_eventuallyEq hev

end OMA.P_mo_41421

open OMA.P_mo_41421 in
theorem OMA.solution : type_of% @OMA.S_mo_41421.main := by
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, x⟩ hp
    exact (contDiffAt_U (show (0 : ℝ) < t from hp.1) x).contDiffWithinAt
  · intro t ht x _
    exact heat_eq ht x
  · intro t _
    exact ⟨U_zero t, U_one t⟩
  · exact tendsto_L2
