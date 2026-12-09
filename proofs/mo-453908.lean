import OMAStatements.S_mo_453908
import Mathlib

open Finset

namespace OMA.Aux_mo453908
open OMA.S_mo_453908

lemma prop_aux (w β : ℕ → ℝ) (hβ : ∀ n, 0 ≤ β n) (hw : ∀ n, w n ≤ β n * w (n+1)) :
    ∀ N, w 0 ≤ (∏ m ∈ range N, β m) * max (w N) 0 := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : max (w N) 0 ≤ β N * max (w (N+1)) 0 := by
      refine max_le ?_ (mul_nonneg (hβ N) (le_max_right _ _))
      calc w N ≤ β N * w (N+1) := hw N
        _ ≤ β N * max (w (N+1)) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (hβ N)
    have hP : 0 ≤ ∏ m ∈ range N, β m := prod_nonneg (fun m _ => hβ m)
    calc w 0 ≤ (∏ m ∈ range N, β m) * max (w N) 0 := ih
      _ ≤ (∏ m ∈ range N, β m) * (β N * max (w (N+1)) 0) := mul_le_mul_of_nonneg_left h1 hP
      _ = (∏ m ∈ range (N+1), β m) * max (w (N+1)) 0 := by rw [prod_range_succ]; ring

lemma prop_le (w β : ℕ → ℝ) (C : ℝ) (hβ : ∀ n, 0 ≤ β n) (hw : ∀ n, w n ≤ β n * w (n+1))
    (hC : ∀ n, w n ≤ C)
    (hlim : Filter.Tendsto (fun N => ∏ m ∈ range N, β m) Filter.atTop (nhds 0)) : w 0 ≤ 0 := by
  have hC0 : ∀ N, max (w N) 0 ≤ max C 0 := fun N => max_le_max (hC N) le_rfl
  have : ∀ N, w 0 ≤ (∏ m ∈ range N, β m) * max C 0 := by
    intro N
    refine (prop_aux w β hβ hw N).trans ?_
    exact mul_le_mul_of_nonneg_left (hC0 N) (prod_nonneg (fun m _ => hβ m))
  have h2 : Filter.Tendsto (fun N => (∏ m ∈ range N, β m) * max C 0) Filter.atTop (nhds 0) := by
    simpa using hlim.mul_const (max C 0)
  have := ge_of_tendsto' h2 (fun N => (this N))
  linarith

lemma prod_lim (t : ℝ) (ht : 0 ≤ t) (f : ℕ → ℝ) (h0 : 0 < f 0) (hf : ∀ m : ℕ, (m:ℝ) + 1 ≤ f (m+1)) :
    Filter.Tendsto (fun N => ∏ m ∈ range N, (t / f m)) Filter.atTop (nhds 0) := by
  have hfp : ∀ m : ℕ, 0 < f (m+1) := fun m => lt_of_lt_of_le (by positivity) (hf m)
  have hle : ∀ N, ∏ m ∈ range (N+1), (t / f m) ≤ (t / f 0) * (t ^ N / (N.factorial : ℝ)) := by
    intro N
    rw [prod_range_succ', mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : ∏ m ∈ range N, ((m:ℝ) + 1) = (N.factorial : ℝ) := by
      exact_mod_cast prod_range_add_one_eq_factorial N
    have h2 : ∏ m ∈ range N, (t / ((m:ℝ) + 1)) = t ^ N / (N.factorial : ℝ) := by
      rw [prod_div_distrib, prod_const, card_range, h1]
    rw [← h2]
    refine prod_le_prod (fun m _ => by have := hfp m; positivity) (fun m _ => ?_)
    exact div_le_div_of_nonneg_left ht (by positivity) (hf m)
  have hnn : ∀ N, 0 ≤ ∏ m ∈ range (N+1), (t / f m) := by
    intro N
    refine prod_nonneg (fun m _ => ?_)
    cases m with
    | zero => exact div_nonneg ht h0.le
    | succ m => exact div_nonneg ht (hfp m).le
  have hup : Filter.Tendsto (fun N : ℕ => (t / f 0) * (t ^ N / (N.factorial : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop t).const_mul (t / f 0)
  have : Filter.Tendsto (fun N : ℕ => ∏ m ∈ range (N+1), (t / f m)) Filter.atTop (nhds 0) :=
    squeeze_zero hnn hle hup
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp this

lemma tail_abs (u Bn γ : ℕ → ℝ) (t : ℝ) (f : ℕ → ℝ) (ht : 0 ≤ t) (hf0 : 0 < f 0)
    (hf : ∀ m : ℕ, (m:ℝ) + 1 ≤ f (m+1)) (C : ℝ)
    (hu : ∀ n, u n ≤ γ n + t / f n * u (n+1))
    (hB : ∀ n, γ n + t / f n * Bn (n+1) ≤ Bn n) (hBnn : ∀ n, 0 ≤ Bn n)
    (hC : ∀ n, u n ≤ C) : u 0 ≤ Bn 0 := by
  have hfp : ∀ n, 0 < f n := by
    intro n; cases n with
    | zero => exact hf0
    | succ m => exact lt_of_lt_of_le (by positivity) (hf m)
  have := prop_le (fun n => u n - Bn n) (fun n => t / f n) C (fun n => div_nonneg ht (hfp n).le)
    (fun n => by
      have h1 := hu n
      have h2 := hB n
      try simp only
      nlinarith [h1, h2])
    (fun n => by have := hBnn n; have := hC n; linarith)
    (prod_lim t ht f hf0 hf)
  linarith

lemma core (K : ℕ) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hx1 : x ≤ 1) :
    1 / x ^ (K+1) + (1 - x) / y ^ (K+1+1) ≤ 1 / x ^ (K+1+1) := by
  have h : x ^ (K+1+1) ≤ y ^ (K+1+1) := pow_le_pow_left₀ hx.le hxy _
  have h2 : (1 - x) / y ^ (K+1+1) ≤ (1 - x) / x ^ (K+1+1) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) h
  have h3 : 1 / x ^ (K+1) + (1 - x) / x ^ (K+1+1) = 1 / x ^ (K+1+1) := by
    field_simp
    ring
  linarith

lemma core0 (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hx1 : x ≤ 1) :
    1 + (1 - x) / y ≤ 1 / x := by
  have h2 : (1 - x) / y ≤ (1 - x) / x :=
    div_le_div_of_nonneg_left (by linarith) hx hxy
  have h3 : 1 + (1 - x) / x = 1 / x := by
    field_simp
    ring
  linarith

lemma ineq_step (K : ℕ) (t f0 Q e1 e2 : ℝ) (hf0 : 0 < f0) (hQ : 0 < Q) (ht : 0 ≤ t)
    (hte : t < e1) (h12 : e1 ≤ e2) :
    ((K:ℝ)+1) / f0 * ((K.factorial : ℝ) / Q / (1 - t / e1) ^ (K+1)) +
      t / f0 * (((K+1).factorial : ℝ) / (Q * e1) / (1 - t / e2) ^ (K+1+1))
    ≤ ((K+1).factorial : ℝ) / (Q * f0) / (1 - t / e1) ^ (K+1+1) := by
  have e1pos : 0 < e1 := lt_of_le_of_lt ht hte
  have e2pos : 0 < e2 := lt_of_lt_of_le e1pos h12
  obtain ⟨x, hxd⟩ : ∃ x, x = 1 - t / e1 := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = 1 - t / e2 := ⟨_, rfl⟩
  have hr1 : t / e1 < 1 := (div_lt_one e1pos).2 hte
  have hx : 0 < x := by rw [hxd]; linarith
  have hxy : x ≤ y := by
    rw [hxd, hyd]
    have := div_le_div_of_nonneg_left ht e1pos h12
    linarith
  have hx1 : x ≤ 1 := by rw [hxd]; have : 0 ≤ t / e1 := by positivity
                         linarith
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have key := core K x y hx hxy hx1
  have h1x : 1 - x = t / e1 := by rw [hxd]; ring
  rw [← hxd, ← hyd]
  have hfac : ((K+1).factorial : ℝ) = ((K:ℝ)+1) * (K.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hc : 0 < ((K+1).factorial : ℝ) / (f0 * Q) := by positivity
  have eL : ((K:ℝ)+1) / f0 * ((K.factorial : ℝ) / Q / x ^ (K+1)) +
      t / f0 * (((K+1).factorial : ℝ) / (Q * e1) / y ^ (K+1+1))
      = ((K+1).factorial : ℝ) / (f0 * Q) * (1 / x ^ (K+1) + (t / e1) / y ^ (K+1+1)) := by
    rw [hfac]
    field_simp
  have eR : ((K+1).factorial : ℝ) / (Q * f0) / x ^ (K+1+1)
      = ((K+1).factorial : ℝ) / (f0 * Q) * (1 / x ^ (K+1+1)) := by
    field_simp
  rw [eL, eR]
  rw [h1x] at key
  exact mul_le_mul_of_nonneg_left key hc.le

lemma ineq_base (t f0 e1 e2 : ℝ) (hf0 : 0 < f0) (ht : 0 ≤ t)
    (hte : t < e1) (h12 : e1 ≤ e2) :
    1 / f0 + t / f0 * (1 / e1 / (1 - t / e2)) ≤ 1 / f0 / (1 - t / e1) := by
  have e1pos : 0 < e1 := lt_of_le_of_lt ht hte
  have e2pos : 0 < e2 := lt_of_lt_of_le e1pos h12
  obtain ⟨x, hxd⟩ : ∃ x, x = 1 - t / e1 := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = 1 - t / e2 := ⟨_, rfl⟩
  have hr1 : t / e1 < 1 := (div_lt_one e1pos).2 hte
  have hx : 0 < x := by rw [hxd]; linarith
  have hxy : x ≤ y := by
    rw [hxd, hyd]
    have := div_le_div_of_nonneg_left ht e1pos h12
    linarith
  have hx1 : x ≤ 1 := by rw [hxd]; have : 0 ≤ t / e1 := by positivity
                         linarith
  have key := core0 x y hx hxy hx1
  have h1x : 1 - x = t / e1 := by rw [hxd]; ring
  rw [← hxd, ← hyd]
  have eL : 1 / f0 + t / f0 * (1 / e1 / y) = 1 / f0 * (1 + (t / e1) / y) := by
    field_simp
  have eR : 1 / f0 / x = 1 / f0 * (1 / x) := by
    field_simp
  rw [eL, eR]
  rw [h1x] at key
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- the bound -/
noncomputable def Bd (k : ℕ) (s : ℂ) (a : ℝ) : ℝ :=
  (k.factorial : ℝ) / (∏ j ∈ range (k+1), ‖s + (j : ℂ)‖) / (1 - |a| / ‖s + (k : ℂ) + 1‖)^(k+1)

lemma mono_norm (z : ℂ) (hz : 0 ≤ z.re) (n : ℕ) : ‖z‖ ≤ ‖z + (n : ℂ)‖ := by
  have h : ‖z‖ ^ 2 ≤ ‖z + (n : ℂ)‖ ^ 2 := by
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.natCast_re, Complex.natCast_im]
    nlinarith [mul_nonneg hn hz]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma gpos (s : ℂ) (hs : 0 < s.re) (j : ℕ) : 0 < ‖s + (j : ℂ)‖ := by
  refine lt_of_lt_of_le ?_ (Complex.re_le_norm _)
  simp only [Complex.add_re, Complex.natCast_re]
  positivity

lemma gpos' (s : ℂ) (hs : 0 < s.re) : 0 < ‖s‖ := by simpa using gpos s hs 0

lemma Bd_nonneg (k : ℕ) (s : ℂ) (a : ℝ) (hs : 0 < s.re) (ha : |a| < ‖s + (k : ℂ) + 1‖) :
    0 ≤ Bd k s a := by
  unfold Bd
  have hp : 0 < ‖s + (k : ℂ) + 1‖ := lt_of_le_of_lt (abs_nonneg a) ha
  have h1 : |a| / ‖s + (k : ℂ) + 1‖ ≤ 1 := (div_le_one hp).2 ha.le
  refine div_nonneg (div_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _))
    (pow_nonneg (by linarith) _)

lemma super_succ (k : ℕ) (s : ℂ) (a : ℝ) (hs : 0 < s.re)
    (ha : |a| < ‖s + ((k+1 : ℕ) : ℂ) + 1‖) :
    ((k:ℝ)+1) / ‖s‖ * Bd k (s+1) a + |a| / ‖s‖ * Bd (k+1) (s+1) a ≤ Bd (k+1) s a := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun j : ℕ => ‖s + (j : ℂ)‖ := ⟨_, rfl⟩
  have hgj : ∀ j, g j = ‖s + (j : ℂ)‖ := fun j => by rw [hg]
  have e0 : ‖s‖ = g 0 := by rw [hgj]; simp
  have hs1 : ∀ j : ℕ, ‖s + 1 + (j : ℂ)‖ = g (j+1) := by
    intro j; rw [hgj]; congr 1; push_cast; ring
  have dk : ‖s + 1 + (k : ℂ) + 1‖ = g (k+1+1) := by
    rw [hgj]; congr 1; push_cast; ring
  have d1 : ‖s + ((k+1 : ℕ) : ℂ) + 1‖ = g (k+1+1) := by
    rw [hgj]; congr 1; push_cast; ring
  have d2 : ‖s + 1 + ((k+1 : ℕ) : ℂ) + 1‖ = g (k+1+1+1) := by
    rw [hgj]; congr 1; push_cast; ring
  have gp : ∀ j, 0 < g j := fun j => by rw [hgj]; exact gpos s hs j
  have hmono : g (k+1+1) ≤ g (k+1+1+1) := by
    rw [hgj, hgj]
    have h := mono_norm (s + ((k+1+1 : ℕ) : ℂ)) (by simp; positivity) 1
    have e : s + ((k+1+1+1 : ℕ) : ℂ) = s + ((k+1+1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ) := by
      push_cast; ring
    rw [e]; exact h
  have P1 : ∏ j ∈ range (k+1+1), ‖s + (j : ℂ)‖ = (∏ j ∈ range (k+1), g (j+1)) * g 0 := by
    rw [prod_range_succ']; simp only [hgj, Nat.cast_zero, add_zero]
  have P2 : ∏ j ∈ range (k+1), ‖s + 1 + (j : ℂ)‖ = ∏ j ∈ range (k+1), g (j+1) :=
    prod_congr rfl (fun j _ => hs1 j)
  have P3 : ∏ j ∈ range (k+1+1), ‖s + 1 + (j : ℂ)‖ =
      (∏ j ∈ range (k+1), g (j+1)) * g (k+1+1) := by
    rw [prod_range_succ, P2, hs1]
  have hQ : 0 < ∏ j ∈ range (k+1), g (j+1) := prod_pos fun j _ => gp (j+1)
  rw [d1] at ha
  unfold Bd
  rw [P1, P2, P3, dk, d1, d2, e0]
  have ha' : |a| < g (k+1+1) := ha
  exact ineq_step k |a| (g 0) _ (g (k+1+1)) (g (k+1+1+1)) (gp 0) hQ (abs_nonneg a) ha' hmono

lemma super_zero (s : ℂ) (a : ℝ) (hs : 0 < s.re) (ha : |a| < ‖s + 1‖) :
    1 / ‖s‖ + |a| / ‖s‖ * Bd 0 (s+1) a ≤ Bd 0 s a := by
  have hmono : ‖s + 1‖ ≤ ‖s + 1 + 1‖ := by
    have := mono_norm (s + 1) (by simp; positivity) 1
    simpa using this
  simp only [Bd, Nat.factorial_zero, Nat.cast_one, zero_add, prod_range_one, Nat.cast_zero,
    add_zero, pow_one]
  exact ineq_base |a| ‖s‖ ‖s + 1‖ ‖s + 1 + 1‖ (gpos' s hs) (abs_nonneg a) ha hmono

open Complex in
lemma integ_g (r : ℂ) (hr : -1 < r.re) (g : ℝ → ℂ) (hg : Continuous g) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ r * g x) MeasureTheory.volume 0 1 :=
  (intervalIntegral.intervalIntegrable_cpow' hr).mul_continuousOn hg.continuousOn

open Complex in
lemma integ3 (r : ℂ) (hr : -1 < r.re) (m : ℕ) (a : ℝ) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ r * (1 - (x : ℂ)) ^ m * Complex.exp (I * a * x))
      MeasureTheory.volume 0 1 := by
  have := integ_g r hr (fun x : ℝ => (1 - (x : ℂ)) ^ m * Complex.exp (I * a * x)) (by fun_prop)
  simpa only [mul_assoc] using this

open Complex in
lemma T_bound (s : ℂ) (a : ℝ) (m n : ℕ) (hs : 0 < s.re) :
    ‖transform (s + (n : ℂ)) a m‖ ≤ ∫ x : ℝ in (0:ℝ)..1, x ^ (s.re - 1) := by
  unfold transform
  refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  refine Filter.Eventually.of_forall (fun x hx => ?_)
  obtain ⟨hx0, hx1⟩ := hx
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have e1 : ‖Complex.exp (I * a * x)‖ = 1 := by
    have : I * (a : ℂ) * (x : ℂ) = ((a * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I _
  have e2 : ‖(1 - (x : ℂ)) ^ m‖ ≤ 1 := by
    rw [norm_pow]
    have : ‖(1 - (x : ℂ))‖ = 1 - x := by
      rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [this]; exact pow_le_one₀ (by linarith) (by linarith)
  have e3 : x ^ ((s + (n : ℂ) - 1).re) ≤ x ^ (s.re - 1) := by
    apply Real.rpow_le_rpow_of_exponent_ge hx0 hx1
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [e1, mul_one]
  exact (mul_le_mul_of_nonneg_left e2 (Real.rpow_nonneg hx0.le _)).trans
    (by rw [mul_one]; exact e3)

open Complex in
lemma ibp (s : ℂ) (a : ℝ) (m : ℕ) (hs : 0 < s.re) :
    s * transform s a m
      - (m : ℂ) * (∫ x : ℝ in (0:ℝ)..1, (x : ℂ) ^ s * (1 - (x : ℂ)) ^ (m-1) * Complex.exp (I * a * x))
      + I * a * (∫ x : ℝ in (0:ℝ)..1, (x : ℂ) ^ s * (1 - (x : ℂ)) ^ m * Complex.exp (I * a * x))
      = (0 : ℂ) ^ m * Complex.exp (I * a) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ s * (1 - (x : ℂ)) ^ m * Complex.exp (I * a * x))
      (Set.Icc 0 1) := by
    intro x hx
    have h1 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ s) x :=
      (continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hx.1)) hs).comp
        Complex.continuous_ofReal.continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    exact (h1.mul (by fun_prop : Continuous fun y : ℝ => (1 - (y : ℂ)) ^ m).continuousAt).mul
      (by fun_prop : Continuous fun y : ℝ => Complex.exp (I * a * y)).continuousAt
  have hderiv : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt
      (fun x : ℝ => (x : ℂ) ^ s * (1 - (x : ℂ)) ^ m * Complex.exp (I * a * x))
      (s * ((x : ℂ) ^ (s-1) * (1 - (x : ℂ)) ^ m * Complex.exp (I * a * x))
        - (m : ℂ) * ((x : ℂ) ^ s * (1 - (x : ℂ)) ^ (m-1) * Complex.exp (I * a * x))
        + I * a * ((x : ℂ) ^ s * (1 - (x : ℂ)) ^ m * Complex.exp (I * a * x))) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hof : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ s) (s * (x : ℂ) ^ (s-1)) x :=
      ((Complex.hasStrictDerivAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hx0)).hasDerivAt).comp_ofReal
    have h2 : HasDerivAt (fun y : ℝ => (1 - (y : ℂ)) ^ m)
        ((m : ℂ) * (1 - (x : ℂ)) ^ (m-1) * (-1)) x := by
      have : HasDerivAt (fun y : ℝ => 1 - (y : ℂ)) (-1) x := by
        have h0 := (hasDerivAt_const x (1 : ℂ)).sub hof
        exact h0.congr_deriv (by norm_num)
      exact this.pow m
    have h3 : HasDerivAt (fun y : ℝ => Complex.exp (I * a * y))
        (Complex.exp (I * a * x) * (I * a)) x := by
      have : HasDerivAt (fun y : ℝ => I * a * (y : ℂ)) (I * a) x := by
        simpa using hof.const_mul (I * a)
      exact this.cexp
    have := (h1.mul h2).mul h3
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  have hA := integ3 (s - 1) (by simp; linarith) m a
  have hB := integ3 s (by linarith) (m-1) a
  have hC := integ3 s (by linarith) m a
  have hI := ((hA.const_mul s).sub (hB.const_mul (m : ℂ))).add (hC.const_mul (I * a))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hI
  rw [intervalIntegral.integral_add ((hA.const_mul s).sub (hB.const_mul (m : ℂ)))
      (hC.const_mul (I * a)),
    intervalIntegral.integral_sub (hA.const_mul s) (hB.const_mul (m : ℂ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  unfold transform
  rw [h]
  simp [Complex.zero_cpow hs0]

lemma Tsucc (s : ℂ) (a : ℝ) (m : ℕ) :
    transform (s + 1) a m = ∫ x : ℝ in (0:ℝ)..1,
      (x : ℂ) ^ s * (1 - (x : ℂ)) ^ m * Complex.exp (Complex.I * a * x) := by
  simp only [transform, add_sub_cancel_right]

lemma rec0 (s : ℂ) (a : ℝ) (hs : 0 < s.re) :
    s * transform s a 0 + Complex.I * a * transform (s + 1) a 0 = Complex.exp (Complex.I * a) := by
  have h := ibp s a 0 hs
  rw [Tsucc]
  simpa using h

lemma recS (s : ℂ) (a : ℝ) (k : ℕ) (hs : 0 < s.re) :
    s * transform s a (k+1) + Complex.I * a * transform (s + 1) a (k+1)
      = ((k : ℂ) + 1) * transform (s + 1) a k := by
  have h := ibp s a (k+1) hs
  have h2 : ∫ x : ℝ in (0:ℝ)..1, (x : ℂ) ^ s * (1 - (x : ℂ)) ^ (k+1-1) * Complex.exp (Complex.I * a * x)
      = transform (s + 1) a k := by
    rw [Tsucc]; simp
  rw [h2, ← Tsucc s a (k+1)] at h
  rw [zero_pow (Nat.succ_ne_zero k), zero_mul] at h
  push_cast at h
  linear_combination h

lemma norm_rec0 (s : ℂ) (a : ℝ) (hs : 0 < s.re) :
    ‖s‖ * ‖transform s a 0‖ ≤ 1 + |a| * ‖transform (s + 1) a 0‖ := by
  have h := rec0 s a hs
  have h1 : s * transform s a 0
      = Complex.exp (Complex.I * a) - Complex.I * a * transform (s + 1) a 0 := by
    linear_combination h
  have e1 : ‖Complex.exp (Complex.I * a)‖ = 1 := by
    have : Complex.I * (a : ℂ) = (a : ℂ) * Complex.I := by ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I _
  calc ‖s‖ * ‖transform s a 0‖ = ‖s * transform s a 0‖ := (norm_mul _ _).symm
    _ = ‖Complex.exp (Complex.I * a) - Complex.I * a * transform (s + 1) a 0‖ := by rw [h1]
    _ ≤ ‖Complex.exp (Complex.I * a)‖ + ‖Complex.I * a * transform (s + 1) a 0‖ := norm_sub_le _ _
    _ = 1 + |a| * ‖transform (s + 1) a 0‖ := by
        rw [e1]; simp [norm_mul]

lemma norm_recS (s : ℂ) (a : ℝ) (k : ℕ) (hs : 0 < s.re) :
    ‖s‖ * ‖transform s a (k+1)‖ ≤
      ((k:ℝ) + 1) * ‖transform (s + 1) a k‖ + |a| * ‖transform (s + 1) a (k+1)‖ := by
  have h := recS s a k hs
  have h1 : s * transform s a (k+1)
      = ((k : ℂ) + 1) * transform (s + 1) a k - Complex.I * a * transform (s + 1) a (k+1) := by
    linear_combination h
  have e1 : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
    rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast; rfl
  calc ‖s‖ * ‖transform s a (k+1)‖ = ‖s * transform s a (k+1)‖ := (norm_mul _ _).symm
    _ = ‖((k : ℂ) + 1) * transform (s + 1) a k - Complex.I * a * transform (s + 1) a (k+1)‖ := by
        rw [h1]
    _ ≤ ‖((k : ℂ) + 1) * transform (s + 1) a k‖ + ‖Complex.I * a * transform (s + 1) a (k+1)‖ :=
        norm_sub_le _ _
    _ = ((k:ℝ) + 1) * ‖transform (s + 1) a k‖ + |a| * ‖transform (s + 1) a (k+1)‖ := by
        rw [norm_mul, e1]; simp [norm_mul]

lemma big_n (z : ℂ) (hz : 0 ≤ z.re) (a : ℝ) (ha : |a| < ‖z‖) (n : ℕ) : |a| < ‖z + (n : ℂ)‖ :=
  lt_of_lt_of_le ha (mono_norm z hz n)

lemma hf_aux (s : ℂ) (hs : 0 < s.re) (m : ℕ) : (m : ℝ) + 1 ≤ ‖s + ((m+1 : ℕ) : ℂ)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp only [Complex.add_re, Complex.natCast_re]
  push_cast
  linarith

lemma shift_cast (s : ℂ) (n : ℕ) : s + ((n+1 : ℕ) : ℂ) = s + (n : ℂ) + 1 := by
  push_cast; ring

lemma re_shift (s : ℂ) (hs : 0 < s.re) (n : ℕ) : 0 < (s + (n : ℂ)).re := by
  simp only [Complex.add_re, Complex.natCast_re]
  positivity

theorem bound_all : ∀ (k : ℕ) (s : ℂ) (a : ℝ), 0 < s.re → |a| < ‖s + (k : ℂ) + 1‖ →
    ‖transform s a k‖ ≤ Bd k s a := by
  intro k
  induction k with
  | zero =>
    intro s a hs ha
    simp only [Nat.cast_zero, add_zero] at ha
    have ha' : ∀ n : ℕ, |a| < ‖s + (n : ℂ) + 1‖ := by
      intro n
      have := big_n (s + 1) (by simp; positivity) a ha n
      have e : s + 1 + (n : ℂ) = s + (n : ℂ) + 1 := by ring
      rwa [e] at this
    have := tail_abs (fun n : ℕ => ‖transform (s + (n : ℂ)) a 0‖) (fun n => Bd 0 (s + (n : ℂ)) a)
      (fun n => 1 / ‖s + (n : ℂ)‖) |a| (fun n => ‖s + (n : ℂ)‖) (abs_nonneg a) (gpos s hs 0)
      (hf_aux s hs) _ ?_ ?_ ?_ (fun n => T_bound s a 0 n hs)
    · simpa using this
    · intro n
      have h := norm_rec0 (s + (n : ℂ)) a (re_shift s hs n)
      have hp := gpos s hs n
      try simp only
      rw [shift_cast]
      have e : 1 / ‖s + (n : ℂ)‖ + |a| / ‖s + (n : ℂ)‖ * ‖transform (s + (n : ℂ) + 1) a 0‖
          = (1 + |a| * ‖transform (s + (n : ℂ) + 1) a 0‖) / ‖s + (n : ℂ)‖ := by
        field_simp
      rw [e, le_div_iff₀ hp, mul_comm]
      exact h
    · intro n
      try simp only
      rw [shift_cast]
      exact super_zero (s + (n : ℂ)) a (re_shift s hs n) (ha' n)
    · intro n
      exact Bd_nonneg 0 (s + (n : ℂ)) a (re_shift s hs n) (by simpa using ha' n)
  | succ k ih =>
    intro s a hs ha
    have ha' : ∀ n : ℕ, |a| < ‖s + (n : ℂ) + ((k+1 : ℕ) : ℂ) + 1‖ := by
      intro n
      have := big_n (s + ((k+1 : ℕ) : ℂ) + 1) (by simp; positivity) a ha n
      have e : s + ((k+1 : ℕ) : ℂ) + 1 + (n : ℂ) = s + (n : ℂ) + ((k+1 : ℕ) : ℂ) + 1 := by ring
      rwa [e] at this
    have := tail_abs (fun n : ℕ => ‖transform (s + (n : ℂ)) a (k+1)‖)
      (fun n => Bd (k+1) (s + (n : ℂ)) a)
      (fun n => ((k:ℝ) + 1) / ‖s + (n : ℂ)‖ * Bd k (s + (n : ℂ) + 1) a) |a|
      (fun n => ‖s + (n : ℂ)‖) (abs_nonneg a) (gpos s hs 0)
      (hf_aux s hs) _ ?_ ?_ ?_ (fun n => T_bound s a (k+1) n hs)
    · simpa using this
    · intro n
      have h := norm_recS (s + (n : ℂ)) a k (re_shift s hs n)
      have hp := gpos s hs n
      have hih := ih (s + (n : ℂ) + 1) a (by have := re_shift s hs n; simp only [Complex.add_re, Complex.one_re] at this ⊢; linarith)
        (by
          have := ha' n
          have e : s + (n : ℂ) + 1 + (k : ℂ) + 1 = s + (n : ℂ) + ((k+1 : ℕ) : ℂ) + 1 := by
            push_cast; ring
          rw [e]; exact this)
      try simp only
      rw [shift_cast]
      have e : ((k:ℝ) + 1) / ‖s + (n : ℂ)‖ * Bd k (s + (n : ℂ) + 1) a
            + |a| / ‖s + (n : ℂ)‖ * ‖transform (s + (n : ℂ) + 1) a (k+1)‖
          = (((k:ℝ) + 1) * Bd k (s + (n : ℂ) + 1) a
            + |a| * ‖transform (s + (n : ℂ) + 1) a (k+1)‖) / ‖s + (n : ℂ)‖ := by
        field_simp
      rw [e, le_div_iff₀ hp, mul_comm]
      refine h.trans ?_
      have := mul_le_mul_of_nonneg_left hih (by positivity : (0:ℝ) ≤ (k:ℝ) + 1)
      linarith
    · intro n
      try simp only
      rw [shift_cast]
      exact super_succ k (s + (n : ℂ)) a (re_shift s hs n) (ha' n)
    · intro n
      exact Bd_nonneg (k+1) (s + (n : ℂ)) a (re_shift s hs n) (ha' n)

open Complex in
lemma expand (s : ℂ) (a : ℝ) (k : ℕ) (hs : 0 < s.re) :
    transform s a k = ∑ j ∈ range (k+1), (-1 : ℂ)^j * k.choose j * scaledLower (s + j) a := by
  have hint : ∀ j ∈ range (k+1), IntervalIntegrable
      (fun x : ℝ => (-1 : ℂ)^j * k.choose j * ((x : ℂ) ^ (s + j - 1) * Complex.exp (I * a * x)))
      MeasureTheory.volume 0 1 := by
    intro j _
    have := integ_g (s + j - 1) (by
        simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
        have : (0:ℝ) ≤ j := Nat.cast_nonneg j
        linarith)
      (fun x : ℝ => Complex.exp (I * a * x)) (by fun_prop)
    exact this.const_mul _
  have h1 : transform s a k = ∫ x : ℝ in (0:ℝ)..1, ∑ j ∈ range (k+1),
      (-1 : ℂ)^j * k.choose j * ((x : ℂ) ^ (s + j - 1) * Complex.exp (I * a * x)) := by
    unfold transform
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
    try simp only
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    have hb : (1 - (x : ℂ)) ^ k = ∑ j ∈ range (k+1), (-1 : ℂ)^j * k.choose j * (x : ℂ)^j := by
      rw [sub_eq_neg_add, add_pow]
      refine sum_congr rfl (fun j _ => ?_)
      rw [neg_pow]
      simp only [one_pow, mul_one]
      ring
    rw [hb, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl (fun j _ => ?_)
    have hp : (x : ℂ) ^ (s + j - 1) = (x : ℂ) ^ (s - 1) * (x : ℂ) ^ j := by
      rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hx0]
      congr 1; ring
    rw [hp]; ring
  rw [h1, intervalIntegral.integral_finsetSum hint]
  refine sum_congr rfl (fun j _ => ?_)
  unfold scaledLower
  rw [intervalIntegral.integral_const_mul]

end OMA.Aux_mo453908

theorem OMA.solution : type_of% @OMA.S_mo_453908.main := by
  intro s a k hs
  exact ⟨OMA.Aux_mo453908.expand s a k hs, fun ha => OMA.Aux_mo453908.bound_all k s a hs ha⟩
