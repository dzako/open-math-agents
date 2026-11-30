import OMAStatements.S_mo_146998
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Disproof of `OMA.S_mo_146998.main` (MathOverflow 146998).

Take the 1D free Schrödinger equation `u_t - i u_xx = 0` (`n = 2`, `a = ![0, 0, i]`) on `ℝ × ℝ`
and the global `C^∞` solution
  `u(x, t) = ∑'_{m : ℕ} (1 / 2)^(m^2) * exp(i * (2^(2m) * x - 2^(4m) * t))`.
1. Since `|2^(-m^2) * (2^(4m))^k| ≤ 2^(-m)` for `m ≥ 4k + 1`, the series converges uniformly with
   all derivatives of every order, so `u ∈ C^∞(ℝ × ℝ)` (`contDiff_tsum`) and satisfies
   `u_t - i u_xx = 0` term-by-term (`hasDerivAt_tsum`).
2. At `(x₀, t₀) = (0, 0)`, for every `j : ℕ`,
   `∂_x^(4j) u(0, 0) = ∑'_{m : ℕ} (1 / 2)^(m^2) * 2^(8 m j)` (all terms positive reals),
   whose `m = 4j` term alone gives `‖∂_x^(4j) u(0, 0)‖ ≥ 2^(16 j^2)`.
3. If `x ↦ u(x, 0)` were real-analytic at `0`, `HasFPowerSeriesOnBall.hasSum_iteratedFDeriv`
   would force `(k!)⁻¹ * y^k * ‖∂_x^k u(0, 0)‖ → 0` for some `y > 0`, contradicting the lower
   bound `2^(16 j^2)` for large `j`.
-/

namespace OMA.P_mo_146998

open OMA.S_mo_146998 Filter
open scoped ContDiff Topology

private noncomputable def phase (θ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θ : ℂ))

private lemma contDiff_phase : ContDiff ℝ ∞ phase := by
  have h1 : ContDiff ℝ ∞ (fun θ : ℝ => Complex.I * (θ : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact h1.cexp

private lemma norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := by
  dsimp [phase]
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

private lemma hasDerivAt_phase (θ : ℝ) : HasDerivAt phase (Complex.I * phase θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) θ := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) (Complex.I * 1) θ :=
    h1.const_mul Complex.I
  have h3 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
      (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * 1)) θ :=
    HasDerivAt.cexp h2
  have hval : Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * 1) = Complex.I * phase θ := by
    dsimp [phase]; ring
  rw [← hval]
  exact h3

private lemma iteratedDeriv_phase : ∀ (k : ℕ) (θ : ℝ),
    iteratedDeriv k phase θ = Complex.I ^ k * phase θ := by
  intro k
  induction k with
  | zero =>
    intro θ
    simp
  | succ k ih =>
    intro θ
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k phase = fun t : ℝ => Complex.I ^ k * phase t := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ => Complex.I ^ k * phase t)
        (Complex.I ^ k * (Complex.I * phase θ)) θ :=
      (hasDerivAt_phase θ).const_mul (Complex.I ^ k)
    rw [hd.deriv, pow_succ]
    ring

private lemma norm_iteratedFDeriv_phase (k : ℕ) (θ : ℝ) :
    ‖iteratedFDeriv ℝ k phase θ‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_phase, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, norm_phase]

private def linFreq (m : ℕ) : ℝ × ℝ →L[ℝ] ℝ :=
  ((2 : ℝ) ^ (2 * m)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    ((2 : ℝ) ^ (4 * m)) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma linFreq_apply (m : ℕ) (p : ℝ × ℝ) :
    linFreq m p = (2 : ℝ) ^ (2 * m) * p.1 - (2 : ℝ) ^ (4 * m) * p.2 := by
  simp [linFreq]

private lemma norm_linFreq_le (m : ℕ) : ‖linFreq m‖ ≤ 2 * (2 : ℝ) ^ (4 * m) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [linFreq_apply]
  have h1 : |(2 : ℝ) ^ (2 * m) * p.1| ≤ (2 : ℝ) ^ (4 * m) * ‖p‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hpow : (2 : ℝ) ^ (2 * m) ≤ (2 : ℝ) ^ (4 * m) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hp1 : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
    exact mul_le_mul hpow hp1 (abs_nonneg _) (by positivity)
  have h2 : |(2 : ℝ) ^ (4 * m) * p.2| ≤ (2 : ℝ) ^ (4 * m) * ‖p‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hp2 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
    exact mul_le_mul_of_nonneg_left hp2 (by positivity)
  have htri : |(2 : ℝ) ^ (2 * m) * p.1 - (2 : ℝ) ^ (4 * m) * p.2| ≤
      |(2 : ℝ) ^ (2 * m) * p.1| + |(2 : ℝ) ^ (4 * m) * p.2| := abs_sub _ _
  rw [Real.norm_eq_abs]
  linarith

private noncomputable def mode (m : ℕ) (p : ℝ × ℝ) : ℂ :=
  ((1 / 2 : ℝ) ^ (m ^ 2)) • phase (linFreq m p)

private lemma contDiff_mode (m : ℕ) : ContDiff ℝ ∞ (mode m) :=
  (contDiff_phase.comp (linFreq m).contDiff).const_smul ((1 / 2 : ℝ) ^ (m ^ 2))

private lemma summable_decay (c : ℕ) :
    Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m ^ 2) * ((2 : ℝ) ^ c) ^ m) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun m : ℕ => (1 / 2 : ℝ) ^ m)
    summable_geometric_two ?_
  filter_upwards [eventually_ge_atTop (c + 1)] with m hm
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow_ge : (c + 1) * m ≤ m ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right m hm
  have h1 : (1 / 2 : ℝ) ^ (m ^ 2) ≤ (1 / 2 : ℝ) ^ ((c + 1) * m) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow_ge
  have h2 : (1 / 2 : ℝ) ^ ((c + 1) * m) * ((2 : ℝ) ^ c) ^ m = (1 / 2 : ℝ) ^ m := by
    rw [pow_mul, ← mul_pow]
    have hbase : (1 / 2 : ℝ) ^ (c + 1) * (2 : ℝ) ^ c = 1 / 2 := by
      rw [one_div, inv_pow, pow_succ]
      field_simp
    rw [hbase]
  calc
    (1 / 2 : ℝ) ^ (m ^ 2) * ((2 : ℝ) ^ c) ^ m
        ≤ (1 / 2 : ℝ) ^ ((c + 1) * m) * ((2 : ℝ) ^ c) ^ m := by gcongr
    _ = (1 / 2 : ℝ) ^ m := h2

private lemma norm_iteratedFDeriv_mode_le (k m : ℕ) (p : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k (mode m) p‖ ≤
      (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (m ^ 2) * ((2 : ℝ) ^ (4 * k)) ^ m) := by
  have hsmul : mode m = ((1 / 2 : ℝ) ^ (m ^ 2)) • (phase ∘ linFreq m) := rfl
  rw [hsmul]
  have hcomp_cd : ContDiff ℝ ∞ (phase ∘ linFreq m) := contDiff_phase.comp (linFreq m).contDiff
  have hk_le : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h1 : iteratedFDeriv ℝ k (((1 / 2 : ℝ) ^ (m ^ 2)) • (phase ∘ linFreq m)) p =
      ((1 / 2 : ℝ) ^ (m ^ 2)) • iteratedFDeriv ℝ k (phase ∘ linFreq m) p :=
    iteratedFDeriv_const_smul_apply (R := ℝ) (hcomp_cd.contDiffAt.of_le hk_le)
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h2 : iteratedFDeriv ℝ k (phase ∘ linFreq m) p =
      (iteratedFDeriv ℝ k phase (linFreq m p)).compContinuousLinearMap (fun _ => linFreq m) :=
    (linFreq m).iteratedFDeriv_comp_right contDiff_phase p hk_le
  rw [h2]
  have h3 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ k phase (linFreq m p)) (fun _ : Fin k => linFreq m)
  rw [norm_iteratedFDeriv_phase, one_mul, Finset.prod_const, Finset.card_fin] at h3
  have h4 : ‖linFreq m‖ ^ k ≤ (2 * (2 : ℝ) ^ (4 * m)) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_linFreq_le m) k
  have h5 : (2 * (2 : ℝ) ^ (4 * m)) ^ k = (2 : ℝ) ^ k * ((2 : ℝ) ^ (4 * k)) ^ m := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    congr 1
    ring
  calc
    (1 / 2 : ℝ) ^ (m ^ 2) * ‖(iteratedFDeriv ℝ k phase (linFreq m p)).compContinuousLinearMap
        (fun _ => linFreq m)‖
        ≤ (1 / 2 : ℝ) ^ (m ^ 2) * ‖linFreq m‖ ^ k := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ (m ^ 2) * ((2 : ℝ) ^ k * ((2 : ℝ) ^ (4 * k)) ^ m) := by
        rw [← h5]; gcongr
    _ = (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (m ^ 2) * ((2 : ℝ) ^ (4 * k)) ^ m) := by ring

private noncomputable def sol (p : ℝ × ℝ) : ℂ :=
  ∑' m : ℕ, mode m p

private lemma contDiff_sol : ContDiff ℝ ∞ sol := by
  refine contDiff_tsum (v := fun k m => (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (m ^ 2) * ((2 : ℝ) ^ (4 * k)) ^ m))
    contDiff_mode ?_ ?_
  · intro k _
    exact (summable_decay (4 * k)).mul_left ((2 : ℝ) ^ k)
  · intro k m p _
    exact norm_iteratedFDeriv_mode_le k m p

private lemma hasDerivAt_mode_t (m : ℕ) (x t : ℝ) :
    HasDerivAt (fun t' => mode m (x, t'))
      ((-Complex.I * (((2 : ℝ) ^ (4 * m) : ℝ) : ℂ)) * mode m (x, t)) t := by
  have h1 : HasDerivAt (fun t' : ℝ => (t' : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt
      (fun t' : ℝ => Complex.I * ((((2 : ℝ) ^ (2 * m) * x : ℝ) : ℂ) -
        (((2 : ℝ) ^ (4 * m) : ℝ) : ℂ) * (t' : ℂ)))
      (Complex.I * (0 - (((2 : ℝ) ^ (4 * m) : ℝ) : ℂ) * 1)) t :=
    ((hasDerivAt_const t (((2 : ℝ) ^ (2 * m) * x : ℝ) : ℂ)).sub
      (h1.const_mul (((2 : ℝ) ^ (4 * m) : ℝ) : ℂ))).const_mul Complex.I
  have h3 := (HasDerivAt.cexp h2).const_mul ((((1 / 2 : ℝ) ^ (m ^ 2) : ℝ) : ℂ))
  have hfun : (fun t' : ℝ => (((1 / 2 : ℝ) ^ (m ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((((2 : ℝ) ^ (2 * m) * x : ℝ) : ℂ) -
        (((2 : ℝ) ^ (4 * m) : ℝ) : ℂ) * (t' : ℂ)))) =
      fun t' : ℝ => mode m (x, t') := by
    funext t'
    simp [mode, phase, linFreq_apply, Complex.real_smul]
  have hval : (((1 / 2 : ℝ) ^ (m ^ 2) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((((2 : ℝ) ^ (2 * m) * x : ℝ) : ℂ) -
        (((2 : ℝ) ^ (4 * m) : ℝ) : ℂ) * (t : ℂ))) *
        (Complex.I * (0 - (((2 : ℝ) ^ (4 * m) : ℝ) : ℂ) * 1))) =
      (-Complex.I * (((2 : ℝ) ^ (4 * m) : ℝ) : ℂ)) * mode m (x, t) := by
    simp only [mode, phase, linFreq_apply, Complex.real_smul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [← hfun, ← hval]
  exact h3

private lemma hasDerivAt_mode_x (m : ℕ) (x t : ℝ) :
    HasDerivAt (fun x' => mode m (x', t))
      ((Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) * mode m (x, t)) x := by
  have h1 : HasDerivAt (fun x' : ℝ => (x' : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt
      (fun x' : ℝ => Complex.I * ((((2 : ℝ) ^ (2 * m) : ℝ) : ℂ) * (x' : ℂ) -
        (((2 : ℝ) ^ (4 * m) * t : ℝ) : ℂ)))
      (Complex.I * ((((2 : ℝ) ^ (2 * m) : ℝ) : ℂ) * 1 - 0)) x :=
    ((h1.const_mul (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)).sub
      (hasDerivAt_const x (((2 : ℝ) ^ (4 * m) * t : ℝ) : ℂ))).const_mul Complex.I
  have h3 := (HasDerivAt.cexp h2).const_mul ((((1 / 2 : ℝ) ^ (m ^ 2) : ℝ) : ℂ))
  have hfun : (fun x' : ℝ => (((1 / 2 : ℝ) ^ (m ^ 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((((2 : ℝ) ^ (2 * m) : ℝ) : ℂ) * (x' : ℂ) -
        (((2 : ℝ) ^ (4 * m) * t : ℝ) : ℂ)))) =
      fun x' : ℝ => mode m (x', t) := by
    funext x'
    simp [mode, phase, linFreq_apply, Complex.real_smul]
  have hval : (((1 / 2 : ℝ) ^ (m ^ 2) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((((2 : ℝ) ^ (2 * m) : ℝ) : ℂ) * (x : ℂ) -
        (((2 : ℝ) ^ (4 * m) * t : ℝ) : ℂ))) *
        (Complex.I * ((((2 : ℝ) ^ (2 * m) : ℝ) : ℂ) * 1 - 0))) =
      (Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) * mode m (x, t) := by
    simp only [mode, phase, linFreq_apply, Complex.real_smul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [← hfun, ← hval]
  exact h3

private lemma norm_mode (m : ℕ) (p : ℝ × ℝ) : ‖mode m p‖ = (1 / 2 : ℝ) ^ (m ^ 2) := by
  unfold mode
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_phase, mul_one]

private lemma summable_mode_weighted (c : ℕ) (p : ℝ × ℝ) :
    Summable (fun m : ℕ => ((Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) ^ c) * mode m p) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => (1 / 2 : ℝ) ^ (m ^ 2) * ((2 : ℝ) ^ (2 * c)) ^ m)
    (summable_decay (2 * c)) ?_
  intro m
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), norm_mode, ← pow_mul, ← pow_mul]
  have heq : (2 : ℝ) ^ (2 * m * c) = (2 : ℝ) ^ (2 * c * m) := by
    congr 1; ring
  rw [heq, mul_comm]

private lemma iteratedDeriv_sol_x (t : ℝ) : ∀ (k : ℕ) (x : ℝ),
    iteratedDeriv k (fun x' => sol (x', t)) x =
      ∑' m : ℕ, (Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) ^ k * mode m (x, t) := by
  intro k
  induction k with
  | zero =>
    intro x
    rw [iteratedDeriv_zero]
    simp only [pow_zero, one_mul, sol]
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun x' => sol (x', t)) =
        fun x' => ∑' m : ℕ, (Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) ^ k * mode m (x', t) :=
      funext ih
    rw [hfun]
    have hd : HasDerivAt
        (fun z => ∑' m : ℕ, (Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) ^ k * mode m (z, t))
        (∑' m : ℕ, (Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) ^ (k + 1) * mode m (x, t)) x := by
      refine hasDerivAt_tsum
        (g := fun m z => (Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) ^ k * mode m (z, t))
        (g' := fun m z => (Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) ^ (k + 1) * mode m (z, t))
        (u := fun m => (1 / 2 : ℝ) ^ (m ^ 2) * ((2 : ℝ) ^ (2 * (k + 1))) ^ m)
        (y₀ := (0 : ℝ)) (summable_decay (2 * (k + 1))) ?_ ?_ (summable_mode_weighted k (0, t)) x
      · intro m y
        have h1 := (hasDerivAt_mode_x m y t).const_mul
          ((Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) ^ k)
        have hval : (Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) ^ k *
            ((Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) * mode m (y, t)) =
            (Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) ^ (k + 1) * mode m (y, t) := by
          rw [pow_succ]
          ring
        rw [← hval]
        exact h1
      · intro m y
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), norm_mode, ← pow_mul, ← pow_mul]
        have heq : (2 : ℝ) ^ (2 * m * (k + 1)) = (2 : ℝ) ^ (2 * (k + 1) * m) := by
          congr 1; ring
        rw [heq, mul_comm]
    exact hd.deriv

private lemma deriv_sol_t (x t : ℝ) :
    deriv (fun t' => sol (x, t')) t =
      ∑' m : ℕ, (-Complex.I * (((2 : ℝ) ^ (4 * m) : ℝ) : ℂ)) * mode m (x, t) := by
  have hd : HasDerivAt (fun t' => ∑' m : ℕ, mode m (x, t'))
      (∑' m : ℕ, (-Complex.I * (((2 : ℝ) ^ (4 * m) : ℝ) : ℂ)) * mode m (x, t)) t := by
    refine hasDerivAt_tsum (u := fun m => (1 / 2 : ℝ) ^ (m ^ 2) * ((2 : ℝ) ^ 4) ^ m)
      (y₀ := (0 : ℝ)) (summable_decay 4) (fun m y => hasDerivAt_mode_t m x y) ?_ ?_ t
    · intro m y
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_mode, ← pow_mul]
      rw [mul_comm]
    · simpa using summable_mode_weighted 0 (x, 0)
  exact hd.deriv

private lemma sol_pde (p : ℝ × ℝ) :
    deriv (fun t' => sol (p.1, t')) p.2 -
      Complex.I * iteratedDeriv 2 (fun x' => sol (x', p.2)) p.1 = 0 := by
  rw [deriv_sol_t, iteratedDeriv_sol_x p.2 2 p.1, ← tsum_mul_left]
  have heq : (fun m : ℕ => (-Complex.I * (((2 : ℝ) ^ (4 * m) : ℝ) : ℂ)) * mode m (p.1, p.2)) =
      fun m : ℕ => Complex.I * ((Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) ^ 2 *
        mode m (p.1, p.2)) := by
    funext m
    have h2 : (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ) ^ 2 = (((2 : ℝ) ^ (4 * m) : ℝ) : ℂ) := by
      norm_cast
      rw [← pow_mul]
      congr 1; ring
    have hI3 : Complex.I * Complex.I ^ 2 = -Complex.I := by
      rw [Complex.I_sq]; ring
    calc
      (-Complex.I * (((2 : ℝ) ^ (4 * m) : ℝ) : ℂ)) * mode m (p.1, p.2)
          = (Complex.I * Complex.I ^ 2 * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ) ^ 2) *
              mode m (p.1, p.2) := by rw [hI3, h2]
      _ = Complex.I * ((Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) ^ 2 *
            mode m (p.1, p.2)) := by ring
  rw [heq, sub_self]

private lemma norm_iteratedDeriv_sol_ge (j : ℕ) :
    (2 : ℝ) ^ (16 * j ^ 2) ≤ ‖iteratedDeriv (4 * j) (fun x => sol (x, 0)) 0‖ := by
  rw [iteratedDeriv_sol_x 0 (4 * j) 0]
  have hterm : ∀ m : ℕ,
      (Complex.I * (((2 : ℝ) ^ (2 * m) : ℝ) : ℂ)) ^ (4 * j) * mode m (0, 0) =
        (((1 / 2 : ℝ) ^ (m ^ 2) * (2 : ℝ) ^ (8 * m * j) : ℝ) : ℂ) := by
    intro m
    have hI4 : Complex.I ^ (4 * j) = 1 := by
      rw [pow_mul, show Complex.I ^ 4 = 1 by
        calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num, one_pow]
    have hmode0 : mode m (0, 0) = (((1 / 2 : ℝ) ^ (m ^ 2) : ℝ) : ℂ) := by
      simp [mode, linFreq, phase, Complex.real_smul]
    rw [mul_pow, hI4, one_mul, hmode0]
    norm_cast
    rw [← pow_mul, mul_comm]
    congr 2
    ring
  simp_rw [hterm]
  have hsum_real : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m ^ 2) * (2 : ℝ) ^ (8 * m * j)) := by
    have heq : (fun m : ℕ => (1 / 2 : ℝ) ^ (m ^ 2) * (2 : ℝ) ^ (8 * m * j)) =
        fun m : ℕ => (1 / 2 : ℝ) ^ (m ^ 2) * ((2 : ℝ) ^ (8 * j)) ^ m := by
      funext m
      rw [← pow_mul]
      congr 2; ring
    rw [heq]
    exact summable_decay (8 * j)
  rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg
    (tsum_nonneg (fun m => by positivity))]
  have hle : (1 / 2 : ℝ) ^ ((4 * j) ^ 2) * (2 : ℝ) ^ (8 * (4 * j) * j) ≤
      ∑' m : ℕ, (1 / 2 : ℝ) ^ (m ^ 2) * (2 : ℝ) ^ (8 * m * j) :=
    hsum_real.le_tsum (4 * j) (fun m _ => by positivity)
  have hval : (1 / 2 : ℝ) ^ ((4 * j) ^ 2) * (2 : ℝ) ^ (8 * (4 * j) * j) = (2 : ℝ) ^ (16 * j ^ 2) := by
    have h1 : (4 * j) ^ 2 = 16 * j ^ 2 := by ring
    have h2 : 8 * (4 * j) * j = 16 * j ^ 2 + 16 * j ^ 2 := by ring
    rw [h1, h2, pow_add, one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  linarith

private lemma nat_sq_le_two_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc
      (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

end OMA.P_mo_146998

open scoped ContDiff Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146998.main) := by
  open OMA.S_mo_146998 OMA.P_mo_146998 Filter in
  intro hmain
  let a : Fin 3 → ℂ := ![0, 0, Complex.I]
  have ha2 : a ⟨2, by omega⟩ ≠ 0 := by simp [a, Complex.I_ne_zero]
  have hAnal : AnalyticAt ℝ (fun x => sol (x, 0)) 0 := by
    refine hmain 2 (by omega) a ha2 0 0 Set.univ sol isOpen_univ (Set.mem_univ _)
      contDiff_sol.contDiffOn ?_
    intro p _
    rw [Fin.sum_univ_three]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, zero_mul,
      zero_add]
    exact sol_pde p
  rcases hAnal with ⟨p, r, hr⟩
  have hrpos : (0 : ENNReal) < r := hr.r_pos
  obtain ⟨y, hy0, hyr⟩ : ∃ y : ℝ, 0 < y ∧ ENNReal.ofReal y < r := by
    by_cases htop : r = ⊤
    · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · refine ⟨r.toReal / 2, ?_, ?_⟩
      · have hpos : 0 < r.toReal := ENNReal.toReal_pos (ne_of_gt hrpos) htop
        linarith
      · have hpos : 0 < r.toReal := ENNReal.toReal_pos (ne_of_gt hrpos) htop
        have hlt : r.toReal / 2 < r.toReal := by linarith
        exact ((ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt).trans_eq (ENNReal.ofReal_toReal htop)
  have hyball : y ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal (le_of_lt hy0)]
    exact hyr
  have hsum := hr.hasSum_iteratedFDeriv hyball
  have htend : Tendsto
      (fun k : ℕ => ((k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k (fun x => sol (x, 0)) 0 (fun _ => y)))
      atTop (𝓝 (0 : ℂ)) := hsum.summable.tendsto_atTop_zero
  have hnorm_tend : Tendsto
      (fun k : ℕ => ‖((k.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ k (fun x => sol (x, 0)) 0 (fun _ => y))‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using htend.norm
  have hev : ∀ᶠ k in atTop,
      ‖((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k (fun x => sol (x, 0)) 0 (fun _ => y))‖ < 1 :=
    hnorm_tend.eventually (gt_mem_nhds one_pos)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨K, hK⟩
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (1 / y)
  let j : ℕ := max (max K 1) j₀
  have hkj : K ≤ 4 * j := by omega
  have hj1 : 1 ≤ j := le_trans (le_max_right K 1) (le_max_left _ _)
  have hjy : 1 / y < (j : ℝ) := lt_of_lt_of_le hj₀ (by exact_mod_cast le_max_right _ _)
  have hlt1 := hK (4 * j) hkj
  have hdiag : iteratedFDeriv ℝ (4 * j) (fun x => sol (x, 0)) 0 (fun _ => y) =
      (y ^ (4 * j)) • iteratedDeriv (4 * j) (fun x => sol (x, 0)) 0 := by
    have h1 : (fun _ : Fin (4 * j) => y) = fun _ : Fin (4 * j) => y • (1 : ℝ) := by
      funext _; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_fin,
      iteratedDeriv_eq_iteratedFDeriv]
  rw [hdiag, smul_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at hlt1
  have hge := norm_iteratedDeriv_sol_ge j
  have hfac_le : ((4 * j).factorial : ℝ) ≤ ((4 * j : ℕ) : ℝ) ^ (4 * j) := by
    exact_mod_cast Nat.factorial_le_pow (4 * j)
  have h4j_ge4 : 4 ≤ 4 * j := by omega
  have hsq_le : ((4 * j : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (4 * j) := by
    exact_mod_cast nat_sq_le_two_pow (4 * j) h4j_ge4
  have hy4j : (1 : ℝ) ≤ y * ((4 * j : ℕ) : ℝ) := by
    have h1 : 1 < y * (j : ℝ) := by
      have := mul_lt_mul_of_pos_left hjy hy0
      rw [mul_one_div_cancel (ne_of_gt hy0)] at this
      exact this
    have h2 : (j : ℝ) ≤ ((4 * j : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ 4 * j)
    nlinarith
  have hbase : ((4 * j : ℕ) : ℝ) ≤ y * (2 : ℝ) ^ (4 * j) := by
    calc
      ((4 * j : ℕ) : ℝ) = 1 * ((4 * j : ℕ) : ℝ) := by ring
      _ ≤ (y * ((4 * j : ℕ) : ℝ)) * ((4 * j : ℕ) : ℝ) := by gcongr
      _ = y * ((4 * j : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ y * (2 : ℝ) ^ (4 * j) := by gcongr
  have hpow : ((4 * j : ℕ) : ℝ) ^ (4 * j) ≤ (y * (2 : ℝ) ^ (4 * j)) ^ (4 * j) :=
    pow_le_pow_left₀ (by positivity) hbase (4 * j)
  have hpow_eq : (y * (2 : ℝ) ^ (4 * j)) ^ (4 * j) = y ^ (4 * j) * (2 : ℝ) ^ (16 * j ^ 2) := by
    rw [mul_pow, ← pow_mul]
    congr 2; ring
  have hfac_pos : (0 : ℝ) < ((4 * j).factorial : ℝ) := by positivity
  have hprod_ge : ((4 * j).factorial : ℝ) ≤
      y ^ (4 * j) * ‖iteratedDeriv (4 * j) (fun x => sol (x, 0)) 0‖ := by
    calc
      ((4 * j).factorial : ℝ) ≤ ((4 * j : ℕ) : ℝ) ^ (4 * j) := hfac_le
      _ ≤ y ^ (4 * j) * (2 : ℝ) ^ (16 * j ^ 2) := by rw [← hpow_eq]; exact hpow
      _ ≤ y ^ (4 * j) * ‖iteratedDeriv (4 * j) (fun x => sol (x, 0)) 0‖ := by gcongr
  have hge1 : (1 : ℝ) ≤
      ((4 * j).factorial : ℝ)⁻¹ * y ^ (4 * j) *
        ‖iteratedDeriv (4 * j) (fun x => sol (x, 0)) 0‖ := by
    rw [mul_assoc, inv_mul_eq_div, one_le_div hfac_pos]
    exact hprod_ge
  linarith
