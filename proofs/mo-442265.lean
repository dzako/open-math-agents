import OMAStatements.S_mo_442265
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Disproof of `OMA.S_mo_442265.main` (MathOverflow 442265 — Comparison principle for elliptic PDE
with exponential nonlinearity).

In `ℝ²` (`n = 2`) on the unit ball (`R = 1`), the Liouville family of smooth, strictly radially
decreasing exact solutions to `Δu + exp(u) = 0` is given by
  `u_λ(x) = log(8λ / (1 + λ ‖x‖²)²)` for `λ > 0`.
Taking `φ = u_{1/2}` and `ψ = u_2`:
1. Both `φ` and `ψ` are `C^∞`, radially decreasing, and solve `Δu + exp(u) = 0` everywhere on `ℝ²`.
2. For `ψ = u_2`, every `r > 0` satisfies the exact identity
     `∫_{∂B(0, r)} |∇ψ| ds = σ(S¹) · 4λr²/(1 + λr²) = ∫_{B(0, r)} exp(ψ) dx`,
   where `σ(S¹) = volume.toSphere.real Set.univ = 2π > 0`.
3. On the boundary `r = 1`, `ψ(1) = log(16/9) = φ(1)`.
4. Yet at `r = 1/2 ∈ (0, 1)`, `ψ(1/2) = log(64/9) > log(256/81) = φ(1/2)`, AND
     `∫_{B(0, 1)} exp(ψ) dx = σ(S¹) · 8/3 > σ(S¹) · 4/3 = ∫_{B(0, 1)} exp(φ) dx`.
Hence both conclusions of the proposed comparison principle fail simultaneously.
-/

namespace OMA.P_mo_442265

open OMA.S_mo_442265 MeasureTheory
open scoped RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def uRad (lam r : ℝ) : ℝ :=
  Real.log (8 * lam / (1 + lam * r ^ 2) ^ 2)

private noncomputable def uFun (lam : ℝ) (x : E2) : ℝ :=
  uRad lam ‖x‖

private lemma denom_pos {lam : ℝ} (hlam : 0 < lam) (r : ℝ) : 0 < 1 + lam * r ^ 2 := by
  positivity

private lemma exp_uRad {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    Real.exp (uRad lam r) = 8 * lam / (1 + lam * r ^ 2) ^ 2 := by
  unfold uRad
  exact Real.exp_log (by positivity)

private lemma uRad_eq {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    uRad lam r = Real.log (8 * lam) - 2 * Real.log (1 + lam * r ^ 2) := by
  have h1 : (8 * lam : ℝ) ≠ 0 := by positivity
  have h2 : (1 + lam * r ^ 2 : ℝ) ≠ 0 := ne_of_gt (denom_pos hlam r)
  unfold uRad
  rw [Real.log_div h1 (pow_ne_zero 2 h2), Real.log_pow]
  norm_num

private lemma antitoneOn_uRad {lam : ℝ} (hlam : 0 < lam) :
    AntitoneOn (uRad lam) (Set.Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hle
  unfold uRad
  apply Real.log_le_log (by positivity)
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := by nlinarith [hr₁.1, hr₂.1]
  have hden : 1 + lam * r₁ ^ 2 ≤ 1 + lam * r₂ ^ 2 := by nlinarith
  have hden2 : (1 + lam * r₁ ^ 2) ^ 2 ≤ (1 + lam * r₂ ^ 2) ^ 2 := by
    nlinarith [denom_pos hlam r₁, denom_pos hlam r₂]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden2

private lemma contDiff_uFun {lam : ℝ} (hlam : 0 < lam) : ContDiff ℝ 2 (uFun lam) := by
  have heq : uFun lam = fun x : E2 =>
      Real.log (8 * lam) - 2 * Real.log (1 + lam * @inner ℝ E2 _ x x) := by
    ext x
    simp only [uFun, uRad_eq hlam, real_inner_self_eq_norm_sq]
  rw [heq]
  have hinner : ContDiff ℝ 2 (fun x : E2 => @inner ℝ E2 _ x x) :=
    contDiff_id.inner ℝ contDiff_id
  have hden : ContDiff ℝ 2 (fun x : E2 => 1 + lam * @inner ℝ E2 _ x x) :=
    contDiff_const.add (contDiff_const.mul hinner)
  have hlog : ContDiff ℝ 2 (fun x : E2 => Real.log (1 + lam * @inner ℝ E2 _ x x)) :=
    hden.log (fun x => by
      rw [real_inner_self_eq_norm_sq]
      exact ne_of_gt (denom_pos hlam ‖x‖))
  exact contDiff_const.sub (contDiff_const.mul hlog)

private lemma hasFDerivAt_norm_sq_E2 (x : E2) :
    HasFDerivAt (fun y : E2 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h := (hasFDerivAt_id x).inner (𝕜 := ℝ) (hasFDerivAt_id x)
  have hf : (fun y : E2 => @inner ℝ E2 _ y y) = fun y : E2 => ‖y‖ ^ 2 := by
    ext y
    exact real_inner_self_eq_norm_sq y
  simpa [hf, two_mul, real_inner_comm] using h.congr_fderiv (by
    ext v
    simp [real_inner_comm, two_mul])

private lemma hasFDerivAt_uFun {lam : ℝ} (hlam : 0 < lam) (x : E2) :
    HasFDerivAt (uFun lam) ((-(4 * lam / (1 + lam * ‖x‖ ^ 2))) • innerSL ℝ x) x := by
  have heq : uFun lam = fun y : E2 =>
      Real.log (8 * lam) - 2 * Real.log (1 + lam * ‖y‖ ^ 2) := by
    ext y
    exact uRad_eq hlam ‖y‖
  rw [heq]
  have hden : HasFDerivAt (fun y : E2 => 1 + lam * ‖y‖ ^ 2) ((2 * lam) • innerSL ℝ x) x := by
    have h1 := (hasFDerivAt_const (1 : ℝ) x).add ((hasFDerivAt_norm_sq_E2 x).const_mul lam)
    refine h1.congr_fderiv ?_
    ext v
    simp [mul_assoc]
    ring
  have hlog : HasFDerivAt (fun y : E2 => Real.log (1 + lam * ‖y‖ ^ 2))
      ((1 + lam * ‖x‖ ^ 2)⁻¹ • ((2 * lam) • innerSL ℝ x)) x :=
    hden.log (ne_of_gt (denom_pos hlam ‖x‖))
  have hsub := (hasFDerivAt_const (Real.log (8 * lam)) x).sub (hlog.const_mul 2)
  refine hsub.congr_fderiv ?_
  ext v
  simp
  ring

private lemma fderiv_uFun {lam : ℝ} (hlam : 0 < lam) (x : E2) :
    fderiv ℝ (uFun lam) x = (-(4 * lam / (1 + lam * ‖x‖ ^ 2))) • innerSL ℝ x :=
  (hasFDerivAt_uFun hlam x).fderiv

private lemma norm_innerSL_E2 (x : E2) : ‖innerSL ℝ x‖ = ‖x‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v => ?_
    simpa using abs_real_inner_le_norm x v
  · by_cases hx : x = 0
    · simp [hx]
    · have h1 := ContinuousLinearMap.le_opNorm (innerSL ℝ x) x
      simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg ‖x‖)] at h1
      have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx
      nlinarith

private lemma norm_fderiv_uFun {lam : ℝ} (hlam : 0 < lam) (x : E2) :
    ‖fderiv ℝ (uFun lam) x‖ = 4 * lam * ‖x‖ / (1 + lam * ‖x‖ ^ 2) := by
  rw [fderiv_uFun hlam x, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity), norm_innerSL_E2]
  ring

private lemma inner_single_E2 (y : E2) (i : Fin 2) :
    @inner ℝ E2 _ y (EuclideanSpace.single i (1 : ℝ)) = y i := by
  rw [EuclideanSpace.inner_single_right]
  simp

private lemma fderiv_uFun_single {lam : ℝ} (hlam : 0 < lam) (i : Fin 2) (y : E2) :
    fderiv ℝ (uFun lam) y (EuclideanSpace.single i (1 : ℝ)) =
      -(4 * lam) * (y i) / (1 + lam * ‖y‖ ^ 2) := by
  rw [fderiv_uFun hlam y, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    innerSL_apply_apply, inner_single_E2]
  ring

private lemma second_partial_uFun {lam : ℝ} (hlam : 0 < lam) (i : Fin 2) (x : E2) :
    fderiv ℝ (fun y : E2 => fderiv ℝ (uFun lam) y (EuclideanSpace.single i (1 : ℝ))) x
      (EuclideanSpace.single i (1 : ℝ)) =
      (-(4 * lam) * (1 + lam * ‖x‖ ^ 2) + 8 * lam ^ 2 * (x i) ^ 2) /
        (1 + lam * ‖x‖ ^ 2) ^ 2 := by
  let ei : E2 := EuclideanSpace.single i (1 : ℝ)
  have heq : (fun y : E2 => fderiv ℝ (uFun lam) y ei) =
      fun y : E2 => (-(4 * lam) * innerSL ℝ ei y) * (1 + lam * ‖y‖ ^ 2)⁻¹ := by
    ext y
    rw [fderiv_uFun_single hlam i y, innerSL_apply_apply, real_inner_comm, inner_single_E2,
      div_eq_mul_inv]
  change fderiv ℝ (fun y : E2 => fderiv ℝ (uFun lam) y ei) x ei = _
  rw [heq]
  have hproj : HasFDerivAt (fun y : E2 => innerSL ℝ ei y) (innerSL ℝ ei) x :=
    (innerSL ℝ ei).hasFDerivAt
  have hnum : HasFDerivAt (fun y : E2 => -(4 * lam) * innerSL ℝ ei y)
      ((-(4 * lam)) • innerSL ℝ ei) x :=
    hproj.const_mul (-(4 * lam))
  have hden : HasFDerivAt (fun y : E2 => 1 + lam * ‖y‖ ^ 2) ((2 * lam) • innerSL ℝ x) x := by
    have h1 := (hasFDerivAt_const (1 : ℝ) x).add ((hasFDerivAt_norm_sq_E2 x).const_mul lam)
    refine h1.congr_fderiv ?_
    ext v
    simp [mul_assoc]
    ring
  have hinv : HasFDerivAt (fun y : E2 => (1 + lam * ‖y‖ ^ 2)⁻¹)
      ((-((1 + lam * ‖x‖ ^ 2) ^ 2)⁻¹) • ((2 * lam) • innerSL ℝ x)) x :=
    (hasDerivAt_inv (ne_of_gt (denom_pos hlam ‖x‖))).comp_hasFDerivAt x hden
  have hmul : HasFDerivAt (fun y : E2 => (-(4 * lam) * innerSL ℝ ei y) * (1 + lam * ‖y‖ ^ 2)⁻¹)
      ((-(4 * lam) * innerSL ℝ ei x) •
          ((-((1 + lam * ‖x‖ ^ 2) ^ 2)⁻¹) • ((2 * lam) • innerSL ℝ x)) +
        (1 + lam * ‖x‖ ^ 2)⁻¹ • ((-(4 * lam)) • innerSL ℝ ei)) x :=
    hnum.mul hinv
  rw [hmul.fderiv]
  have hei_ei : innerSL ℝ ei ei = 1 := by
    rw [innerSL_apply_apply, inner_single_E2]
    simp [ei]
  have hei_x : innerSL ℝ ei x = x i := by
    rw [innerSL_apply_apply, real_inner_comm, inner_single_E2]
  have hx_ei : innerSL ℝ x ei = x i := by
    rw [innerSL_apply_apply, inner_single_E2]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, hei_ei, hei_x, hx_ei]
  have hd : 1 + lam * ‖x‖ ^ 2 ≠ 0 := ne_of_gt (denom_pos hlam ‖x‖)
  field_simp [hd]
  ring

private lemma laplacian_uFun_add_exp {lam : ℝ} (hlam : 0 < lam) (x : E2) :
    laplacian (uFun lam) x + Real.exp (uFun lam x) = 0 := by
  unfold laplacian
  simp_rw [second_partial_uFun hlam]
  rw [Fin.sum_univ_two]
  have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hexp : Real.exp (uFun lam x) = 8 * lam / (1 + lam * ‖x‖ ^ 2) ^ 2 := exp_uRad hlam ‖x‖
  rw [hexp, hnorm_sq]
  have hden : (1 + lam * ((x 0) ^ 2 + (x 1) ^ 2)) ^ 2 ≠ 0 := by
    rw [← hnorm_sq]
    exact pow_ne_zero 2 (ne_of_gt (denom_pos hlam ‖x‖))
  field_simp [hden]
  ring

private lemma sphereIntegral_grad_uFun {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    sphereIntegral r (fun x => ‖fderiv ℝ (uFun lam) x‖) =
      (volume : Measure E2).toSphere.real Set.univ * (4 * lam * r ^ 2 / (1 + lam * r ^ 2)) := by
  unfold sphereIntegral
  have hcongr : (fun u : Metric.sphere (0 : E2) 1 =>
      ‖fderiv ℝ (uFun lam) (r • (u : E2))‖) =
      fun _ => 4 * lam * r / (1 + lam * r ^ 2) := by
    ext u
    rw [norm_fderiv_uFun hlam]
    have hu : ‖(u : E2)‖ = 1 := by simp
    have hnorm : ‖r • (u : E2)‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
    rw [hnorm]
  rw [hcongr, integral_const, smul_eq_mul]
  simp only [Nat.reduceSub, pow_one]
  ring

private lemma ballIntegral_exp_uFun {lam r : ℝ} (hlam : 0 < lam) (hr : 0 < r) :
    ∫ x in Metric.ball (0 : E2) r, Real.exp (uFun lam x) =
      (volume : Measure E2).toSphere.real Set.univ * (4 * lam * r ^ 2 / (1 + lam * r ^ 2)) := by
  have hind : ∫ x in Metric.ball (0 : E2) r, Real.exp (uFun lam x) =
      ∫ x : E2, (Set.Iio r).indicator (fun s => Real.exp (uRad lam s)) ‖x‖ := by
    rw [← MeasureTheory.integral_indicator measurableSet_ball]
    congr 1
    ext x
    by_cases hx : x ∈ Metric.ball (0 : E2) r
    · have hxr : ‖x‖ < r := by simpa [Metric.mem_ball] using hx
      simp [hx, hxr, uFun]
    · have hxr : ¬ ‖x‖ < r := by simpa [Metric.mem_ball] using hx
      simp [hx, hxr]
  rw [hind, MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure E2))]
  have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
  have hsph : (volume : Measure E2).toSphere.real Set.univ =
      (Module.finrank ℝ E2 : ℝ) * (volume : Measure E2).real (Metric.ball 0 1) :=
    MeasureTheory.Measure.toSphere_real_apply_univ _
  rw [nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← hsph]
  congr 1
  rw [hdim]
  simp only [Nat.reduceSub, pow_one, smul_eq_mul]
  have hIoi : ∫ y in Set.Ioi (0 : ℝ), y * (Set.Iio r).indicator (fun s => Real.exp (uRad lam s)) y =
      ∫ y in Set.Ioc (0 : ℝ) r, y * Real.exp (uRad lam y) := by
    have heq1 : ∫ y in Set.Ioi (0 : ℝ), y * (Set.Iio r).indicator (fun s => Real.exp (uRad lam s)) y =
        ∫ y in Set.Ioo (0 : ℝ) r, y * Real.exp (uRad lam y) := by
      have hsub : Set.Ioo (0 : ℝ) r = Set.Ioi (0 : ℝ) ∩ Set.Iio r := rfl
      rw [hsub, ← MeasureTheory.setIntegral_indicator measurableSet_Iio]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro y _
      by_cases hy : y ∈ Set.Iio r <;> simp [hy]
    rw [heq1, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hIoi, ← intervalIntegral.integral_of_le (le_of_lt hr)]
  have hcongr_int : ∫ y in (0 : ℝ)..r, y * Real.exp (uRad lam y) =
      ∫ y in (0 : ℝ)..r, 8 * lam * y / (1 + lam * y ^ 2) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [exp_uRad hlam y]
    ring
  rw [hcongr_int]
  let F : ℝ → ℝ := fun y => -4 / (1 + lam * y ^ 2)
  have hF : ∀ y ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt F (8 * lam * y / (1 + lam * y ^ 2) ^ 2) y := by
    intro y _
    have hden_d : HasDerivAt (fun t : ℝ => 1 + lam * t ^ 2) (2 * lam * y) y := by
      have h := (hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_pow 2 y).const_mul lam)
      refine h.congr_deriv ?_
      simp
      ring
    have hdiv := (hasDerivAt_const y (-4 : ℝ)).div hden_d (ne_of_gt (denom_pos hlam y))
    refine hdiv.congr_deriv ?_
    ring
  have hint_cont : Continuous (fun y : ℝ => 8 * lam * y / (1 + lam * y ^ 2) ^ 2) := by
    refine (continuous_const.mul continuous_id).div ?_ (fun y =>
      pow_ne_zero 2 (ne_of_gt (denom_pos hlam y)))
    exact (continuous_const.add (continuous_const.mul (continuous_pow 2))).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hint_cont.intervalIntegrable 0 r)]
  dsimp only [F]
  have hd : 1 + lam * r ^ 2 ≠ 0 := ne_of_gt (denom_pos hlam r)
  field_simp [hd]
  ring

private lemma toSphere_real_pos : 0 < (volume : Measure E2).toSphere.real Set.univ := by
  rw [MeasureTheory.Measure.toSphere_real_apply_univ]
  have hdim : (0 : ℝ) < (Module.finrank ℝ E2 : ℝ) := by simp [E2]
  have hball_ne_zero : (volume : Measure E2) (Metric.ball 0 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.2 zero_lt_one)).ne'
  have hball_lt_top : (volume : Measure E2) (Metric.ball 0 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hball_pos : 0 < (volume : Measure E2).real (Metric.ball 0 1) :=
    ENNReal.toReal_pos hball_ne_zero hball_lt_top
  exact mul_pos hdim hball_pos

end OMA.P_mo_442265

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442265.main) := by
  open OMA.S_mo_442265 OMA.P_mo_442265 MeasureTheory in
  intro hmain
  have hspec := hmain 2 le_rfl 1 zero_lt_one (uRad (1 / 2)) (uRad 2)
    (contDiff_uFun (by norm_num)).contDiffOn
    (contDiff_uFun (by norm_num)).continuous.continuousOn
    (antitoneOn_uRad (by norm_num))
    (fun x _ => laplacian_uFun_add_exp (by norm_num) x)
    ((contDiff_uFun (by norm_num)).of_le (by norm_num)).contDiffOn
    (contDiff_uFun (by norm_num)).continuous.continuousOn
    (antitoneOn_uRad (by norm_num))
    (fun r hr => by
      change sphereIntegral r (fun x => ‖fderiv ℝ (uFun 2) x‖) ≤
        ∫ x in Metric.ball (0 : E2) r, Real.exp (uFun 2 x)
      rw [sphereIntegral_grad_uFun (by norm_num) hr.1,
        ballIntegral_exp_uFun (by norm_num) hr.1])
    (by
      unfold uRad
      norm_num)
  rcases hspec with hpt | hint
  · have hhalf := hpt (1 / 2) ⟨by norm_num, by norm_num⟩
    unfold uRad at hhalf
    have hlt : 8 * (1 / 2 : ℝ) / (1 + 1 / 2 * (1 / 2) ^ 2) ^ 2 <
        8 * (2 : ℝ) / (1 + 2 * (1 / 2) ^ 2) ^ 2 := by norm_num
    have hlog_lt := Real.log_lt_log (by norm_num) hlt
    linarith
  · change ∫ x in Metric.ball (0 : E2) 1, Real.exp (uFun 2 x) ≤
      ∫ x in Metric.ball (0 : E2) 1, Real.exp (uFun (1 / 2) x) at hint
    rw [ballIntegral_exp_uFun (lam := 2) (by norm_num) zero_lt_one,
      ballIntegral_exp_uFun (lam := 1 / 2) (by norm_num) zero_lt_one] at hint
    have hpos := toSphere_real_pos
    have h1 : (4 * (2 : ℝ) * 1 ^ 2 / (1 + 2 * 1 ^ 2)) = 8 / 3 := by norm_num
    have h2 : (4 * (1 / 2 : ℝ) * 1 ^ 2 / (1 + 1 / 2 * 1 ^ 2)) = 4 / 3 := by norm_num
    rw [h1, h2] at hint
    nlinarith
