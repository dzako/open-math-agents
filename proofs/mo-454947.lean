import OMAStatements.S_mo_454947
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Compactness.Compact

/-!
# Disproof of MathOverflow 454947

We show that the real-analytic polynomial vector field
$$X_0(x_0, x_1) = (x_0^2 + x_1^2 - 1)(x_0, x_1)$$
on $\mathbb{R}^2$ cannot have $g$-harmonic divergence $\operatorname{Div}_\Omega X_0$ for any
smooth Riemannian metric $g$ and any smooth non-vanishing volume density $\rho$ on $\mathbb{R}^2$.

At every zero $p$ of $X_0$, $\operatorname{Div}_\Omega X_0(p) = \operatorname{div}_{\mathrm{eucl}} X_0(p)$
is independent of $\rho$: it equals $-2$ at the origin and $+2$ on the entire unit circle
$x_0^2 + x_1^2 = 1$. If $\Delta_g(\operatorname{Div}_\Omega X_0) = 0$, the Hopf perturbation
$w(x) = \operatorname{Div}_\Omega X_0(x) - \varepsilon e^{\lambda x_0}$ attains its minimum on the
closed unit disk at an interior point $x^*$, where $\nabla w(x^*) = 0$ and the second-derivative
test in directions $(g^{00}, g^{01})$ and $(0, 1)$ forces $\Delta_g w(x^*) \ge 0$, contradicting
$\Delta_g w(x^*) = -\varepsilon e^{\lambda x^*_0}(g^{00}(x^*)\lambda^2 + b^0(x^*)\lambda) < 0$.
-/

namespace OMA.Mo454947Disproof

open OMA.S_mo_454947 Filter Topology
open scoped BigOperators

noncomputable section

/-- Counterexample analytic vector field $X_0(x) = (\|x\|_2^2 - 1) x$ on $\mathbb{R}^2$. -/
def X₀ (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => (x 0 ^ 2 + x 1 ^ 2 - 1) * x i

lemma X₀_analytic : ∀ i : Fin 2, AnalyticOnNhd ℝ (fun x => X₀ x i) Set.univ := by
  intro i x _
  have h0 : AnalyticAt ℝ (fun y : Fin 2 → ℝ => y 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).analyticAt x
  have h1 : AnalyticAt ℝ (fun y : Fin 2 → ℝ => y 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).analyticAt x
  have hi : AnalyticAt ℝ (fun y : Fin 2 → ℝ => y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) i).analyticAt x
  exact (((h0.pow 2).add (h1.pow 2)).sub analyticAt_const).mul hi

lemma X₀_contDiff (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun x => X₀ x i) := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ => y 0) := contDiff_apply ℝ ℝ 0
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ => y 1) := contDiff_apply ℝ ℝ 1
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ => y i) := contDiff_apply ℝ ℝ i
  exact (((h0.pow 2).add (h1.pow 2)).sub contDiff_const).mul hi

/-! ### Partial derivative calculus helpers -/

lemma partialDeriv_add {f₁ f₂ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (i : Fin 2) :
    partialDeriv i (fun y => f₁ y + f₂ y) x = partialDeriv i f₁ x + partialDeriv i f₂ x := by
  simp only [partialDeriv, fderiv_fun_add h₁ h₂, add_apply]

lemma partialDeriv_sub {f₁ f₂ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (i : Fin 2) :
    partialDeriv i (fun y => f₁ y - f₂ y) x = partialDeriv i f₁ x - partialDeriv i f₂ x := by
  simp only [partialDeriv, fderiv_fun_sub h₁ h₂, sub_apply]

lemma partialDeriv_mul {f₁ f₂ : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) (i : Fin 2) :
    partialDeriv i (fun y => f₁ y * f₂ y) x =
      partialDeriv i f₁ x * f₂ x + f₁ x * partialDeriv i f₂ x := by
  simp only [partialDeriv, fderiv_fun_mul h₁ h₂, add_apply, smul_apply, smul_eq_mul]
  ring

lemma partialDeriv_const_mul {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f x) (i : Fin 2) :
    partialDeriv i (fun y => c * f y) x = c * partialDeriv i f x := by
  rw [partialDeriv_mul (differentiableAt_const c) hf i]
  simp [partialDeriv]

lemma partialDeriv_contDiff {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (partialDeriv i f) := by
  unfold partialDeriv
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact hfd.clm_apply contDiff_const

lemma partialDeriv_X₀_zero (x : Fin 2 → ℝ) :
    partialDeriv 0 (fun y => X₀ y 0) x = 3 * x 0 ^ 2 + x 1 ^ 2 - 1 := by
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hp0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0) pr0 x := hasFDerivAt_apply 0 x
  have hp1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1) pr1 x := hasFDerivAt_apply 1 x
  have hsq0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0 ^ 2) ((2 * x 0) • pr0) x := by
    have h := hp0.fun_mul hp0
    have hf : (fun y : Fin 2 → ℝ => y 0 * y 0) = (fun y => y 0 ^ 2) := by ext y; ring
    have he : x 0 • pr0 + x 0 • pr0 = (2 * x 0) • pr0 := by ext v; simp [pr0]; ring
    rwa [hf, he] at h
  have hsq1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1 ^ 2) ((2 * x 1) • pr1) x := by
    have h := hp1.fun_mul hp1
    have hf : (fun y : Fin 2 → ℝ => y 1 * y 1) = (fun y => y 1 ^ 2) := by ext y; ring
    have he : x 1 • pr1 + x 1 • pr1 = (2 * x 1) • pr1 := by ext v; simp [pr1]; ring
    rwa [hf, he] at h
  have hr : HasFDerivAt (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2 - 1)
      ((2 * x 0) • pr0 + (2 * x 1) • pr1) x := by
    simpa using (hsq0.fun_add hsq1).fun_sub (hasFDerivAt_const (1 : ℝ) x)
  have htot := hr.fun_mul hp0
  change HasFDerivAt (fun y => X₀ y 0) _ x at htot
  simp only [partialDeriv, htot.fderiv]
  simp [pr0, pr1]
  ring

lemma partialDeriv_X₀_one (x : Fin 2 → ℝ) :
    partialDeriv 1 (fun y => X₀ y 1) x = x 0 ^ 2 + 3 * x 1 ^ 2 - 1 := by
  let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  let pr1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hp0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0) pr0 x := hasFDerivAt_apply 0 x
  have hp1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1) pr1 x := hasFDerivAt_apply 1 x
  have hsq0 : HasFDerivAt (fun y : Fin 2 → ℝ => y 0 ^ 2) ((2 * x 0) • pr0) x := by
    have h := hp0.fun_mul hp0
    have hf : (fun y : Fin 2 → ℝ => y 0 * y 0) = (fun y => y 0 ^ 2) := by ext y; ring
    have he : x 0 • pr0 + x 0 • pr0 = (2 * x 0) • pr0 := by ext v; simp [pr0]; ring
    rwa [hf, he] at h
  have hsq1 : HasFDerivAt (fun y : Fin 2 → ℝ => y 1 ^ 2) ((2 * x 1) • pr1) x := by
    have h := hp1.fun_mul hp1
    have hf : (fun y : Fin 2 → ℝ => y 1 * y 1) = (fun y => y 1 ^ 2) := by ext y; ring
    have he : x 1 • pr1 + x 1 • pr1 = (2 * x 1) • pr1 := by ext v; simp [pr1]; ring
    rwa [hf, he] at h
  have hr : HasFDerivAt (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2 - 1)
      ((2 * x 0) • pr0 + (2 * x 1) • pr1) x := by
    simpa using (hsq0.fun_add hsq1).fun_sub (hasFDerivAt_const (1 : ℝ) x)
  have htot := hr.fun_mul hp1
  change HasFDerivAt (fun y => X₀ y 1) _ x at htot
  simp only [partialDeriv, htot.fderiv]
  simp [pr0, pr1]
  ring

lemma divVol_X₀_contDiff {ρ : (Fin 2 → ℝ) → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρne : ∀ x, ρ x ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (divVol ρ X₀) := by
  unfold divVol
  refine (contDiff_const.div hρ hρne).mul ?_
  refine ContDiff.sum fun i _ => ?_
  exact partialDeriv_contDiff (hρ.mul (X₀_contDiff i)) i

lemma divVol_X₀_at_zero {ρ : (Fin 2 → ℝ) → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρne : ∀ x, ρ x ≠ 0) :
    divVol ρ X₀ 0 = -2 := by
  have hdρ : DifferentiableAt ℝ ρ 0 := (hρ.differentiable (by simp)).differentiableAt
  have hd0 : DifferentiableAt ℝ (fun y => X₀ y 0) 0 :=
    ((X₀_contDiff 0).differentiable (by simp)).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y => X₀ y 1) 0 :=
    ((X₀_contDiff 1).differentiable (by simp)).differentiableAt
  unfold divVol
  rw [Fin.sum_univ_two, partialDeriv_mul hdρ hd0 0, partialDeriv_mul hdρ hd1 1,
    partialDeriv_X₀_zero, partialDeriv_X₀_one]
  have hne := hρne 0
  simp only [X₀, Pi.zero_apply]
  field_simp [hne]
  ring

lemma divVol_X₀_on_circle {ρ : (Fin 2 → ℝ) → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hρne : ∀ x, ρ x ≠ 0) {x : Fin 2 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 = 1) :
    divVol ρ X₀ x = 2 := by
  have hdρ : DifferentiableAt ℝ ρ x := (hρ.differentiable (by simp)).differentiableAt
  have hd0 : DifferentiableAt ℝ (fun y => X₀ y 0) x :=
    ((X₀_contDiff 0).differentiable (by simp)).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y => X₀ y 1) x :=
    ((X₀_contDiff 1).differentiable (by simp)).differentiableAt
  unfold divVol
  rw [Fin.sum_univ_two, partialDeriv_mul hdρ hd0 0, partialDeriv_mul hdρ hd1 1,
    partialDeriv_X₀_zero, partialDeriv_X₀_one]
  have hX0 : X₀ x 0 = 0 := by simp only [X₀, hx, sub_self, zero_mul]
  have hX1 : X₀ x 1 = 0 := by simp only [X₀, hx, sub_self, zero_mul]
  have hne := hρne x
  rw [hX0, hX1]
  have hsum : ρ x * (3 * x 0 ^ 2 + x 1 ^ 2 - 1) + ρ x * (x 0 ^ 2 + 3 * x 1 ^ 2 - 1) =
      2 * ρ x := by linear_combination 4 * ρ x * hx
  field_simp [hne]
  linarith

/-! ### Metric positivity and Laplace–Beltrami expansion -/

lemma metric_g00_pos {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) (x : Fin 2 → ℝ) : 0 < g x 0 0 := by
  have hne : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := by
    intro h0; have := congrFun h0 0; simp at this
  have hpos := hg.2.2 x (Pi.single 0 1) hne
  simpa [Fin.sum_univ_two] using hpos

lemma metric_g11_pos {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) (x : Fin 2 → ℝ) : 0 < g x 1 1 := by
  have hne : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := by
    intro h0; have := congrFun h0 1; simp at this
  have hpos := hg.2.2 x (Pi.single 1 1) hne
  simpa [Fin.sum_univ_two] using hpos

lemma metricDet_pos {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) (x : Fin 2 → ℝ) : 0 < metricDet g x := by
  have h00 := metric_g00_pos hg x
  have hsym := hg.2.1 x 0 1
  have hne : ![-(g x 0 1), g x 0 0] ≠ (0 : Fin 2 → ℝ) := by
    intro h0; have := congrFun h0 1; simp at this; linarith
  have hpos := hg.2.2 x ![-(g x 0 1), g x 0 0] hne
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hsym] at hpos
  have hfact : g x 0 0 * -(g x 1 0) * -(g x 1 0) + g x 1 0 * -(g x 1 0) * g x 0 0 +
      (g x 1 0 * g x 0 0 * -(g x 1 0) + g x 1 1 * g x 0 0 * g x 0 0) =
      g x 0 0 * metricDet g x := by
    simp only [metricDet, hsym]; ring
  rw [hfact] at hpos
  exact (mul_pos_iff_of_pos_left h00).mp hpos

lemma metricDet_contDiff {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) : ContDiff ℝ (⊤ : ℕ∞) (metricDet g) :=
  ((hg.1 0 0).mul (hg.1 1 1)).sub ((hg.1 0 1).mul (hg.1 1 0))

lemma sqrt_metricDet_contDiff {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => Real.sqrt (metricDet g x)) :=
  (metricDet_contDiff hg).sqrt fun x => (metricDet_pos hg x).ne'

lemma metricInv_contDiff {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => metricInv g x i j) := by
  have hD := metricDet_contDiff hg
  have hDne : ∀ x, metricDet g x ≠ 0 := fun x => (metricDet_pos hg x).ne'
  match i, j with
  | 0, 0 => exact (hg.1 1 1).div hD hDne
  | 0, 1 => exact (hg.1 0 1).neg.div hD hDne
  | 1, 0 => exact (hg.1 1 0).neg.div hD hDne
  | 1, 1 => exact (hg.1 0 0).div hD hDne

lemma metricInv_symm {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) (x : Fin 2 → ℝ) :
    metricInv g x 0 1 = metricInv g x 1 0 := by
  simp only [metricInv, Matrix.of_apply, hg.2.1 x 0 1]

lemma metricInv_00_pos {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) (x : Fin 2 → ℝ) :
    0 < metricInv g x 0 0 := by
  simp only [metricInv, Matrix.of_apply]
  exact div_pos (metric_g11_pos hg x) (metricDet_pos hg x)

lemma metricInv_det_pos {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) (x : Fin 2 → ℝ) :
    0 < metricInv g x 0 0 * metricInv g x 1 1 - metricInv g x 0 1 ^ 2 := by
  have hD := metricDet_pos hg x
  have hDne := hD.ne'
  have hsym := hg.2.1 x 0 1
  have heq : metricInv g x 0 0 * metricInv g x 1 1 - metricInv g x 0 1 ^ 2 =
      1 / metricDet g x := by
    simp only [metricInv, Matrix.of_apply]
    have hnum : g x 1 1 * g x 0 0 - (-g x 0 1) ^ 2 = metricDet g x := by
      simp only [metricDet, hsym]; ring
    field_simp [hDne]
    linarith
  rw [heq]
  exact one_div_pos.mpr hD

/-- First-order drift coefficient $b^j(x) = \frac{1}{\sqrt{\det g}}\sum_i \partial_i(\sqrt{\det g}\,g^{ij})$
of $\Delta_g$. -/
def bCoeff (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  (1 / Real.sqrt (metricDet g x)) *
    ∑ i : Fin 2, partialDeriv i (fun y => Real.sqrt (metricDet g y) * metricInv g y i j) x

lemma bCoeff_contDiff {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) (j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (bCoeff g j) := by
  unfold bCoeff
  refine (contDiff_const.div (sqrt_metricDet_contDiff hg)
    (fun x => (Real.sqrt_pos.mpr (metricDet_pos hg x)).ne')).mul ?_
  refine ContDiff.sum fun i _ => ?_
  exact partialDeriv_contDiff ((sqrt_metricDet_contDiff hg).mul (metricInv_contDiff hg i j)) i

lemma laplaceBeltrami_expand {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (x : Fin 2 → ℝ) :
    laplaceBeltrami g u x =
      ∑ i : Fin 2, ∑ j : Fin 2, metricInv g x i j * partialDeriv i (partialDeriv j u) x +
      ∑ j : Fin 2, bCoeff g j x * partialDeriv j u x := by
  have hsD_pos : 0 < Real.sqrt (metricDet g x) := Real.sqrt_pos.mpr (metricDet_pos hg x)
  have hsD_ne : Real.sqrt (metricDet g x) ≠ 0 := hsD_pos.ne'
  have hterm : ∀ i j : Fin 2,
      partialDeriv i
        (fun y => Real.sqrt (metricDet g y) * metricInv g y i j * partialDeriv j u y) x =
      partialDeriv i (fun y => Real.sqrt (metricDet g y) * metricInv g y i j) x *
        partialDeriv j u x +
      Real.sqrt (metricDet g x) * metricInv g x i j * partialDeriv i (partialDeriv j u) x := by
    intro i j
    have ha : DifferentiableAt ℝ (fun y => Real.sqrt (metricDet g y) * metricInv g y i j) x :=
      (((sqrt_metricDet_contDiff hg).mul (metricInv_contDiff hg i j)).differentiable
        (by simp)).differentiableAt
    have hb : DifferentiableAt ℝ (partialDeriv j u) x :=
      ((partialDeriv_contDiff hu j).differentiable (by simp)).differentiableAt
    exact partialDeriv_mul ha hb i
  unfold laplaceBeltrami bCoeff
  simp only [hterm, Fin.sum_univ_two]
  field_simp [hsD_ne]
  ring

lemma laplaceBeltrami_sub_const_mul {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (c : ℝ) (x : Fin 2 → ℝ) :
    laplaceBeltrami g (fun y => u y - c * v y) x =
      laplaceBeltrami g u x - c * laplaceBeltrami g v x := by
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun y => u y - c * v y) := hu.sub (contDiff_const.mul hv)
  rw [laplaceBeltrami_expand hg hsub x, laplaceBeltrami_expand hg hu x,
    laplaceBeltrami_expand hg hv x]
  have hp1 : ∀ j : Fin 2, ∀ y : Fin 2 → ℝ,
      partialDeriv j (fun z => u z - c * v z) y =
      partialDeriv j u y - c * partialDeriv j v y := by
    intro j y
    have hdu := (hu.differentiable (by simp)).differentiableAt (x := y)
    have hdv := (hv.differentiable (by simp)).differentiableAt (x := y)
    rw [partialDeriv_sub hdu ((differentiableAt_const c).fun_mul hdv) j,
      partialDeriv_const_mul c hdv j]
  have hp2 : ∀ i j : Fin 2,
      partialDeriv i (partialDeriv j (fun z => u z - c * v z)) x =
      partialDeriv i (partialDeriv j u) x - c * partialDeriv i (partialDeriv j v) x := by
    intro i j
    have hfun : partialDeriv j (fun z => u z - c * v z) =
        fun y => partialDeriv j u y - c * partialDeriv j v y := funext (hp1 j)
    rw [hfun]
    have hdu := ((partialDeriv_contDiff hu j).differentiable (by simp)).differentiableAt (x := x)
    have hdv := ((partialDeriv_contDiff hv j).differentiable (by simp)).differentiableAt (x := x)
    rw [partialDeriv_sub hdu ((differentiableAt_const c).fun_mul hdv) i,
      partialDeriv_const_mul c hdv i]
  simp only [hp2, hp1, Fin.sum_univ_two]
  ring

/-! ### Hopf barrier function $e^{\lambda x_0}$ -/

def expBarrier (lam : ℝ) (x : Fin 2 → ℝ) : ℝ := Real.exp (lam * x 0)

lemma expBarrier_contDiff (lam : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (expBarrier lam) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 0))

lemma partialDeriv_expBarrier_zero (lam : ℝ) (x : Fin 2 → ℝ) :
    partialDeriv 0 (expBarrier lam) x = lam * expBarrier lam x := by
  have hlin : HasFDerivAt (fun y : Fin 2 → ℝ => lam * y 0)
      (lam • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x := by
    simpa using (hasFDerivAt_apply (0 : Fin 2) x).const_mul lam
  have hexp : HasFDerivAt (expBarrier lam)
      (Real.exp (lam * x 0) • (lam • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))) x :=
    (Real.hasDerivAt_exp (lam * x 0)).comp_hasFDerivAt x hlin
  simp only [partialDeriv, hexp.fderiv, expBarrier]
  simp [mul_comm]

lemma partialDeriv_expBarrier_one (lam : ℝ) (x : Fin 2 → ℝ) :
    partialDeriv 1 (expBarrier lam) x = 0 := by
  have hlin : HasFDerivAt (fun y : Fin 2 → ℝ => lam * y 0)
      (lam • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x := by
    simpa using (hasFDerivAt_apply (0 : Fin 2) x).const_mul lam
  have hexp : HasFDerivAt (expBarrier lam)
      (Real.exp (lam * x 0) • (lam • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2))) x :=
    (Real.hasDerivAt_exp (lam * x 0)).comp_hasFDerivAt x hlin
  simp only [partialDeriv, hexp.fderiv]
  simp

lemma laplaceBeltrami_expBarrier {g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hg : IsSmoothRiemannianMetric g) (lam : ℝ) (x : Fin 2 → ℝ) :
    laplaceBeltrami g (expBarrier lam) x =
      expBarrier lam x * (metricInv g x 0 0 * lam ^ 2 + bCoeff g 0 x * lam) := by
  rw [laplaceBeltrami_expand hg (expBarrier_contDiff lam) x]
  have hf0 : partialDeriv 0 (expBarrier lam) = fun y => lam * expBarrier lam y :=
    funext (partialDeriv_expBarrier_zero lam)
  have hf1 : partialDeriv 1 (expBarrier lam) = fun _ => (0 : ℝ) :=
    funext (partialDeriv_expBarrier_one lam)
  have hde : DifferentiableAt ℝ (expBarrier lam) x :=
    ((expBarrier_contDiff lam).differentiable (by simp)).differentiableAt
  have h00 : partialDeriv 0 (partialDeriv 0 (expBarrier lam)) x = lam ^ 2 * expBarrier lam x := by
    rw [hf0, partialDeriv_const_mul lam hde 0, partialDeriv_expBarrier_zero]; ring
  have h10 : partialDeriv 1 (partialDeriv 0 (expBarrier lam)) x = 0 := by
    rw [hf0, partialDeriv_const_mul lam hde 1, partialDeriv_expBarrier_one, mul_zero]
  have h01 : partialDeriv 0 (partialDeriv 1 (expBarrier lam)) x = 0 := by
    rw [hf1]; simp [partialDeriv]
  have h11 : partialDeriv 1 (partialDeriv 1 (expBarrier lam)) x = 0 := by
    rw [hf1]; simp [partialDeriv]
  simp only [Fin.sum_univ_two, h00, h10, h01, h11, partialDeriv_expBarrier_zero,
    partialDeriv_expBarrier_one]
  ring

/-! ### Directional first and second derivative tests at a local minimum -/

lemma fderiv_apply_eq_sum {f : (Fin 2 → ℝ) → ℝ} (x v : Fin 2 → ℝ) :
    fderiv ℝ f x v = v 0 * partialDeriv 0 f x + v 1 * partialDeriv 1 f x := by
  have hvec : v = v 0 • Pi.single (0 : Fin 2) (1 : ℝ) +
      v 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hvec]
  simp only [map_add, map_smul, smul_eq_mul, partialDeriv]

lemma hasDerivAt_along_line {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x v : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v))
      (v 0 * partialDeriv 0 f (x + t • v) + v 1 * partialDeriv 1 f (x + t • v)) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hfd : HasFDerivAt f (fderiv ℝ f (x + t • v)) (x + t • v) :=
    ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt t hline
  rw [fderiv_apply_eq_sum (x + t • v) v] at hcomp
  exact hcomp

lemma localMin_secondDeriv_nonneg {φ φ' : ℝ → ℝ} {a : ℝ}
    (hmin : IsLocalMin φ 0)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (hφ' : HasDerivAt φ' a 0) :
    φ' 0 = 0 ∧ 0 ≤ a := by
  have h0 : φ' 0 = 0 := hmin.hasDerivAt_eq_zero (hφ 0)
  refine ⟨h0, ?_⟩
  by_contra ha
  push Not at ha
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hφ'
  rw [h0] at hslope
  have hev_neg : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (φ' (0 + t) - 0) < 0 :=
    hslope.eventually (Iio_mem_nhds ha)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨δ₁, hδ₁, hneg⟩ := hev_neg
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨δ₂, hδ₂, hle⟩ := hmin
  set r := min δ₁ δ₂ / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt₁ : r < δ₁ := by
    simp only [r]; linarith [min_le_left δ₁ δ₂]
  have hr_lt₂ : r < δ₂ := by
    simp only [r]; linarith [min_le_right δ₁ δ₂]
  have hcont : ContinuousOn φ (Set.Icc 0 r) :=
    fun t _ => (hφ t).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo 0 r, HasDerivAt φ (φ' t) t := fun t _ => hφ t
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hr_pos hcont hdiff
  have hc_pos : 0 < c := hc.1
  have hc_lt₁ : c < δ₁ := lt_trans hc.2 hr_lt₁
  have hc_dist : dist c 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]; exact hc_lt₁
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hdiv_neg : c⁻¹ * φ' c < 0 := by
    have := hneg hc_dist hc_ne
    simpa [smul_eq_mul, zero_add, sub_zero] using this
  have hφ'_neg : φ' c < 0 := by
    have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc_pos
    nlinarith
  have hr_dist : dist r 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt₂
  have hφ_ge : φ 0 ≤ φ r := hle hr_dist
  have hφ'_nonneg : 0 ≤ φ' c := by
    rw [hslope_eq, sub_zero]
    exact div_nonneg (by linarith) hr_pos.le
  linarith

lemma localMin_grad_and_hessian {w : (Fin 2 → ℝ) → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    {x : Fin 2 → ℝ} (hmin : IsLocalMin w x) (v : Fin 2 → ℝ) :
    v 0 * partialDeriv 0 w x + v 1 * partialDeriv 1 w x = 0 ∧
    0 ≤ v 0 ^ 2 * partialDeriv 0 (partialDeriv 0 w) x +
        v 0 * v 1 * (partialDeriv 0 (partialDeriv 1 w) x + partialDeriv 1 (partialDeriv 0 w) x) +
        v 1 ^ 2 * partialDeriv 1 (partialDeriv 1 w) x := by
  let φ : ℝ → ℝ := fun s => w (x + s • v)
  let φ' : ℝ → ℝ := fun s =>
    v 0 * partialDeriv 0 w (x + s • v) + v 1 * partialDeriv 1 w (x + s • v)
  have hmin_φ : IsLocalMin φ 0 := by
    have hcont : ContinuousAt (fun s : ℝ => x + s • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have htend : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
      simpa using hcont.tendsto
    have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), w x ≤ w (x + s • v) := htend.eventually hmin
    simpa [IsLocalMin, IsMinFilter, φ] using hmem
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := hasDerivAt_along_line hw x v
  have hd0 := hasDerivAt_along_line (partialDeriv_contDiff hw 0) x v 0
  have hd1 := hasDerivAt_along_line (partialDeriv_contDiff hw 1) x v 0
  have hφ' : HasDerivAt φ'
      (v 0 * (v 0 * partialDeriv 0 (partialDeriv 0 w) (x + (0 : ℝ) • v) +
          v 1 * partialDeriv 1 (partialDeriv 0 w) (x + (0 : ℝ) • v)) +
       v 1 * (v 0 * partialDeriv 0 (partialDeriv 1 w) (x + (0 : ℝ) • v) +
          v 1 * partialDeriv 1 (partialDeriv 1 w) (x + (0 : ℝ) • v))) 0 :=
    (hd0.const_mul (v 0)).add (hd1.const_mul (v 1))
  have hres := localMin_secondDeriv_nonneg hmin_φ hφ hφ'
  simp only [φ', zero_smul, add_zero] at hres
  refine ⟨hres.1, ?_⟩
  linarith [hres.2]

/-! ### Main disproof via Hopf minimum principle on the closed unit disk -/

lemma closedUnitDisk_compact :
    IsCompact {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
  have hclosed : IsClosed {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1} := by
    have hcont : Continuous (fun x : Fin 2 → ℝ => x 0 ^ 2 + x 1 ^ 2) :=
      ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
    exact isClosed_le hcont continuous_const
  have hsub : {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1} ⊆ Metric.closedBall 0 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    have hsq : x i ^ 2 ≤ 1 := by
      change x 0 ^ 2 + x 1 ^ 2 ≤ 1 at hx
      match i with
      | 0 => nlinarith [sq_nonneg (x 1)]
      | 1 => nlinarith [sq_nonneg (x 0)]
    have habs : |x i| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (x i)]
  exact (isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset hclosed hsub

end

end OMA.Mo454947Disproof

open OMA.S_mo_454947 OMA.Mo454947Disproof Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454947.main) := by
  intro hmain
  obtain ⟨g, ρ, hg, hρ, hρne, hharm⟩ := hmain X₀ X₀_analytic
  set D : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 ≤ 1}
  have hD_comp : IsCompact D := closedUnitDisk_compact
  have h0D : (0 : Fin 2 → ℝ) ∈ D := by simp [D]
  have hD_ne : D.Nonempty := ⟨0, h0D⟩
  -- Positive lower bound for g^{00} on D and upper bound for |b^0| on D
  have hg00_cont : ContinuousOn (fun x => metricInv g x 0 0) D :=
    (metricInv_contDiff hg 0 0).continuous.continuousOn
  obtain ⟨x₁, hx₁D, hx₁min⟩ := hD_comp.exists_isMinOn hD_ne hg00_cont
  set c₀ := metricInv g x₁ 0 0
  have hc₀_pos : 0 < c₀ := metricInv_00_pos hg x₁
  have hb0_cont : ContinuousOn (fun x => |bCoeff g 0 x|) D :=
    (bCoeff_contDiff hg 0).continuous.abs.continuousOn
  obtain ⟨x₂, hx₂D, hx₂max⟩ := hD_comp.exists_isMaxOn hD_ne hb0_cont
  set M := |bCoeff g 0 x₂|
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  -- Choose Hopf barrier parameters lam > 0 and eps > 0
  set lam := (M + 1) / c₀
  have hlam_pos : 0 < lam := by positivity
  set eps := (1 / 2 : ℝ) * Real.exp (-lam)
  have heps_pos : 0 < eps := by positivity
  -- Perturbed function w(x) = divVol ρ X₀ x - eps * exp(lam * x 0)
  let h := divVol ρ X₀
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := divVol_X₀_contDiff hρ hρne
  let w : (Fin 2 → ℝ) → ℝ := fun x => h x - eps * expBarrier lam x
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := hh_cd.sub (contDiff_const.mul (expBarrier_contDiff lam))
  obtain ⟨xstar, hxstarD, hxstar_min⟩ := hD_comp.exists_isMinOn hD_ne hw_cd.continuous.continuousOn
  -- Show xstar is strictly inside the open unit disk
  have hw0 : w 0 < -2 := by
    have hh0 : h 0 = -2 := divVol_X₀_at_zero hρ hρne
    have hexp0 : expBarrier lam 0 = 1 := by simp [expBarrier]
    simp only [w, hh0, hexp0, mul_one]
    linarith
  have hxstar_lt : xstar 0 ^ 2 + xstar 1 ^ 2 < 1 := by
    by_contra hge
    have hcirc : xstar 0 ^ 2 + xstar 1 ^ 2 = 1 := le_antisymm hxstarD (not_lt.mp hge)
    have hh_circ : h xstar = 2 := divVol_X₀_on_circle hρ hρne hcirc
    have hx0_le : xstar 0 ≤ 1 := by nlinarith [sq_nonneg (xstar 1)]
    have hbar_le : eps * expBarrier lam xstar ≤ 1 / 2 := by
      have hexp_le : Real.exp (lam * xstar 0) ≤ Real.exp lam :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc eps * expBarrier lam xstar
          = (1 / 2 : ℝ) * Real.exp (-lam) * Real.exp (lam * xstar 0) := rfl
        _ ≤ (1 / 2 : ℝ) * Real.exp (-lam) * Real.exp lam := by
            gcongr
        _ = (1 / 2 : ℝ) * (Real.exp (-lam) * Real.exp lam) := by ring
        _ = 1 / 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hw_circ : 3 / 2 ≤ w xstar := by
      simp only [w, hh_circ]; linarith
    have hmin0 : w xstar ≤ w 0 := hxstar_min h0D
    linarith
  -- Interior minimum gives IsLocalMin w xstar
  have hloc : IsLocalMin w xstar := by
    have hopen : IsOpen {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1} :=
      isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
    have hmem : {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1} ∈ 𝓝 xstar :=
      hopen.mem_nhds hxstar_lt
    exact Filter.mem_of_superset hmem fun y hy =>
      hxstar_min (show y 0 ^ 2 + y 1 ^ 2 ≤ 1 from le_of_lt hy)
  -- First partials of w vanish at xstar
  have hgrad0 : partialDeriv 0 w xstar = 0 := by
    have := (localMin_grad_and_hessian hw_cd hloc ![1, 0]).1
    simpa using this
  have hgrad1 : partialDeriv 1 w xstar = 0 := by
    have := (localMin_grad_and_hessian hw_cd hloc ![0, 1]).1
    simpa using this
  -- Second-order condition implies Δ_g w(xstar) ≥ 0
  set a := metricInv g xstar 0 0
  set b := metricInv g xstar 0 1
  set c := metricInv g xstar 1 1
  have ha_pos : 0 < a := metricInv_00_pos hg xstar
  have hdet_pos : 0 < a * c - b ^ 2 := metricInv_det_pos hg xstar
  have hsym_inv : metricInv g xstar 1 0 = b := (metricInv_symm hg xstar).symm
  have hH1 := (localMin_grad_and_hessian hw_cd hloc ![a, b]).2
  have hH2 := (localMin_grad_and_hessian hw_cd hloc ![0, 1]).2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hH1 hH2
  have hlap_nonneg : 0 ≤ laplaceBeltrami g w xstar := by
    rw [laplaceBeltrami_expand hg hw_cd xstar]
    simp only [Fin.sum_univ_two, hgrad0, hgrad1, mul_zero, add_zero, hsym_inv]
    change 0 ≤ a * partialDeriv 0 (partialDeriv 0 w) xstar +
      b * partialDeriv 0 (partialDeriv 1 w) xstar +
      (b * partialDeriv 1 (partialDeriv 0 w) xstar +
        c * partialDeriv 1 (partialDeriv 1 w) xstar)
    have hcomb :
        a * (a * partialDeriv 0 (partialDeriv 0 w) xstar +
          b * partialDeriv 0 (partialDeriv 1 w) xstar +
          (b * partialDeriv 1 (partialDeriv 0 w) xstar +
            c * partialDeriv 1 (partialDeriv 1 w) xstar)) =
        (a ^ 2 * partialDeriv 0 (partialDeriv 0 w) xstar +
          a * b * (partialDeriv 0 (partialDeriv 1 w) xstar +
            partialDeriv 1 (partialDeriv 0 w) xstar) +
          b ^ 2 * partialDeriv 1 (partialDeriv 1 w) xstar) +
        (a * c - b ^ 2) * partialDeriv 1 (partialDeriv 1 w) xstar := by ring
    have hH2' : 0 ≤ partialDeriv 1 (partialDeriv 1 w) xstar := by linarith
    have hrhs : 0 ≤ a * (a * partialDeriv 0 (partialDeriv 0 w) xstar +
        b * partialDeriv 0 (partialDeriv 1 w) xstar +
        (b * partialDeriv 1 (partialDeriv 0 w) xstar +
          c * partialDeriv 1 (partialDeriv 1 w) xstar)) := by
      rw [hcomb]
      nlinarith
    nlinarith
  -- Compute Δ_g w(xstar) < 0 from Δ_g h = 0 and Hopf barrier
  have hlap_neg : laplaceBeltrami g w xstar < 0 := by
    rw [laplaceBeltrami_sub_const_mul hg hh_cd (expBarrier_contDiff lam) eps xstar,
      hharm xstar, zero_sub, laplaceBeltrami_expBarrier hg lam xstar]
    have ha_ge : c₀ ≤ a := hx₁min hxstarD
    have hb_le : |bCoeff g 0 xstar| ≤ M := hx₂max hxstarD
    have hb_ge : -M ≤ bCoeff g 0 xstar := neg_le_of_abs_le hb_le
    have hquad_pos : 0 < a * lam ^ 2 + bCoeff g 0 xstar * lam := by
      have h1 : c₀ * lam = M + 1 := by
        simp only [lam]; exact mul_div_cancel₀ (M + 1) hc₀_pos.ne'
      have h2 : c₀ * lam ^ 2 + (-M) * lam = lam := by
        calc c₀ * lam ^ 2 + (-M) * lam = (c₀ * lam - M) * lam := by ring
          _ = (M + 1 - M) * lam := by rw [h1]
          _ = lam := by ring
      nlinarith [sq_nonneg lam]
    have hexp_pos : 0 < expBarrier lam xstar := Real.exp_pos _
    have hprod_pos : 0 < eps * (expBarrier lam xstar * (a * lam ^ 2 + bCoeff g 0 xstar * lam)) :=
      mul_pos heps_pos (mul_pos hexp_pos hquad_pos)
    linarith
  linarith
