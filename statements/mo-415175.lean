import Mathlib

/-!
# Dependency of fundamental solution on coefficients of heat equation

Source: https://mathoverflow.net/questions/415175
Credit: @dzako

Let $b : \mathbb{R}_+ \to \mathbb{R}_+$ and $\sigma : \mathbb{R}_+ \times \mathbb{R} \to \mathbb{R}_+$
be Lipschitz and bounded, with $\sigma$ uniformly elliptic ($\inf_{(t,x)} \sigma(t, x) > 0$).
For each Hölder continuous $\alpha : \mathbb{R}_+ \to [0, 1]$, $s > 0$, and $y \in \mathbb{R}$,
let $g_\alpha(\cdot, \cdot, s, y)$ be the fundamental solution to
$$\partial_t g_\alpha(t, x, s, y)
  + \frac{\sigma(t, x)^2}{2 (1 + \alpha(t))^2} \partial_{xx}^2 g_\alpha(t, x, s, y)
  + b(t) \partial_x g_\alpha(t, x, s, y) = 0, \quad t \in [0, s),\; x \in \mathbb{R},$$
with terminal condition $g_\alpha(s, x, s, y) = \delta_y(x)$.

The question asks whether there exists a continuous function $\theta : \mathbb{R}_+ \to \mathbb{R}_+$
with $\theta(0) = 0$ such that for all Hölder continuous $\alpha, \beta : \mathbb{R}_+ \to [0, 1]$,
all $T > 0$, all $s \in (0, T]$, and all $x \in \mathbb{R}$,
$$\left|\int_0^\infty g_\alpha(0, x, s, y)\,dy - \int_0^\infty g_\beta(0, x, s, y)\,dy\right|
  \le \theta(T) \|\alpha - \beta\|_s$$
and
$$\int_0^s \left|\frac{d}{dt}\left(\int_0^\infty g_\alpha(t, 0, s, y)\,dy
  - \int_0^\infty g_\beta(t, 0, s, y)\,dy\right)\right|\,dt
  \le \theta(T) \|\alpha - \beta\|_s,$$
where $\|\alpha - \beta\|_s := \max_{0 \le u \le s} |\alpha(u) - \beta(u)|$.
-/

namespace OMA.S_mo_415175

open MeasureTheory Set Filter Topology

/-- Admissible drift coefficient `b : ℝ → ℝ` (nonnegative, bounded, and Lipschitz). -/
def IsAdmissibleDrift (b : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ b t) ∧
  (∃ M : ℝ, ∀ t : ℝ, b t ≤ M) ∧
  (∃ K : NNReal, LipschitzWith K b)

/-- Admissible uniformly elliptic diffusion coefficient `σ : ℝ × ℝ → ℝ`
(bounded above and below by positive constants, and Lipschitz). -/
def IsAdmissibleDiffusion (σ : ℝ × ℝ → ℝ) : Prop :=
  (∃ c M : ℝ, 0 < c ∧ ∀ p : ℝ × ℝ, c ≤ σ p ∧ σ p ≤ M) ∧
  (∃ K : NNReal, LipschitzWith K σ)

/-- Admissible Hölder continuous coefficient `α : ℝ → [0, 1]`. -/
def IsAdmissibleCoeff (α : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, α t ∈ Set.Icc (0 : ℝ) 1) ∧
  (∃ (r C : NNReal), 0 < r ∧ HolderWith C r α)

/-- Supremum norm `‖α - β‖_s = sup_{0 ≤ u ≤ s} |α(u) - β(u)|`. -/
noncomputable def supNorm (s : ℝ) (α β : ℝ → ℝ) : ℝ :=
  sSup ((fun u => |α u - β u|) '' Set.Icc (0 : ℝ) s)

/-- `g t x s y` is a fundamental solution of the backward parabolic PDE
`∂_t g + (σ(t, x)^2 / (2 (1 + α(t))^2)) ∂_{xx} g + b(t) ∂_x g = 0` on `[0, s) × ℝ`
with terminal condition `g(s, x, s, y) = δ_y(x)`. -/
def IsFundamentalSolution (b : ℝ → ℝ) (σ : ℝ × ℝ → ℝ) (α : ℝ → ℝ)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ s > 0, ∀ t ∈ Set.Ico (0 : ℝ) s, ∀ x y : ℝ, 0 < g t x s y) ∧
  (∀ s > 0, ∀ t ∈ Set.Ico (0 : ℝ) s, ∀ x : ℝ, ∫ y : ℝ, g t x s y = 1) ∧
  (∀ s > 0, ∀ t ∈ Set.Ico (0 : ℝ) s, ∀ y : ℝ,
    ContDiff ℝ 2 (fun ξ => g t ξ s y)) ∧
  (∀ s > 0, ∀ t ∈ Set.Ico (0 : ℝ) s, ∀ x y : ℝ,
    DifferentiableAt ℝ (fun τ => g τ x s y) t) ∧
  (∀ s > 0, ∀ t ∈ Set.Ico (0 : ℝ) s, ∀ x y : ℝ,
    deriv (fun τ => g τ x s y) t +
      (σ (t, x) ^ 2 / (2 * (1 + α t) ^ 2)) *
        deriv (fun ξ => deriv (fun ζ => g t ζ s y) ξ) x +
      b t * deriv (fun ξ => g t ξ s y) x = 0) ∧
  (∀ s > 0, ∀ x : ℝ, ∀ φ : ℝ → ℝ,
    Continuous φ → (∃ C : ℝ, ∀ z : ℝ, |φ z| ≤ C) →
    Tendsto (fun t => ∫ y : ℝ, g t x s y * φ y) (𝓝[<] s) (𝓝 (φ x))) ∧
  (∀ s > 0, ∀ y : ℝ, ∀ ψ : ℝ → ℝ,
    Continuous ψ → (∃ C : ℝ, ∀ z : ℝ, |ψ z| ≤ C) →
    Tendsto (fun t => ∫ x : ℝ, g t x s y * ψ x) (𝓝[<] s) (𝓝 (ψ y)))

theorem main :
    ∀ (b : ℝ → ℝ) (σ : ℝ × ℝ → ℝ),
      IsAdmissibleDrift b →
      IsAdmissibleDiffusion σ →
      ∀ (g : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ),
        (∀ α : ℝ → ℝ, IsAdmissibleCoeff α → IsFundamentalSolution b σ α (g α)) →
        ∃ θ : ℝ → ℝ,
          ContinuousOn θ (Set.Ici (0 : ℝ)) ∧
          (∀ T : ℝ, 0 ≤ T → 0 ≤ θ T) ∧
          θ 0 = 0 ∧
          ∀ (α β : ℝ → ℝ), IsAdmissibleCoeff α → IsAdmissibleCoeff β →
            ∀ (T : ℝ), 0 < T → ∀ (s : ℝ), 0 < s → s ≤ T →
              (∀ x : ℝ,
                |(∫ y in Set.Ioi (0 : ℝ), g α 0 x s y) -
                  (∫ y in Set.Ioi (0 : ℝ), g β 0 x s y)| ≤
                θ T * supNorm s α β) ∧
              (∫ t in Set.Ioo (0 : ℝ) s,
                |deriv (fun τ =>
                  (∫ y in Set.Ioi (0 : ℝ), g α τ 0 s y) -
                  (∫ y in Set.Ioi (0 : ℝ), g β τ 0 s y)) t| ≤
                θ T * supNorm s α β) := by
  sorry

end OMA.S_mo_415175
