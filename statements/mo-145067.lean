import Mathlib

/-!
Problem: mo-145067 — localization of the $L^p$ variation for heat equation
Source: https://mathoverflow.net/questions/145067
LeftToSolve: https://lefttosolve.com/p/mo-145067

Let $E \subset \mathbb{R}^d$ ($d \ge 1$) be a closed set with positive finite Lebesgue measure
$0 < |E| < \infty$, and let $0 \le u_0 \in L^1(\mathbb{R}^d) \cap L^p(\mathbb{R}^d)$ for some
$p > 1$ have support $\operatorname{supp}(u_0) = E$. Let
$$
  \Gamma_t(z) = \frac{1}{(4\pi t)^{d/2}} e^{-|z|^2 / (4t)}
$$
be the standard Euclidean heat kernel and $u(t, x) = [\Gamma_t * u_0](x)$ be the corresponding
solution of the heat equation $\partial_t u = \Delta u$ on $\mathbb{R}^d$ with initial datum $u_0$.

The question asks whether the $L^p$ variation at $t = 0$ is concentrated on the initial support
$E = \operatorname{supp}(u_0)$ in the sense that
$$
  \lim_{t \downarrow 0} \frac{\|u(t)\|_{L^p(E^c)}}{t}
    = \lim_{t \downarrow 0} \frac{1}{t} \left(\int_{E^c} u(t, x)^p \, dx\right)^{1/p} = 0,
$$
where $E^c = \mathbb{R}^d \setminus E$.

Modelling choices:
* Ambient space $\mathbb{R}^d$ is `EuclideanSpace ℝ (Fin d)` equipped with standard Lebesgue
  measure `volume` and Euclidean norm.
* For $u_0 \in L^1(\mathbb{R}^d) \cap L^p(\mathbb{R}^d)$, $\operatorname{supp}(u_0)$ is the
  essential (distributional) support `essSupport u₀`, i.e. the complement of the union of all open
  sets on which $u_0$ vanishes almost everywhere.
-/

namespace OMA.S_mo_145067

open MeasureTheory Set Filter

/-- Euclidean space `ℝᵈ`. -/
abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Essential (distributional) support of a function `f : ℝᵈ → ℝ`: the complement of the union of
all open sets on which `f` vanishes almost everywhere with respect to Lebesgue measure. -/
def essSupport {d : ℕ} (f : Euclidean d → ℝ) : Set (Euclidean d) :=
  {x | ∀ U : Set (Euclidean d), IsOpen U → x ∈ U →
    ¬ (∀ᵐ y ∂(volume.restrict U), f y = 0)}

/-- The Euclidean heat kernel `Γ_t(z) = (4πt)^{-d/2} exp(-‖z‖² / (4t))` on `ℝᵈ`. -/
noncomputable def heatKernel (d : ℕ) (t : ℝ) (z : Euclidean d) : ℝ :=
  1 / (4 * Real.pi * t) ^ ((d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * t))

/-- Convolution `u(t, x) = [Γ_t * u₀](x) = ∫_{ℝᵈ} Γ_t(x - y) u₀(y) dy` giving the heat-equation
evolution of initial datum `u₀`. -/
noncomputable def heatSolution {d : ℕ} (u₀ : Euclidean d → ℝ) (t : ℝ) (x : Euclidean d) : ℝ :=
  ∫ y : Euclidean d, heatKernel d t (x - y) * u₀ y

/-- Does every closed set `E ⊆ ℝᵈ` (`d ≥ 1`) of positive finite Lebesgue measure and every
nonnegative `u₀ ∈ L¹(ℝᵈ) ∩ Lᵖ(ℝᵈ)` (`p > 1`) with essential support `E` satisfy
`lim_{t ↓ 0} t⁻¹ (∫_{Eᶜ} u(t, x)ᵖ dx)^{1/p} = 0`? -/
theorem main :
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (E : Set (Euclidean d)),
      IsClosed E →
      0 < volume E →
      volume E < ⊤ →
    ∀ (p : ℝ), 1 < p →
    ∀ (u₀ : Euclidean d → ℝ),
      (∀ x, 0 ≤ u₀ x) →
      Integrable u₀ volume →
      MemLp u₀ (ENNReal.ofReal p) volume →
      essSupport u₀ = E →
      Tendsto
        (fun t : ℝ => ((∫ x in Eᶜ, (heatSolution u₀ t x) ^ p) ^ (1 / p)) / t)
        (nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)))
        (nhds (0 : ℝ)) := by
  sorry

end OMA.S_mo_145067
