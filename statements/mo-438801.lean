import Mathlib

/-!
# Weighted Poincaré inequality for $p$-harmonic functions on the unit sphere

Source: https://mathoverflow.net/questions/438801
Credit: @dzako

Suppose $u$ is $p$-harmonic on $\mathbb{R}^n$, i.e., it solves
$-\operatorname{div}(|\nabla u|^{p-2} \nabla u) = 0$ where $1 < p < \infty$.
Is the weighted Poincaré inequality
$$\int_{S_1} (u - k)^2 |\nabla u|^{p-2}\,d\sigma \le C \int_{S_1} |u_T|^2 |\nabla u|^{p-2}\,d\sigma$$
true (for a constant $C$ depending only on $n$ and $p$, conjectured to satisfy $C \le \frac{1}{n-1}$),
where $S_1 \subset \mathbb{R}^n$ is the unit sphere, $k = \frac{1}{|S_1|} \int_{S_1} u\,d\sigma$ is the
average of $u$ on $S_1$, $d\sigma$ is the surface measure on $S_1$, and $u_T$ is the tangential
gradient of $u$ along $S_1$?

We formulate the statement for globally smooth ($C^\infty$) $p$-harmonic functions on $\mathbb{R}^n$
with nonvanishing gradient (so the weight $|\nabla u|^{p-2}$ is everywhere smooth and positive,
and the divergence equation holds classically pointwise everywhere).
-/

namespace OMA.S_mo_438801

open MeasureTheory
open scoped BigOperators

/-- The canonical surface measure on the unit sphere `S_1 ⊂ ℝⁿ`, given by `volume.toSphere`. -/
noncomputable def sphereMeasure (n : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- The unweighted spherical average `k = (1 / |S_1|) ∫_{S_1} u dσ` of `u` on the unit sphere. -/
noncomputable def sphereMean {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ((sphereMeasure n Set.univ).toReal)⁻¹ *
    ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u x.1 ∂(sphereMeasure n)

/-- The tangential gradient `u_T(x) = ∇u(x) - ⟨∇u(x), x⟩ x` of `u` along the unit sphere `S_1`. -/
noncomputable def tangentialGrad {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient u x - inner ℝ (gradient u x) x • x

/-- A globally smooth function `u : ℝⁿ → ℝ` with everywhere nonvanishing gradient is `p`-harmonic
if `-div (‖∇u‖^(p - 2) ∇u) = 0` holds pointwise everywhere on `ℝⁿ`. -/
def IsPHarmonic {n : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧
  (∀ x, gradient u x ≠ 0) ∧
  ∀ x, ∑ i : Fin n,
    fderiv ℝ (fun y => ‖gradient u y‖ ^ (p - 2) * gradient u y i) x
      (EuclideanSpace.single i (1 : ℝ)) = 0

/-- For every dimension `n ≥ 2` and every exponent `1 < p < ∞`, does there exist a constant
`C` (independent of `u`) such that every smooth nondegenerate `p`-harmonic function `u` on `ℝⁿ`
satisfies the weighted Poincaré inequality
`∫_{S_1} (u - k)^2 |∇u|^{p-2} dσ ≤ C ∫_{S_1} |u_T|^2 |∇u|^{p-2} dσ`? -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ (p : ℝ), 1 < p →
      ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        IsPHarmonic p u →
        ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (u x.1 - sphereMean u) ^ 2 * ‖gradient u x.1‖ ^ (p - 2) ∂(sphereMeasure n) ≤
        C * ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖tangentialGrad u x.1‖ ^ 2 * ‖gradient u x.1‖ ^ (p - 2) ∂(sphereMeasure n) := by
  sorry

end OMA.S_mo_438801
