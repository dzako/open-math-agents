import Mathlib

/-!
Problem: mo-203620 — Trapped Billiard trajectories on non-convex billiard tables
Source: https://mathoverflow.net/questions/203620
LeftToSolve: https://lefttosolve.com/p/mo-203620

The question (MathOverflow 203620, posed by Matthias Ludewig) considers a planar domain
`Ω ⊆ ℝ²` with smooth (`C^∞`) boundary and defines a billiard trajectory as a continuous curve
`c : I → closure Ω` on a real time interval `I ⊆ ℝ` such that:
1. `c(t) ∈ ∂Ω` only for a discrete set of times `t ∈ I`;
2. if `c(t) ∉ ∂Ω`, then `c|_{[t - ε, t + ε]}` is a straight line for some `ε > 0`;
3. if `c(t) ∈ ∂Ω`, then both one-sided derivatives `c'(t-)` and `c'(t+)` exist and satisfy the
   specular reflection law `c'(t+) = c'(t-) - 2 ⟨c'(t-), n⟩ n`, where `n` is the unit normal to
   `Ω` at `c(t)`.

Referring to B. Halpern (*Strange Billiard Tables*, Trans. Amer. Math. Soc. 232 (1977), 297–305),
who proved that smooth convex domains admit no finite-time bounce accumulation whereas `C²` convex
domains do, the author asks whether there exists a "stuck" billiard trajectory — one whose
boundary-hitting times `t_n` form a sequence accumulating at a finite limit `t₀` so that `c(t_n)`
converges to a boundary point `x ∈ ∂Ω` — on a domain `Ω ⊆ ℝ²` with smooth (`C^∞`) non-convex
boundary.

Conventions:
* `Plane = EuclideanSpace ℝ (Fin 2)` is the standard Euclidean plane `ℝ²`.
* A planar billiard table with smooth boundary (`IsSmoothDomain Ω`) is a nonempty, open, connected,
  bounded subset `Ω ⊆ ℝ²` admitting at every boundary point `p ∈ frontier Ω` a local `C^∞`
  defining function `Φ` on an open neighborhood `U ∋ p` with `fderiv ℝ Φ p ≠ 0`,
  `U ∩ Ω = {q ∈ U | Φ q < 0}`, and `U ∩ frontier Ω = {q ∈ U | Φ q = 0}`.
* A vector `n ∈ ℝ²` is a unit normal to `Ω` at `p ∈ frontier Ω` (`IsUnitNormal Ω p n`) if `‖n‖ = 1`
  and `n` is orthogonal to the velocity at `0` of every differentiable curve locally lying in
  `frontier Ω` and passing through `p` at time `0` (capturing both the exterior and interior unit
  normals, for which `v - 2 ⟨v, n⟩ n` is identical).
* Straight-line segments carry nonzero velocity (`v ≠ 0`), and boundary hits satisfy the
  non-grazing reflection condition `⟨c'(t-), n⟩ ≠ 0` so that the particle genuinely reflects off
  `∂Ω` (`c'(t+) ≠ c'(t-)`) rather than grazing a dimpled straight boundary tangentially without
  deflection.
-/

namespace OMA.S_mo_203620

open scoped ContDiff

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A bounded connected open domain `Ω ⊆ ℝ²` with `C^∞` smooth boundary, specified by local
regular `C^∞` defining functions around every boundary point. -/
def IsSmoothDomain (Ω : Set Plane) : Prop :=
  IsOpen Ω ∧
  Ω.Nonempty ∧
  IsConnected Ω ∧
  Bornology.IsBounded Ω ∧
  ∀ p ∈ frontier Ω, ∃ (U : Set Plane) (Φ : Plane → ℝ),
    IsOpen U ∧
    p ∈ U ∧
    ContDiff ℝ ∞ Φ ∧
    fderiv ℝ Φ p ≠ 0 ∧
    U ∩ Ω = {q ∈ U | Φ q < 0} ∧
    U ∩ frontier Ω = {q ∈ U | Φ q = 0}

/-- `n` is an (exterior or interior) unit normal vector to `Ω` at `p ∈ ∂Ω`: `‖n‖ = 1` and `n` is
orthogonal to every vector tangent to `∂Ω` at `p`. -/
def IsUnitNormal (Ω : Set Plane) (p n : Plane) : Prop :=
  p ∈ frontier Ω ∧
  ‖n‖ = 1 ∧
  ∀ (γ : ℝ → Plane) (w : Plane),
    γ 0 = p →
    (∀ᶠ s in nhds (0 : ℝ), γ s ∈ frontier Ω) →
    HasDerivAt γ w 0 →
    inner ℝ w n = 0

/-- A billiard trajectory `c : I → closure Ω` on a nonempty open time interval `I ⊆ ℝ`. -/
def IsBilliardTrajectory (Ω : Set Plane) (I : Set ℝ) (c : ℝ → Plane) : Prop :=
  IsOpen I ∧
  Set.OrdConnected I ∧
  I.Nonempty ∧
  ContinuousOn c I ∧
  (∀ t ∈ I, c t ∈ closure Ω) ∧
  DiscreteTopology ↥{t : ℝ | t ∈ I ∧ c t ∈ frontier Ω} ∧
  (∀ t ∈ I, c t ∉ frontier Ω →
    ∃ ε > 0, Set.Icc (t - ε) (t + ε) ⊆ I ∧
      ∃ p v : Plane, v ≠ 0 ∧
        ∀ s ∈ Set.Icc (t - ε) (t + ε), c s = p + s • v) ∧
  (∀ t ∈ I, c t ∈ frontier Ω →
    ∃ v_minus v_plus n : Plane,
      HasDerivWithinAt c v_minus (Set.Iio t) t ∧
      HasDerivWithinAt c v_plus (Set.Ioi t) t ∧
      IsUnitNormal Ω (c t) n ∧
      inner ℝ v_minus n ≠ 0 ∧
      v_plus = v_minus - (2 * inner ℝ v_minus n) • n)

/-- A billiard trajectory is "stuck" if it undergoes a strictly increasing sequence of boundary
reflections at times `t_n ∈ I` converging to a finite limit `t₀ ∈ ℝ`, with `c(t_n)` converging to
a point `x ∈ ∂Ω`. -/
def IsStuckBilliardTrajectory (Ω : Set Plane) (I : Set ℝ) (c : ℝ → Plane) : Prop :=
  IsBilliardTrajectory Ω I c ∧
  ∃ (tSeq : ℕ → ℝ) (t₀ : ℝ) (x : Plane),
    StrictMono tSeq ∧
    (∀ n : ℕ, tSeq n ∈ I ∧ c (tSeq n) ∈ frontier Ω) ∧
    Filter.Tendsto tSeq Filter.atTop (nhds t₀) ∧
    x ∈ frontier Ω ∧
    Filter.Tendsto (c ∘ tSeq) Filter.atTop (nhds x)

theorem main :
    ∃ (Ω : Set Plane) (I : Set ℝ) (c : ℝ → Plane),
      IsSmoothDomain Ω ∧
      ¬ Convex ℝ Ω ∧
      IsStuckBilliardTrajectory Ω I c := by
  sorry

end OMA.S_mo_203620
