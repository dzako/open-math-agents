import Mathlib

/-!
Problem: mo-201614 — Find $U \in H^1(\Omega \times (0,\infty))$ such that $\nabla E(u-\bar u)\nabla U \geq 0?$ (PDE harmonic extension)
Source: https://mathoverflow.net/questions/201614
LeftToSolve: https://lefttosolve.com/p/mo-201614

Let $\Omega \subset \mathbb{R}^{n+1}$ be a bounded smooth domain. Given $u_0 \in H^{1/2}(\Omega)$
with mean value $\bar u_0 = 0$, let $E u_0 = v \in H^1(\Omega \times (0, \infty))$ solve
$$
  \int_0^\infty \int_\Omega \nabla v \cdot \nabla \varphi \, dx \, dy = 0,
  \qquad v(x, 0) = u_0(x),
  \qquad \partial_\nu v|_{\partial\Omega \times [0, \infty)} = 0,
$$
where $\nabla$ is the gradient in both $x \in \Omega$ and $y \in (0, \infty)$.

Now let $u \in H^{1/2}(\Omega)$ with mean value $\bar u \neq 0$. The question asks whether there
exists $U \in H^1(\Omega \times (0, \infty))$ (with constant $C > 0$ depending only on $\Omega$)
such that $U(x, 0) = u(x)$ in the sense of trace,
$$
  \nabla E(u - \bar u) \cdot \nabla U \ge 0 \quad \text{pointwise a.e. on } \Omega \times (0, \infty),
$$
and $\|U\|_{L^2(\Omega \times (0, \infty))} \le C \|u\|_{L^2(\Omega)}$.

Modelling choices:
* Ambient Euclidean space $\mathbb{R}^{n+1}$ (`n : ℕ`) is `EuclideanSpace ℝ (Fin (n + 1))`.
* `IsBoundedSmoothDomain Ω` means `Ω` is a bounded connected open set whose boundary is locally
  the regular zero level set of a $C^\infty$ defining function (`fderiv ℝ ρ p ≠ 0`).
* `IsHHalf Ω u` is the intrinsic Gagliardo–Slobodeckij fractional Sobolev space $H^{1/2}(\Omega)$.
* `IsH1Cylinder Ω U gU gyU` and `HasBottomTrace Ω U gyU u` formalize membership of $U$ in
  $H^1(\Omega \times (0, \infty))$ with weak gradient $(gU, gyU)$ and trace $U(\cdot, 0) = u$ via
  integration by parts against test functions in $C_c^\infty(\Omega \times \mathbb{R})$.
* `IsNeumannHarmonicExtension Ω u₀ v gv gyv` formalizes the weak formulation of the mixed
  Dirichlet-bottom / homogeneous-Neumann-lateral harmonic extension on $\Omega \times (0, \infty)$.
-/

namespace OMA.S_mo_201614

open MeasureTheory
open scoped ContDiff

/-- Euclidean space `ℝ^{n+1}` of positive dimension `n + 1`. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- The open semi-infinite cylinder `Ω × (0, ∞)`. -/
def Cyl {n : ℕ} (Ω : Set (Space n)) : Set (Space n × ℝ) :=
  Ω ×ˢ Set.Ioi (0 : ℝ)

/-- A bounded smooth (`C^∞`) domain `Ω ⊆ ℝ^{n+1}`: open, connected (hence nonempty), bounded,
and locally near each boundary point given by `{ρ < 0}` for a smooth defining function `ρ` with
nonvanishing derivative. -/
def IsBoundedSmoothDomain {n : ℕ} (Ω : Set (Space n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
  ∀ p ∈ frontier Ω, ∃ (W : Set (Space n)) (ρ : Space n → ℝ),
    IsOpen W ∧ p ∈ W ∧ ContDiffOn ℝ ∞ ρ W ∧
    W ∩ Ω = {x ∈ W | ρ x < 0} ∧
    W ∩ frontier Ω = {x ∈ W | ρ x = 0} ∧
    fderiv ℝ ρ p ≠ 0

/-- Membership in the fractional Sobolev space `H^{1/2}(Ω)` via the `L²(Ω)` norm and the
Gagliardo–Slobodeckij seminorm on `Ω × Ω`. -/
def IsHHalf {n : ℕ} (Ω : Set (Space n)) (u : Space n → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧
  IntegrableOn
    (fun q : Space n × Space n => (u q.1 - u q.2) ^ 2 / ‖q.1 - q.2‖ ^ (n + 2))
    (Ω ×ˢ Ω) volume

/-- Mean value `ū = |Ω|⁻¹ ∫_Ω u(x) dx` of `u` on `Ω`. -/
noncomputable def meanValue {n : ℕ} (Ω : Set (Space n)) (u : Space n → ℝ) : ℝ :=
  (volume.real Ω)⁻¹ * ∫ x in Ω, u x

/-- Spatial gradient `∇_x φ` of `φ : ℝ^{n+1} × ℝ → ℝ` at `p`. -/
noncomputable def gradX {n : ℕ} (φ : Space n × ℝ → ℝ) (p : Space n × ℝ) : Space n :=
  WithLp.toLp 2 fun i : Fin (n + 1) => fderiv ℝ φ p (PiLp.single 2 i 1, 0)

/-- Vertical partial derivative `∂_y φ` of `φ : ℝ^{n+1} × ℝ → ℝ` at `p`. -/
noncomputable def derivY {n : ℕ} (φ : Space n × ℝ → ℝ) (p : Space n × ℝ) : ℝ :=
  fderiv ℝ φ p (0, 1)

/-- `U ∈ H¹(Ω × (0, ∞))` with weak spatial gradient `gU` and weak vertical derivative `gyU`. -/
def IsH1Cylinder {n : ℕ} (Ω : Set (Space n))
    (U : Space n × ℝ → ℝ) (gU : Space n × ℝ → Space n) (gyU : Space n × ℝ → ℝ) : Prop :=
  MemLp U 2 (volume.restrict (Cyl Ω)) ∧
  MemLp gU 2 (volume.restrict (Cyl Ω)) ∧
  MemLp gyU 2 (volume.restrict (Cyl Ω)) ∧
  (∀ (i : Fin (n + 1)) (φ : Space n × ℝ → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Cyl Ω →
    (∫ p in Cyl Ω, U p * fderiv ℝ φ p (PiLp.single 2 i 1, 0)) =
      -(∫ p in Cyl Ω, gU p i * φ p)) ∧
  (∀ (φ : Space n × ℝ → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Cyl Ω →
    (∫ p in Cyl Ω, U p * fderiv ℝ φ p (0, 1)) =
      -(∫ p in Cyl Ω, gyU p * φ p))

/-- Bottom trace relation `U(·, 0) = u` on `Ω × {0}` characterized by vertical integration by
parts against smooth compactly supported functions on `Ω × ℝ`. -/
def HasBottomTrace {n : ℕ} (Ω : Set (Space n))
    (U : Space n × ℝ → ℝ) (gyU : Space n × ℝ → ℝ) (u : Space n → ℝ) : Prop :=
  ∀ (φ : Space n × ℝ → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω ×ˢ Set.univ →
    (∫ p in Cyl Ω, (U p * fderiv ℝ φ p (0, 1) + gyU p * φ p)) =
      -(∫ x in Ω, u x * φ (x, 0))

/-- Weak formulation of the Neumann harmonic extension `v = E u₀ ∈ H¹(Ω × (0, ∞))`:
`∫_0^∞ ∫_Ω ∇v · ∇φ = 0` for all `φ ∈ C_c^∞(ℝ^{n+1} × (0, ∞))` (encoding both `Δ_{x,y} v = 0`
in `Ω × (0, ∞)` and `∂_ν v = 0` on `∂Ω × (0, ∞)`) together with `v(·, 0) = u₀`. -/
def IsNeumannHarmonicExtension {n : ℕ} (Ω : Set (Space n)) (u₀ : Space n → ℝ)
    (v : Space n × ℝ → ℝ) (gv : Space n × ℝ → Space n) (gyv : Space n × ℝ → ℝ) : Prop :=
  IsH1Cylinder Ω v gv gyv ∧
  HasBottomTrace Ω v gyv u₀ ∧
  ∀ (φ : Space n × ℝ → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ) →
    (∫ p in Cyl Ω, (inner ℝ (gv p) (gradX φ p) + gyv p * derivY φ p)) = 0

/-- For every bounded smooth domain `Ω ⊆ ℝ^{n+1}`, does there exist `C > 0` such that every
`u ∈ H^{1/2}(Ω)` with nonzero mean value `ū ≠ 0` admits an extension `U ∈ H¹(Ω × (0, ∞))` with
trace `U(·, 0) = u`, `∇E(u - ū) · ∇U ≥ 0` a.e., and `‖U‖_{L²(Ω × (0, ∞))} ≤ C ‖u‖_{L²(Ω)}`? -/
theorem main :
    ∀ (n : ℕ) (Ω : Set (Space n)),
      IsBoundedSmoothDomain Ω →
      ∃ C : ℝ, 0 < C ∧
        ∀ (u : Space n → ℝ),
          IsHHalf Ω u →
          meanValue Ω u ≠ 0 →
          ∀ (v : Space n × ℝ → ℝ) (gv : Space n × ℝ → Space n) (gyv : Space n × ℝ → ℝ),
            IsNeumannHarmonicExtension Ω (fun x => u x - meanValue Ω u) v gv gyv →
            ∃ (U : Space n × ℝ → ℝ) (gU : Space n × ℝ → Space n) (gyU : Space n × ℝ → ℝ),
              IsH1Cylinder Ω U gU gyU ∧
              HasBottomTrace Ω U gyU u ∧
              (∀ᵐ p ∂(volume.restrict (Cyl Ω)),
                0 ≤ inner ℝ (gv p) (gU p) + gyv p * gyU p) ∧
              Real.sqrt (∫ p in Cyl Ω, (U p) ^ 2) ≤
                C * Real.sqrt (∫ x in Ω, (u x) ^ 2) := by
  sorry

end OMA.S_mo_201614
