import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Support

/-!
Problem: mo-382589 — Partial hypoellipticity
Source: https://mathoverflow.net/questions/382589
LeftToSolve: https://lefttosolve.com/p/mo-382589

Let `Ω ⊂ ℝⁿ` be a bounded smooth domain, `T > 0`, `M = (0, T) × Ω`, and
`Γ = (0, T) × ∂Ω`. Suppose that `u ∈ L²(M)` satisfies the wave equation
`□u = ∂_t² u - Δ_x u = 0` on `M` in the distributional sense.

Question: Is the trace of `u` on `Γ` well defined as an element of `L²(Γ)`?
Similarly, are the initial traces `u|_{t=0}` and `∂_t u|_{t=0}` well defined
as elements of `L²(Ω)` and `H⁻¹(Ω)` respectively?

We formalize `ℝⁿ` as `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`
and `(n - 1)`-dimensional Hausdorff surface measure `μH[n - 1]` on `∂Ω = frontier Ω`,
and express the weak/Green boundary and initial traces on `Γ` and `{t = 0} × Ω`
via Green's second identity for the formally self-adjoint wave operator
`□φ = ∂_t² φ - Δ_x φ`.
-/

namespace OMA.S_mo_382589

open MeasureTheory
open scoped ContDiff

/-- Open spacetime cylinder `M = (0, T) × Ω ⊂ ℝ × ℝⁿ`. -/
def cylinder (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  Set.Ioo 0 T ×ˢ Ω

/-- Lateral boundary `Γ = (0, T) × ∂Ω ⊂ ℝ × ℝⁿ`. -/
def lateralBoundary (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  Set.Ioo 0 T ×ˢ frontier Ω

/-- Product surface measure `dt ⊗ dσ` on `Γ = (0, T) × ∂Ω`, where `σ` is the
`(n - 1)`-dimensional Hausdorff measure restricted to `∂Ω = frontier Ω`. -/
noncomputable def lateralMeasure (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Set.Ioo 0 T)).prod
    ((Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)).restrict (frontier Ω))

/-- Classical time derivative `∂_t φ(t, x)` on `ℝ × ℝⁿ`. -/
noncomputable def timeDeriv {n : ℕ} (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun s : ℝ => φ (s, p.2)) p.1

/-- Classical `i`-th spatial partial derivative `∂_{x_i} φ(t, x)` on `ℝ × ℝⁿ`. -/
noncomputable def spacePartial {n : ℕ} (i : Fin n) (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => φ (p.1, x)) p.2 (EuclideanSpace.single i 1)

/-- Euclidean gradient `∇f(x) ∈ ℝⁿ` of a spatial function `f : ℝⁿ → ℝ`. -/
noncomputable def spatialGrad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    (fun i : Fin n => fderiv ℝ f x (EuclideanSpace.single i 1))

/-- Spatial gradient `∇_x φ(t, x) ∈ ℝⁿ` of a spacetime function `φ : ℝ × ℝⁿ → ℝ`. -/
noncomputable def spacetimeSpatialGrad {n : ℕ} (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  spatialGrad (fun x => φ (p.1, x)) p.2

/-- Wave (d'Alembertian) operator `□φ = ∂_t² φ - Δ_x φ` on `ℝ × ℝⁿ`. -/
noncomputable def waveOp {n : ℕ} (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  timeDeriv (timeDeriv φ) p - ∑ i : Fin n, spacePartial i (spacePartial i φ) p

/-- `Ω ⊂ ℝⁿ` is a bounded connected open domain with smooth (`C^∞`) boundary and
outward unit normal field `ν` on `∂Ω`. -/
def IsSmoothBoundedDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
  ∀ p ∈ frontier Ω, ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧
    U ∩ Ω = {x ∈ U | ρ x < 0} ∧
    U ∩ frontier Ω = {x ∈ U | ρ x = 0} ∧
    spatialGrad ρ p ≠ 0 ∧
    ν p = (‖spatialGrad ρ p‖)⁻¹ • spatialGrad ρ p

/-- Smooth test function compactly supported inside `M = (0, T) × Ω`. -/
def IsInteriorTestFun {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ cylinder n Ω T

/-- `u ∈ L²(M)` satisfies `□u = 0` on `M = (0, T) × Ω` in the distributional sense. -/
def IsDistributionalWaveSolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (cylinder n Ω T)) ∧
  ∀ φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ, IsInteriorTestFun Ω T φ →
    ∫ p in cylinder n Ω T, u p * waveOp φ p = 0

/-- `u` admits a well-defined lateral trace `g = u|_Γ ∈ L²(Γ)` via Green's second identity
against smooth test functions vanishing near `t = 0`, `t = T`, and on `Γ`. -/
def HasLateralL2Trace {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ g : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
    MemLp g 2 (lateralMeasure n Ω T) ∧
    ∀ φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo 0 T ×ˢ Set.univ →
      (∀ p ∈ lateralBoundary n Ω T, φ p = 0) →
      ∫ p in cylinder n Ω T, u p * waveOp φ p =
        - ∫ p, g p * @inner ℝ (EuclideanSpace ℝ (Fin n)) _
            (spacetimeSpatialGrad φ p) (ν p.2) ∂(lateralMeasure n Ω T)

/-- `u` admits a well-defined initial trace `u₀ = u|_{t=0} ∈ L²(Ω)` via Green's second
identity against smooth test functions supported in `(-∞, T) × Ω` with `φ(0, ·) = 0`. -/
def HasInitialL2Trace {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
    MemLp u₀ 2 (volume.restrict Ω) ∧
    ∀ φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Iio T ×ˢ Ω →
      (∀ x ∈ Ω, φ (0, x) = 0) →
      ∫ p in cylinder n Ω T, u p * waveOp φ p =
        - ∫ x in Ω, u₀ x * timeDeriv φ (0, x)

/-- `u` admits a well-defined initial velocity trace `u₁ = ∂_t u|_{t=0} ∈ H⁻¹(Ω)` via Green's
second identity against smooth test functions supported in `(-∞, T) × Ω` with `∂_t φ(0, ·) = 0`. -/
def HasInitialHMinus1DerivTrace {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (u₁ : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) (C : ℝ),
    0 ≤ C ∧
    (∀ φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Iio T ×ˢ Ω →
      (∀ x ∈ Ω, timeDeriv φ (0, x) = 0) →
      ∫ p in cylinder n Ω T, u p * waveOp φ p = u₁ (fun x => φ (0, x))) ∧
    (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      |u₁ ψ| ≤ C * Real.sqrt (∫ x in Ω, ((ψ x) ^ 2 + ‖spatialGrad ψ x‖ ^ 2)))

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsSmoothBoundedDomain Ω ν →
    ∀ (T : ℝ), 0 < T →
    ∀ (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ),
      IsDistributionalWaveSolution Ω T u →
      HasLateralL2Trace Ω ν T u ∧
        HasInitialL2Trace Ω T u ∧
        HasInitialHMinus1DerivTrace Ω T u := by
  sorry

end OMA.S_mo_382589
