import Mathlib

/-!
# A question for regularity of solutions to wave equation

Source: https://mathoverflow.net/questions/379187

Let `T > 0` and suppose `Ω ⊂ ℝⁿ` (`n ≥ 2`) is a bounded domain with smooth (`C^∞`) boundary and
outward unit normal vector field `ν` on `∂Ω`. Given boundary data `g ∈ L^∞(0, T; H¹(∂Ω))`,
consider the initial-boundary value problem for the wave equation:
* `∂_t² u - Δu = 0` on `(0, T) × Ω`,
* `u = g` on `(0, T) × ∂Ω`,
* `u(0, x) = ∂_t u(0, x) = 0` on `Ω`.

The question asks whether this problem always admits a unique solution
`u ∈ C¹(0, T; L²(Ω)) ∩ C(0, T; H¹(Ω))` satisfying `∂_ν u ∈ L^∞(0, T; H^{-1/2}(∂Ω))`.
-/

namespace OMA.S_mo_379187

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- `(n - 1)`-dimensional Hausdorff surface measure restricted to `∂Ω = frontier Ω`. -/
noncomputable def boundaryMeasure (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.hausdorffMeasure ((n - 1 : ℕ) : ℝ)).restrict (frontier Ω)

/-- Euclidean gradient `∇f(x) ∈ ℝⁿ` of a spatial function `f : ℝⁿ → ℝ`. -/
noncomputable def spatialGrad {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
    (fun i : Fin n => fderiv ℝ f x (EuclideanSpace.single i 1))

/-- Tangential gradient `∇_{∂Ω} ψ(p) = ∇ψ(p) - ⟨∇ψ(p), ν(p)⟩ ν(p)` along `∂Ω`. -/
noncomputable def tangentialGrad {n : ℕ}
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  spatialGrad ψ p - (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (spatialGrad ψ p) (ν p)) • ν p

/-- Classical time derivative `∂_t φ(t, x)` on `ℝ × ℝⁿ`. -/
noncomputable def timeDeriv {n : ℕ} (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun s : ℝ => φ (s, p.2)) p.1

/-- Spatial gradient `∇_x φ(t, x) ∈ ℝⁿ` of a spacetime function `φ : ℝ × ℝⁿ → ℝ`. -/
noncomputable def spacetimeSpatialGrad {n : ℕ} (φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  spatialGrad (fun x => φ (p.1, x)) p.2

/-- `Ω ⊂ ℝⁿ` is a bounded connected open domain with smooth (`C^∞`) boundary and outward unit
normal vector field `ν` on `∂Ω`. -/
def IsSmoothBoundedDomain {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
  ∀ p ∈ frontier Ω, ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧
    U ∩ Ω = {x ∈ U | ρ x < 0} ∧
    U ∩ frontier Ω = {x ∈ U | ρ x = 0} ∧
    spatialGrad ρ p ≠ 0 ∧
    ν p = (‖spatialGrad ρ p‖)⁻¹ • spatialGrad ρ p

/-- `(h, G)` belongs to `H¹(∂Ω)` on `∂Ω`: both `h` and its tangential weak gradient `G` lie in
`L²(∂Ω)` and are approximated in `L²(∂Ω)` by restrictions of smooth ambient functions and their
tangential gradients. -/
def IsBoundaryH1 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  let σ := boundaryMeasure n Ω
  MemLp h 2 σ ∧ MemLp G 2 σ ∧
  ∃ ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
    (∀ k : ℕ, ContDiff ℝ ∞ (ψ k)) ∧
    Tendsto (fun k : ℕ => ∫ p, (ψ k p - h p) ^ 2 ∂σ) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => ∫ p, ‖tangentialGrad ν (ψ k) p - G p‖ ^ 2 ∂σ) atTop (𝓝 0)

/-- `g ∈ L^∞(0, T; H¹(∂Ω))`: `g(t, ·)` lies in `H¹(∂Ω)` for a.e. `t ∈ (0, T)`, is weakly
measurable in `H¹(∂Ω)` on `(0, T)`, and has essentially bounded `H¹(∂Ω)` norm on `(0, T)`. -/
def IsLinftyBoundaryH1 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  let σ := boundaryMeasure n Ω
  ∃ (G : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (M : ℝ),
    0 ≤ M ∧
    (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ →
      Measurable (fun t : ℝ =>
        ∫ p, (g t p * ψ p +
          @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (G t p) (tangentialGrad ν ψ p)) ∂σ)) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      IsBoundaryH1 Ω ν (g t) (G t) ∧
      ∫ p, ((g t p) ^ 2 + ‖G t p‖ ^ 2) ∂σ ≤ M ^ 2)

/-- `(v, grad_v)` belongs to `H¹(Ω)` with weak spatial gradient `grad_v` on `Ω`. -/
def IsDomainH1 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemLp v 2 (volume.restrict Ω) ∧
  MemLp grad_v 2 (volume.restrict Ω) ∧
  ∀ (i : Fin n) (ψ : EuclideanSpace ℝ (Fin n) → ℝ),
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    ∫ x in Ω, v x * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
      - ∫ x in Ω, grad_v x i * ψ x

/-- `(v, grad_v) ∈ H¹(Ω)` has Sobolev trace `h` on `∂Ω` via smooth approximations in `H¹(Ω)`
whose restrictions to `∂Ω` converge to `h` in `L²(∂Ω)`. -/
def HasBoundaryTrace {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ ψ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
    (∀ k : ℕ, ContDiff ℝ ∞ (ψ k)) ∧
    Tendsto (fun k : ℕ =>
      ∫ x in Ω, ((ψ k x - v x) ^ 2 + ‖spatialGrad (ψ k) x - grad_v x‖ ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => ∫ p, (ψ k p - h p) ^ 2 ∂(boundaryMeasure n Ω)) atTop (𝓝 0)

/-- `u` (with time derivative `du_dt` and spatial gradient `grad_u`) belongs to
`C¹([0, T]; L²(Ω)) ∩ C([0, T]; H¹(Ω))` and solves the wave equation `∂_t² u - Δu = 0` on
`(0, T) × Ω` with boundary trace `u = g` on `(0, T) × ∂Ω` and homogeneous initial data
`u(0) = ∂_t u(0) = 0` on `Ω`. -/
def IsWaveIBVPSolution {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u du_dt : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t ∈ Set.Icc 0 T, IsDomainH1 Ω (u t) (grad_u t)) ∧
  (∀ t ∈ Set.Icc 0 T, MemLp (du_dt t) 2 (volume.restrict Ω)) ∧
  (∀ t₀ ∈ Set.Icc 0 T,
    Tendsto (fun t : ℝ =>
      ∫ x in Ω, ((u t x - u t₀ x) ^ 2 + ‖grad_u t x - grad_u t₀ x‖ ^ 2))
      (𝓝[Set.Icc 0 T] t₀) (𝓝 0)) ∧
  (∀ t₀ ∈ Set.Icc 0 T,
    Tendsto (fun t : ℝ => ∫ x in Ω, (du_dt t x - du_dt t₀ x) ^ 2)
      (𝓝[Set.Icc 0 T] t₀) (𝓝 0)) ∧
  (∀ t₀ ∈ Set.Icc 0 T,
    Tendsto (fun t : ℝ =>
      (t - t₀)⁻¹ ^ 2 * ∫ x in Ω, (u t x - u t₀ x - (t - t₀) * du_dt t₀ x) ^ 2)
      (𝓝[Set.Icc 0 T \ {t₀}] t₀) (𝓝 0)) ∧
  (∀ φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T ×ˢ Ω →
    ∫ t in Set.Ioo 0 T, ∫ x in Ω,
      (- du_dt t x * timeDeriv φ (t, x) +
        @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (grad_u t x) (spacetimeSpatialGrad φ (t, x))) = 0) ∧
  (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), HasBoundaryTrace Ω (u t) (grad_u t) (g t)) ∧
  (u 0 =ᵐ[volume.restrict Ω] 0) ∧
  (du_dt 0 =ᵐ[volume.restrict Ω] 0)

/-- Squared intrinsic Gagliardo–Slobodeckij `H^{1/2}(∂Ω)` norm of `ψ` on `∂Ω`. -/
noncomputable def boundaryHHalfSq {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  let σ := boundaryMeasure n Ω
  (∫ p, (ψ p) ^ 2 ∂σ) +
    ∫ p, (∫ q, (ψ p - ψ q) ^ 2 / ‖p - q‖ ^ n ∂σ) ∂σ

/-- The normal derivative `∂_ν u` belongs to `L^∞(0, T; H^{-1/2}(∂Ω))`, represented via Green's
identity against smooth spacetime test functions supported in `(0, T) × ℝⁿ`. -/
def HasLinftyHMinusHalfNormalDeriv {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (T : ℝ) (du_dt : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (grad_u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (Λ : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) (M : ℝ),
    0 ≤ M ∧
    (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ → Measurable (fun t : ℝ => Λ t ψ)) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (∀ (a b : ℝ) (ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ),
        ContDiff ℝ ∞ ψ₁ → ContDiff ℝ ∞ ψ₂ →
        Λ t (fun x => a * ψ₁ x + b * ψ₂ x) = a * Λ t ψ₁ + b * Λ t ψ₂) ∧
      (∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ψ →
        |Λ t ψ| ≤ M * Real.sqrt (boundaryHHalfSq Ω ψ))) ∧
    (∀ φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T ×ˢ Set.univ →
      ∫ t in Set.Ioo 0 T, ∫ x in Ω,
        (- du_dt t x * timeDeriv φ (t, x) +
          @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (grad_u t x) (spacetimeSpatialGrad φ (t, x))) =
        ∫ t in Set.Ioo 0 T, Λ t (fun x => φ (t, x)))

theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      IsSmoothBoundedDomain Ω ν →
    ∀ (T : ℝ), 0 < T →
    ∀ (g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ),
      IsLinftyBoundaryH1 Ω ν T g →
      ∃ (u du_dt : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
        (grad_u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        IsWaveIBVPSolution Ω T g u du_dt grad_u ∧
        (∀ (u' du_dt' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
          (grad_u' : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
          IsWaveIBVPSolution Ω T g u' du_dt' grad_u' →
          ∀ t ∈ Set.Icc 0 T, u' t =ᵐ[volume.restrict Ω] u t) ∧
        HasLinftyHMinusHalfNormalDeriv Ω T du_dt grad_u := by
  sorry

end OMA.S_mo_379187
