import Mathlib

/-!
Problem: mo-73437 — decay for spatially discrete parabolic equations with non-constant non-self-adjoint right hand side
Source: https://mathoverflow.net/questions/73437
LeftToSolve: https://lefttosolve.com/p/mo-73437

Consider the uniformly parabolic lattice differential equation on `ℤ²`:
  `u̇_{n,m} = α_{n,m} (u_{n+1,m} - u_{n,m}) + β_{n,m} (u_{n-1,m} - u_{n,m})`
           `+ γ_{n,m} (u_{n,m+1} - u_{n,m}) + δ_{n,m} (u_{n,m-1} - u_{n,m})`,   (1)
where the coefficients `α, β, γ, δ` are bounded uniformly in `(n, m) ∈ ℤ²` both above and below by
positive constants `0 < c ≤ C`, so that (1) enjoys a maximum principle on bounded solutions.

In the constant-coefficient case (via the Fourier transform) and in the self-adjoint case (via an
energy estimate and the Nash inequality), bounded global solutions with summable (`ℓ¹(ℤ²)`) initial
data decay to zero as `t → ∞` (in `ℓ²(ℤ²)` and hence uniformly in `ℓ^∞(ℤ²)`). In the general
non-constant, non-self-adjoint case, the `ℓ¹` norm need not be preserved and the `ℓ²` norm need not
be non-increasing.

The post asks about the qualitative asymptotic behavior of solutions to (1), and in particular
whether solutions with initial data in `ℓ¹(ℤ²)` necessarily approach zero as `t → ∞` (note that the
companion question for `ℓ^∞(ℤ²)` initial data approaching a constant already fails for oscillating
bounded data under the constant-coefficient discrete heat equation `α = β = γ = δ = 1`). Here we
formalize the core `ℓ¹` decay question from the title using uniform (`ℓ^∞(ℤ²)`) convergence to zero,
the weakest `ℓ^p(ℤ²)` norm (`1 ≤ p ≤ ∞`) on the discrete lattice `ℤ²`.
-/

namespace OMA.S_mo_73437

/-- The coefficients `α, β, γ, δ : ℤ → ℤ → ℝ` are uniformly bounded above and below by positive
constants `0 < c ≤ C` across `(n, m) ∈ ℤ²`. -/
def IsUniformlyParabolic (α β γ δ : ℤ → ℤ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    ∀ n m : ℤ,
      (c ≤ α n m ∧ α n m ≤ C) ∧
      (c ≤ β n m ∧ β n m ≤ C) ∧
      (c ≤ γ n m ∧ γ n m ≤ C) ∧
      (c ≤ δ n m ∧ δ n m ≤ C)

/-- Spatial right-hand side of the lattice parabolic equation (1) at `(n, m) ∈ ℤ²`. -/
def latticeRHS (α β γ δ : ℤ → ℤ → ℝ) (v : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  α n m * (v (n + 1) m - v n m) +
  β n m * (v (n - 1) m - v n m) +
  γ n m * (v n (m + 1) - v n m) +
  δ n m * (v n (m - 1) - v n m)

/-- Membership of a lattice profile `v : ℤ → ℤ → ℝ` in `ℓ¹(ℤ²)`. -/
def InL1 (v : ℤ → ℤ → ℝ) : Prop :=
  Summable (fun p : ℤ × ℤ => |v p.1 p.2|)

/-- `u : ℝ → ℤ → ℤ → ℝ` is a uniformly bounded classical solution of (1) on `[0, ∞) × ℤ²`. -/
def IsBoundedSolution (α β γ δ : ℤ → ℤ → ℝ) (u : ℝ → ℤ → ℤ → ℝ) : Prop :=
  (∀ n m : ℤ, ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (fun s : ℝ => u s n m) (latticeRHS α β γ δ (u t) n m) (Set.Ici 0) t) ∧
  (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ n m : ℤ, |u t n m| ≤ M)

/-- `u(t)` approaches zero uniformly on `ℤ²` (i.e. in `ℓ^∞(ℤ²)`) as `t → ∞`. -/
def ApproachesZero (u : ℝ → ℤ → ℤ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ n m : ℤ, |u t n m| < ε

theorem main :
    ∀ (α β γ δ : ℤ → ℤ → ℝ),
      IsUniformlyParabolic α β γ δ →
      ∀ (u : ℝ → ℤ → ℤ → ℝ),
        IsBoundedSolution α β γ δ u →
        InL1 (u 0) →
        ApproachesZero u := by
  sorry

end OMA.S_mo_73437
