import Mathlib

/-!
# Density of squares of radial eigenfunctions

Source: https://mathoverflow.net/questions/299256
Credit: @dzako

The eigenfunctions of the Laplacian on the unit disc in polar coordinates have the form
$f(r, \theta) = R_{nk}(r) e^{ik\theta}$ ($k \in \mathbb{Z}$), with radial part
$R_{nk}(r) = J_k(\lambda_{nk} r)$, where $J_k$ is the Bessel function of the first kind of integer
order $k$ and $\lambda_{nk}$ satisfies either the Neumann boundary condition
$\left.\frac{d}{dr} J_k(\lambda r)\right|_{r=1} = 0$ or the Dirichlet boundary condition
$J_k(\lambda) = 0$.

The question asks, for a fixed $k \in \mathbb{Z}$, whether a continuous function
$g : [0, 1] \to \mathbb{R}$ satisfying $\int_0^1 J_k(\lambda_{nk} r)^2 g(r)\,dr = 0$ for all
eigenvalues $\lambda_{nk}$ must vanish identically (for Neumann boundary conditions, and also
for Dirichlet boundary conditions, with special attention to $k = 0$).

We resolve the question negatively for every $k \in \mathbb{Z}$ (including $k = 0$), for both
Neumann and Dirichlet boundary conditions: for every $k \in \mathbb{Z}$, there exists a continuous
function $g : [0, 1] \to \mathbb{R}$, not identically zero on $[0, 1]$, orthogonal to
$r \mapsto J_k(\lambda r)^2$ for every $\lambda \in \mathbb{R}$ satisfying the Neumann boundary
condition $\left.\frac{d}{dr} J_k(\lambda r)\right|_{r=1} = 0$, and likewise for every
$\lambda \in \mathbb{R}$ satisfying the Dirichlet boundary condition $J_k(\lambda) = 0$.
-/

namespace OMA.S_mo_299256

/-- The Bessel function of the first kind `J_k(x)` of nonnegative integer order `k : ℕ`,
defined by its everywhere-convergent power series. -/
noncomputable def besselJNat (k : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, (-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((m + k).factorial : ℝ)) * (x / 2) ^ (2 * m + k)

/-- The Bessel function of the first kind `J_k(x)` of integer order `k : ℤ`,
satisfying `J_{-k}(x) = (-1)^k J_k(x)`. -/
noncomputable def besselJ (k : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ k then besselJNat k.toNat x else (-1 : ℝ) ^ k.natAbs * besselJNat k.natAbs x

/-- For every integer order `k : ℤ` (including `k = 0`), the squares of the radial eigenfunctions
`r ↦ J_k(λ r)^2` fail to be dense in `C([0, 1])` under both Neumann and Dirichlet boundary
conditions: there exists a nonzero continuous function `g : [0, 1] → ℝ` orthogonal to
`r ↦ J_k(λ r)^2` for all Neumann eigenvalues `λ` (including `λ = 0`), and likewise for all
Dirichlet eigenvalues `λ`. -/
theorem main :
    ∀ k : ℤ,
      (∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) ∧ (∃ r ∈ Set.Icc (0 : ℝ) 1, g r ≠ 0) ∧
        ∀ lam : ℝ, deriv (fun r : ℝ => besselJ k (lam * r)) 1 = 0 →
          ∫ r in (0 : ℝ)..1, (besselJ k (lam * r)) ^ 2 * g r = 0) ∧
      (∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc 0 1) ∧ (∃ r ∈ Set.Icc (0 : ℝ) 1, g r ≠ 0) ∧
        ∀ lam : ℝ, besselJ k lam = 0 →
          ∫ r in (0 : ℝ)..1, (besselJ k (lam * r)) ^ 2 * g r = 0) := by
  sorry

end OMA.S_mo_299256
