import Mathlib

/-!
Problem: mo-176435 — Positively invariant set
Source: https://mathoverflow.net/questions/176435
LeftToSolve: https://lefttosolve.com/p/mo-176435

For `n ≥ 1` and nonnegative upper bounds `c_1, ..., c_n`, the post asks how to show that the
compact simplex-box intersection
  `S = { x_i ∈ [0, 1], y_i ∈ [0, c_i] (i = 1, ..., n) : ∑_{i=1}^n (x_i + y_i) = 1 }`
is positively invariant with respect to the coupled ODE system (`i = 1, ..., n`):
  `dx_i / dt = -∑_{j ≠ i} a_{ij} x_i + ∑_{j ≠ i} a_{ji} x_j + f_i(x_i, y_i)`,
  `dy_i / dt = -∑_{j ≠ i} b_{ij} y_i + ∑_{j ≠ i} b_{ji} y_j + g_i(x_i, y_i)`,
where `a_{ij} ≥ 0`, `b_{ij} ≥ 0`, and each `f_i, g_i : ℝ × ℝ → ℝ` is continuously differentiable
(`C¹`).

In the comments under the question, Robert Israel and the author identify the exact tangential and
boundary sign conditions needed on `S`:
1. Conservation of `∑_{i=1}^n (x_i + y_i) = 1`: since the linear exchange sums cancel across `i`,
   `∑_{i=1}^n (dx_i / dt + dy_i / dt) = ∑_{i=1}^n (f_i(x_i, y_i) + g_i(x_i, y_i)) = 0` on `S`
   (in particular satisfied whenever `f_i + g_i = 0`, as noted by the author).
2. Inward boundary conditions on each active coordinate face of `S`:
   * `x_i = 0 ⟹ dx_i / dt ≥ 0` and `x_i = 1 ⟹ dx_i / dt ≤ 0`,
   * `y_i = 0 ⟹ dy_i / dt ≥ 0` and `y_i = c_i ⟹ dy_i / dt ≤ 0`.

We formalize the complete Nagumo positive-invariance theorem for this system: `S` is positively
invariant if and only if these subtangential conditions hold at every point of `S`; moreover,
whenever `S` is positively invariant, global forward trajectories on `[0, ∞)` exist and remain in
`S` from every initial state `(x₀, y₀) ∈ S`.
-/

namespace OMA.S_mo_176435

open scoped ContDiff

/-- Membership of a state `(x, y)` in
`S = { x_i ∈ [0, 1], y_i ∈ [0, c_i] (i = 1, ..., n) : ∑_i (x_i + y_i) = 1 }`. -/
def InStateSet {n : ℕ} (c : Fin n → ℝ) (x y : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, (0 ≤ x i ∧ x i ≤ 1) ∧ (0 ≤ y i ∧ y i ≤ c i)) ∧
  ∑ i : Fin n, (x i + y i) = 1

/-- Right-hand side of `dx_i / dt`:
`-∑_{j ≠ i} a_{ij} x_i + ∑_{j ≠ i} a_{ji} x_j + f_i(x_i, y_i)`. -/
def xRHS {n : ℕ} (a : Fin n → Fin n → ℝ) (f : Fin n → ℝ × ℝ → ℝ)
    (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(∑ j ∈ Finset.univ.erase i, a i j * x i) +
    (∑ j ∈ Finset.univ.erase i, a j i * x j) +
    f i (x i, y i)

/-- Right-hand side of `dy_i / dt`:
`-∑_{j ≠ i} b_{ij} y_i + ∑_{j ≠ i} b_{ji} y_j + g_i(x_i, y_i)`. -/
def yRHS {n : ℕ} (b : Fin n → Fin n → ℝ) (g : Fin n → ℝ × ℝ → ℝ)
    (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(∑ j ∈ Finset.univ.erase i, b i j * y i) +
    (∑ j ∈ Finset.univ.erase i, b j i * y j) +
    g i (x i, y i)

/-- `(x, y)` is a classical solution of the coupled ODE system on a time set `I ⊆ ℝ`. -/
def IsSolutionOn {n : ℕ} (a b : Fin n → Fin n → ℝ) (f g : Fin n → ℝ × ℝ → ℝ)
    (I : Set ℝ) (x y : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ I, ∀ i : Fin n,
    HasDerivWithinAt (fun s : ℝ => x s i) (xRHS a f (x t) (y t) i) I t ∧
    HasDerivWithinAt (fun s : ℝ => y s i) (yRHS b g (x t) (y t) i) I t

/-- Positive invariance of `S` under the ODE system on forward time intervals `[0, T]`. -/
def IsPositivelyInvariant {n : ℕ} (c : Fin n → ℝ) (a b : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ × ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T →
    ∀ x y : ℝ → Fin n → ℝ,
      IsSolutionOn a b f g (Set.Icc 0 T) x y →
      InStateSet c (x 0) (y 0) →
      ∀ t ∈ Set.Icc 0 T, InStateSet c (x t) (y t)

/-- Existence of global forward classical solutions on `[0, ∞)` remaining in `S` from every initial
state `(x₀, y₀) ∈ S`. -/
def HasGlobalForwardSolutions {n : ℕ} (c : Fin n → ℝ) (a b : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ × ℝ → ℝ) : Prop :=
  ∀ x₀ y₀ : Fin n → ℝ,
    InStateSet c x₀ y₀ →
    ∃ x y : ℝ → Fin n → ℝ,
      x 0 = x₀ ∧ y 0 = y₀ ∧
      IsSolutionOn a b f g (Set.Ici 0) x y ∧
      ∀ t ∈ Set.Ici 0, InStateSet c (x t) (y t)

/-- Subtangential (Nagumo) conditions on `S`: total-sum conservation and inward vector-field signs
on each active coordinate boundary of `S`. -/
def IsSubtangential {n : ℕ} (c : Fin n → ℝ) (a b : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : Fin n → ℝ,
    InStateSet c x y →
    (∑ i : Fin n, (f i (x i, y i) + g i (x i, y i)) = 0) ∧
    (∀ i : Fin n,
      (x i = 0 → 0 ≤ xRHS a f x y i) ∧
      (x i = 1 → xRHS a f x y i ≤ 0) ∧
      (y i = 0 → 0 ≤ yRHS b g x y i) ∧
      (y i = c i → yRHS b g x y i ≤ 0))

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (c : Fin n → ℝ), (∀ i, 0 ≤ c i) →
    ∀ (a b : Fin n → Fin n → ℝ), (∀ i j, 0 ≤ a i j) → (∀ i j, 0 ≤ b i j) →
    ∀ (f g : Fin n → ℝ × ℝ → ℝ),
      (∀ i, ContDiff ℝ 1 (f i)) → (∀ i, ContDiff ℝ 1 (g i)) →
      ((IsPositivelyInvariant c a b f g ↔ IsSubtangential c a b f g) ∧
       (IsPositivelyInvariant c a b f g → HasGlobalForwardSolutions c a b f g)) := by
  sorry

end OMA.S_mo_176435
