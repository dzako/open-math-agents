import Mathlib

/-!
Problem: mo-133655 — Regularity of solution of nonlinear equation
Source: https://mathoverflow.net/questions/133655
LeftToSolve: https://lefttosolve.com/p/mo-133655

Let $L$ be a linear elliptic operator of order $4$ with smooth and bounded coefficients on the open
unit ball $B_1 \subset \mathbb{R}^{2n}$, and let $N \in C^{0,\alpha}_{\mathrm{loc}}$ be a locally
$\alpha$-Hölder continuous nonlinearity acting on the $(2,3,4)$-jet
$(\nabla^2 u, \nabla^3 u, \nabla^4 u)$ (written schematically as $\mathbb{R}^3$ in the original
post for the three derivative arguments). Given $0 < \gamma < \alpha < 1$,
$f \in C^{0,\alpha}(B_1)$, and $u \in C^{4,\gamma}(B_1)$ satisfying
$$
  L u + N(\nabla^2 u, \nabla^3 u, \nabla^4 u) = f \quad \text{in } B_1
$$
and
$$
  \bigl\|N(\nabla^2 u, \nabla^3 u, \nabla^4 u)\bigr\|_{C^{0,\gamma}(B_1)}
    < \|L u\|_{C^{0,\gamma}(B_1)},
$$
does it follow that $u \in C^{4,\alpha}(B_{1/2})$?
-/

namespace OMA.S_mo_133655

open scoped BigOperators

/-- Partial derivative along coordinate `i` on `ℝ^d` (equipped with the Euclidean norm). -/
noncomputable def coordDeriv {d : ℕ} (i : Fin d)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun t : ℝ => v (x + (t - x i) • EuclideanSpace.single i (1 : ℝ))) (x i)

/-- Iterated coordinate partial derivative along a list of coordinate indices. -/
noncomputable def partDeriv {d : ℕ} :
    List (Fin d) → (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ
  | [], v => v
  | i :: rest, v => coordDeriv i (partDeriv rest v)

/-- The `k`-th order partial derivative tensor `α ↦ ∂_{α₀} ⋯ ∂_{α_{k-1}} u(x)` at `x`. -/
noncomputable def derivTensor {d : ℕ} (k : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (Fin k → Fin d) → ℝ :=
  fun α => partDeriv (List.ofFn α) u x

/-- Space of `(2, 3, 4)`-jets `(∇²u(x), ∇³u(x), ∇⁴u(x))` on `ℝ^d`. -/
abbrev Jet234 (d : ℕ) : Type :=
  ((Fin 2 → Fin d) → ℝ) × ((Fin 3 → Fin d) → ℝ) × ((Fin 4 → Fin d) → ℝ)

/-- The `(2, 3, 4)`-jet `(∇²u(x), ∇³u(x), ∇⁴u(x))` of `u` at `x`. -/
noncomputable def jet234 {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Jet234 d :=
  (derivTensor 2 u x, derivTensor 3 u x, derivTensor 4 u x)

/-- Membership `h ∈ C^{0,β}(U)`: `h` is bounded and uniformly `β`-Hölder continuous on `U`. -/
def IsHolderOn {d : ℕ} (β : ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ M H : ℝ, 0 ≤ M ∧ 0 ≤ H ∧
    (∀ x ∈ U, |h x| ≤ M) ∧
    (∀ x ∈ U, ∀ y ∈ U, |h x - h y| ≤ H * ‖x - y‖ ^ β)

/-- The `C^{0,β}(U)` norm `sup_{x ∈ U} |h(x)| + sup_{x ≠ y ∈ U} |h(x) - h(y)| / ‖x - y‖^β`,
realized equivalently as the infimum of `M + H` over valid supremum/Hölder bounds `(M, H)`. -/
noncomputable def holderNorm {d : ℕ} (β : ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∃ M H : ℝ, 0 ≤ M ∧ 0 ≤ H ∧ M + H ≤ C ∧
    (∀ x ∈ U, |h x| ≤ M) ∧
    (∀ x ∈ U, ∀ y ∈ U, |h x - h y| ≤ H * ‖x - y‖ ^ β)}

/-- Local `α`-Hölder continuity `N ∈ C^{0,α}_{loc}` on the `(2, 3, 4)`-jet space. -/
def IsLocHolderJet {d : ℕ} (α : ℝ) (N : Jet234 d → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ H : ℝ, 0 ≤ H ∧
    ∀ p ∈ Metric.closedBall (0 : Jet234 d) R,
    ∀ q ∈ Metric.closedBall (0 : Jet234 d) R,
      |N p - N q| ≤ H * ‖p - q‖ ^ α

/-- Membership `u ∈ C^{4,β}(U)`: `u` is `C^4` on `U` with bounded partial derivatives up to order
`4` and uniformly `β`-Hölder fourth-order partial derivatives on `U`. -/
def IsC4HolderOn {d : ℕ} (β : ℝ) (U : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ 4 u U ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ w : List (Fin d), w.length ≤ 4 → ∀ x ∈ U, |partDeriv w u x| ≤ M) ∧
  (∃ H : ℝ, 0 ≤ H ∧ ∀ (α : Fin 4 → Fin d),
    ∀ x ∈ U, ∀ y ∈ U, |derivTensor 4 u x α - derivTensor 4 u y α| ≤ H * ‖x - y‖ ^ β)

/-- A fourth-order linear partial differential operator on `ℝ^d`, written in coordinate
multi-index form `∑_{k=0}^4 ∑_{α : Fin k → Fin d} c_{k,α}(x) ∂_α u(x)`. -/
structure LinearDiffOp4 (d : ℕ) where
  coeff : (k : Fin 5) → (Fin k.val → Fin d) → EuclideanSpace ℝ (Fin d) → ℝ

/-- Action of a fourth-order linear differential operator `L` on a function `u` at `x`. -/
noncomputable def LinearDiffOp4.apply {d : ℕ} (L : LinearDiffOp4 d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin 5, ∑ α : Fin k.val → Fin d, L.coeff k α x * derivTensor k.val u x α

/-- `L` is a fourth-order uniformly elliptic linear operator with smooth and bounded coefficients
on `U`. -/
def IsSmoothBoundedElliptic4 {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (L : LinearDiffOp4 d) : Prop :=
  (∀ (k : Fin 5) (α : Fin k.val → Fin d), ContDiffOn ℝ ⊤ (L.coeff k α) U) ∧
  (∃ B : ℝ, 0 ≤ B ∧ ∀ (k : Fin 5) (α : Fin k.val → Fin d), ∀ x ∈ U, |L.coeff k α x| ≤ B) ∧
  (∃ θ : ℝ, 0 < θ ∧ ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin d),
    θ * ‖ξ‖ ^ 4 ≤
      ∑ α : Fin 4 → Fin d, L.coeff ⟨4, by decide⟩ α x * ∏ j : Fin 4, ξ (α j))

/-- Does `L u + N(∇²u, ∇³u, ∇⁴u) = f` in `B₁ ⊂ ℝ^{2n}` with `u ∈ C^{4,γ}(B₁)`,
`f ∈ C^{0,α}(B₁)`, `N ∈ C^{0,α}_{loc}`, `0 < γ < α < 1`, and
`‖N(∇²u, ∇³u, ∇⁴u)‖_{C^{0,γ}(B₁)} < ‖L u‖_{C^{0,γ}(B₁)}` imply `u ∈ C^{4,α}(B_{1/2})`? -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (γ α : ℝ), 0 < γ → γ < α → α < 1 →
    ∀ (L : LinearDiffOp4 (2 * n)),
      IsSmoothBoundedElliptic4 (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n))) 1) L →
    ∀ (N : Jet234 (2 * n) → ℝ), IsLocHolderJet α N →
    ∀ (f u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ),
      IsHolderOn α (Metric.ball 0 1) f →
      IsC4HolderOn γ (Metric.ball 0 1) u →
      IsHolderOn γ (Metric.ball 0 1) (fun x => N (jet234 u x)) →
      IsHolderOn γ (Metric.ball 0 1) (L.apply u) →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n))) 1,
        L.apply u x + N (jet234 u x) = f x) →
      holderNorm γ (Metric.ball 0 1) (fun x => N (jet234 u x)) <
        holderNorm γ (Metric.ball 0 1) (L.apply u) →
      IsC4HolderOn α (Metric.ball 0 (1 / 2)) u := by
  sorry

end OMA.S_mo_133655
