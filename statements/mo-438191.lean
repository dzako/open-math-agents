import Mathlib

/-!
Problem: mo-438191 — Approximation of viscosity subsolution
Source: https://mathoverflow.net/questions/438191
LeftToSolve: https://lefttosolve.com/p/mo-438191

Let $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) be a bounded open domain, $\alpha \in (0, 1]$,
and $A > 0$. Suppose $u : \Omega \to \mathbb{R}$ belongs to the Hölder space $C^{0,\alpha}(\Omega)$
and is a viscosity subsolution of $\Delta U = A$ in $\Omega$ (that is, $A$-strictly subharmonic in
the viscosity sense: whenever a $C^2$ function $\varphi$ on an open neighborhood $V \subseteq \Omega$
of $x_0 \in \Omega$ touches $u$ from above at $x_0$, one has $\Delta \varphi(x_0) \ge A$).

The question asks whether, for every $\varepsilon \in (0, 1)$, one can approximate $u$ in the
$C^{0,\alpha}(\Omega)$ norm by a classical subsolution $v \in C^2(\Omega)$ satisfying
$\Delta v \ge (1 - \varepsilon) A$ in $\Omega$ and $|u - v|_{C^{0,\alpha}(\Omega)} \le \varepsilon$,
where $|w|_{C^{0,\alpha}(\Omega)} = \sup_{x \in \Omega} |w(x)| +
\sup_{x \neq y \in \Omega} |w(x) - w(y)| / \|x - y\|^\alpha$ denotes the standard Hölder norm on
$C^{0,\alpha}(\Omega)$.
-/

namespace OMA.S_mo_438191

/-- `w` belongs to the Hölder space `C^{0,α}(Ω)` if it is bounded and uniformly `α`-Hölder
continuous on `Ω`. -/
def IsHolderOn {d : ℕ} (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧
    (∀ x ∈ Ω, |w x| ≤ M) ∧
    (∀ x ∈ Ω, ∀ y ∈ Ω, |w x - w y| ≤ C * ‖x - y‖ ^ α)

/-- The supremum norm `sup_{x ∈ Ω} |w(x)|` on `Ω`. -/
noncomputable def supNormOn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup ((fun x => |w x|) '' Ω)

/-- The `α`-Hölder seminorm `sup_{x ≠ y ∈ Ω} |w(x) - w(y)| / ‖x - y‖^α` on `Ω`. -/
noncomputable def holderSeminormOn {d : ℕ} (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup {q : ℝ | ∃ x ∈ Ω, ∃ y ∈ Ω, x ≠ y ∧ q = |w x - w y| / ‖x - y‖ ^ α}

/-- The standard `C^{0,α}(Ω)` norm `sup_{x ∈ Ω} |w(x)| + [w]_{C^{0,α}(Ω)}`. -/
noncomputable def holderNormOn {d : ℕ} (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  supNormOn Ω w + holderSeminormOn α Ω w

/-- The classical Euclidean Laplacian `Δv(x) = ∑ᵢ ∂²v/∂xᵢ²(x)`. -/
noncomputable def laplacian {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d,
    fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

/-- `u` is a viscosity subsolution of `ΔU = A` in `Ω` (`A`-strictly subharmonic in the viscosity
sense) if `u` is continuous on `Ω` and every `C²` test function `φ` touching `u` from above on an
open neighborhood `V ⊆ Ω` of `x₀ ∈ Ω` satisfies `Δφ(x₀) ≥ A`. -/
def IsViscositySubsolution {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (A : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContinuousOn u Ω ∧
    ∀ x₀ ∈ Ω, ∀ V : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen V → x₀ ∈ V → V ⊆ Ω →
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiffOn ℝ 2 φ V →
        φ x₀ = u x₀ →
        (∀ x ∈ V, u x ≤ φ x) →
        A ≤ laplacian φ x₀

/-- Can every `u ∈ C^{0,α}(Ω)` (`α ∈ (0, 1]`) on a bounded open domain `Ω ⊆ ℝ^d` that is a
viscosity subsolution of `ΔU = A` (`A > 0`) be approximated within `ε ∈ (0, 1)` in the
`C^{0,α}(Ω)` norm by a classical `C²(Ω)` function `v ∈ C^{0,α}(Ω)` satisfying
`Δv ≥ (1 - ε) A` in `Ω`? -/
theorem main :
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ (α : ℝ), 0 < α → α ≤ 1 →
    ∀ (A : ℝ), 0 < A →
    ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
      IsHolderOn α Ω u →
      IsViscositySubsolution Ω A u →
    ∀ (ε : ℝ), 0 < ε → ε < 1 →
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiffOn ℝ 2 v Ω ∧
      IsHolderOn α Ω v ∧
      (∀ x ∈ Ω, (1 - ε) * A ≤ laplacian v x) ∧
      holderNormOn α Ω (fun x => u x - v x) ≤ ε := by
  sorry

end OMA.S_mo_438191
