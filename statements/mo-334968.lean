import Mathlib

/-!
# Anosov flows on non-compact manifold

Source: https://mathoverflow.net/questions/334968
Credit: @dzako

Given a non-compact smooth manifold $M$ (of dimension $n \ge 3$) and a smooth proper flow
$\Phi_t : M \to M$ (i.e., a proper smooth $\mathbb{R}$-action with non-vanishing generator),
can we always equip $M$ with a Riemannian metric $g$ such that $\Phi_t$ is an Anosov flow
with respect to $g$?
-/

namespace OMA.S_mo_334968

open scoped Manifold
open Filter Topology

/-- A smooth non-singular proper flow (`ℝ`-action) on a smooth `n`-manifold `M`. -/
def IsProperSmoothFlow {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ⊤ M]
    (Φ : ℝ → M → M) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ⊤ (fun p : ℝ × M => Φ p.1 p.2) ∧
  (∀ x : M, Φ 0 x = x) ∧
  (∀ s t : ℝ, ∀ x : M, Φ (s + t) x = Φ s (Φ t x)) ∧
  IsProperMap (fun p : ℝ × M => (Φ p.1 p.2, p.2)) ∧
  (∀ x : M,
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun t => Φ t x) 0 1 ≠ 0)

/-- A continuous Riemannian metric on `M`: a symmetric positive-definite bilinear form on each
tangent space whose associated quadratic form is continuous on the tangent bundle. -/
def IsRiemannianMetric {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ⊤ M]
    (g : ∀ x : M,
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ) : Prop :=
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x v, v ≠ 0 → 0 < g x v v) ∧
  Continuous (fun p : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M => g p.1 p.2 p.2)

/-- `Φ` is an Anosov flow with respect to the Riemannian metric `g`: there exists a continuous
`dΦ_t`-invariant splitting `TM = E⁰ ⊕ Eˢ ⊕ Eᵘ` (encoded via its continuous bundle projections
`P0, Ps, Pu`) with `E⁰ = ℝ · X`, nontrivial stable and unstable subbundles `Eˢ, Eᵘ`, and uniform
exponential contraction on `Eˢ` and expansion on `Eᵘ` measured by `g`. -/
def IsAnosovFlowWithMetric {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ⊤ M]
    (Φ : ℝ → M → M)
    (g : ∀ x : M,
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ) : Prop :=
  ∃ (P0 Ps Pu : ∀ x : M,
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x),
    Continuous (fun p : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M =>
      (⟨p.1, P0 p.1 p.2⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)) ∧
    Continuous (fun p : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M =>
      (⟨p.1, Ps p.1 p.2⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)) ∧
    Continuous (fun p : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M =>
      (⟨p.1, Pu p.1 p.2⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)) ∧
    (∀ x v, P0 x v + Ps x v + Pu x v = v) ∧
    (∀ x v, P0 x (P0 x v) = P0 x v ∧ Ps x (Ps x v) = Ps x v ∧ Pu x (Pu x v) = Pu x v) ∧
    (∀ x v, P0 x (Ps x v) = 0 ∧ P0 x (Pu x v) = 0 ∧
      Ps x (P0 x v) = 0 ∧ Ps x (Pu x v) = 0 ∧
      Pu x (P0 x v) = 0 ∧ Pu x (Ps x v) = 0) ∧
    (∀ x, LinearMap.range (P0 x).toLinearMap =
      Submodule.span ℝ {mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun t => Φ t x) 0 1}) ∧
    (∀ x, ∃ v, Ps x v ≠ 0) ∧
    (∀ x, ∃ v, Pu x v ≠ 0) ∧
    (∀ t x v,
      Ps (Φ t x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ t) x v) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ t) x (Ps x v)) ∧
    (∀ t x v,
      Pu (Φ t x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ t) x v) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ t) x (Pu x v)) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ lam : ℝ, 0 < lam ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x v,
        (Ps x v = v →
          Real.sqrt (g (Φ t x)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ t) x v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ t) x v)) ≤
          C * Real.exp (-lam * t) * Real.sqrt (g x v v)) ∧
        (Pu x v = v →
          Real.sqrt (g (Φ (-t) x)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ (-t)) x v)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (Φ (-t)) x v)) ≤
          C * Real.exp (-lam * t) * Real.sqrt (g x v v)))

theorem main :
    ∀ (n : ℕ), 3 ≤ n →
    ∀ (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ⊤ M]
      [T2Space M] [SecondCountableTopology M] [ConnectedSpace M],
      ¬ CompactSpace M →
      ∀ (Φ : ℝ → M → M),
        IsProperSmoothFlow (n := n) Φ →
        ∃ (g : ∀ x : M,
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ]
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x →L[ℝ] ℝ),
          IsRiemannianMetric (n := n) g ∧ IsAnosovFlowWithMetric (n := n) Φ g := by
  sorry

end OMA.S_mo_334968
