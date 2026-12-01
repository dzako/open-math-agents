import Mathlib

/-!
Problem: mo-173567 — The geometric shape of domains of flows
Source: https://mathoverflow.net/questions/173567
LeftToSolve: https://lefttosolve.com/p/mo-173567

Let $M$ be a smooth non-compact manifold with a smooth vector field $X$. Its maximal flow domain
$U \subseteq M \times \mathbb{R}$ is an open neighborhood of $M \times \{0\}$ of the form
$U = \bigcup_{p \in M} \{p\} \times I_p$, where $I_p \subseteq \mathbb{R}$ is the maximal open
interval around $t = 0$ on which an integral curve of $X$ starting at $p$ is defined. Every such
maximal flow domain satisfies the property that if $M \times (-\varepsilon, \varepsilon) \subseteq U$
for some $\varepsilon > 0$, then $U = M \times \mathbb{R}$; thus for any incomplete flow
($U \neq M \times \mathbb{R}$), this uniform-width condition must fail.

The question asks whether failure of uniform width is the only condition beyond the basic fibered
open-interval neighborhood structure that an incomplete open set $U \subseteq M \times \mathbb{R}$
must satisfy in order to be realized as the maximal flow domain of some smooth vector field $X$
on $M$.
-/

namespace OMA.S_mo_173567

/-- The standard boundaryless smooth model on `ℝ^d`. -/
noncomputable abbrev eucModel (d : ℕ) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))

/-- The standard boundaryless smooth model on `ℝ`. -/
noncomputable abbrev realModel : ModelWithCorners ℝ ℝ ℝ :=
  modelWithCornersSelf ℝ ℝ

/-- `X` is a smooth (`C^∞`) vector field on a smooth `d`-manifold `M` when its section into the
tangent bundle `TM` is smooth. -/
def IsSmoothVectorField (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (eucModel d) (⊤ : ℕ∞) M]
    (X : (p : M) → TangentSpace (eucModel d) p) : Prop :=
  ContMDiff (eucModel d) (eucModel d).tangent (⊤ : ℕ∞)
    (fun p : M => (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) p (X p) :
      TangentBundle (eucModel d) M))

/-- `γ` is a smooth integral curve of `X` starting at `p` on an open interval `J ⊆ ℝ` containing
`0` if `γ(0) = p` and `γ'(t) = X(γ(t))` for every `t ∈ J`. -/
def IsIntegralCurve (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (X : (p : M) → TangentSpace (eucModel d) p) (p : M) (J : Set ℝ) (γ : ℝ → M) : Prop :=
  IsOpen J ∧ IsPreconnected J ∧ (0 : ℝ) ∈ J ∧
  γ 0 = p ∧
  ContMDiffOn realModel (eucModel d) (⊤ : ℕ∞) γ J ∧
  ∀ t ∈ J, MDifferentiableAt realModel (eucModel d) γ t ∧
    mfderiv realModel (eucModel d) γ t (1 : ℝ) = X (γ t)

/-- The maximal flow domain `U = ⋃_{p ∈ M} {p} × I_p ⊆ M × ℝ` of a vector field `X`, where `I_p`
is the union of all open intervals `J` around `0` supporting an integral curve of `X` with initial
condition `p`. -/
def maxFlowDomain (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (X : (p : M) → TangentSpace (eucModel d) p) : Set (M × ℝ) :=
  {pt : M × ℝ | ∃ J γ, IsIntegralCurve d X pt.1 J γ ∧ pt.2 ∈ J}

/-- Given a smooth connected non-compact manifold `M` of positive dimension and an incomplete open
neighborhood `U ⊆ M × ℝ` of `M × {0}` whose fibers `I_p = {t ∈ ℝ | (p, t) ∈ U}` are connected
(hence open intervals around `0`) and which lacks uniform width around `M × {0}`, does there
always exist a smooth vector field `X` on `M` whose maximal flow domain is `U`? -/
theorem main :
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [IsManifold (eucModel d) (⊤ : ℕ∞) M],
      ¬ CompactSpace M →
    ∀ (U : Set (M × ℝ)),
      IsOpen U →
      (∀ p : M, (p, (0 : ℝ)) ∈ U) →
      (∀ p : M, IsPreconnected {t : ℝ | (p, t) ∈ U}) →
      U ≠ Set.univ →
      ¬ (∃ ε : ℝ, 0 < ε ∧ ∀ (p : M) (t : ℝ), |t| < ε → (p, t) ∈ U) →
      ∃ X : (p : M) → TangentSpace (eucModel d) p,
        IsSmoothVectorField d X ∧ maxFlowDomain d X = U := by
  sorry

end OMA.S_mo_173567
