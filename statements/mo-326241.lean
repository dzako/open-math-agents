import Mathlib

/-!
Problem: mo-326241 — Extension of Vector Field in the $\mathcal{C}^r$ topology
Source: https://mathoverflow.net/questions/326241
LeftToSolve: https://lefttosolve.com/p/mo-326241

Let $M \subset \mathbb{R}^n$ be a compact smooth $d$-dimensional manifold embedded in
$\mathbb{R}^n$, and let
$$
  \mathfrak{X}(M) := \{X : M \to \mathbb{R}^n \mid X \text{ is smooth and }
    X(p) \in T_p M \subset \mathbb{R}^n \text{ for all } p \in M\}.
$$
Choosing a finite smooth atlas $\{(\varphi_i, U_i)\}_{i=1}^m$ of parametrizations
$\varphi_i : V_i \to U_i \subset M$ ($V_i \subset \mathbb{R}^d$ open) and compact sets
$K_i \subset U_i$ covering $M = \bigcup_{i=1}^m K_i$, define the $\mathcal{C}^r$ norm on
$\mathfrak{X}(M)$ by
$$
  \|X\|_r := \max_{\substack{i \in \{1,\dots,m\} \\ j \in \{0,\dots,r\}}}
    \sup_{x \in \varphi_i^{-1}(K_i)} \left\| d^j (X \circ \varphi_i)(x) \right\|.
$$

Given $X \in \mathfrak{X}(M)$, a compact connected smooth submanifold with boundary $K \subset M$
with $\dim K = \dim M = d$, a smooth tangent vector field $Y$ of $M$ defined on $K$, and
$\varepsilon > 0$ such that
$$
  \max_{\substack{i \in \{1,\dots,m\} \\ j \in \{0,\dots,r\}}}
    \sup_{x \in \varphi_i^{-1}(K_i \cap K)}
      \left\| d^j (X \circ \varphi_i)(x) - d^j (Y \circ \varphi_i)(x) \right\| < \varepsilon,
$$
the question asks whether $Y$ can always be extended to $\tilde{Y} \in \mathfrak{X}(M)$ such that
$\tilde{Y}|_K = Y$ and $\|X - \tilde{Y}\|_r < A \cdot \varepsilon$, where $A > 0$ is a constant
depending only on $\dim M$ (for a given regularity order $r$).
(Note: the source writes $n$ both for the ambient dimension of $\mathbb{R}^n$ and for the number
of charts; here we write $n$ for the ambient dimension and $m$ for the number of charts.)
-/

namespace OMA.S_mo_326241

/-- Ambient Euclidean space `ℝ^k`. -/
abbrev Euc (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- A smooth `d`-dimensional local parametrization `(φ, U)` of an embedded manifold `M ⊆ ℝ^n`:
`V ⊆ ℝ^d` is open, `U` is relatively open in `M`, and `φ : V → U` is a smooth immersion with
continuous inverse `ψ : U → V`. -/
structure SmoothParam (n d : ℕ) (M : Set (Euc n)) where
  V : Set (Euc d)
  U : Set (Euc n)
  φ : Euc d → Euc n
  ψ : Euc n → Euc d
  hV_open : IsOpen V
  hU_rel_open : ∃ W : Set (Euc n), IsOpen W ∧ U = M ∩ W
  hφ_maps : Set.MapsTo φ V U
  hψ_maps : Set.MapsTo ψ U V
  h_left_inv : ∀ x ∈ V, ψ (φ x) = x
  h_right_inv : ∀ p ∈ U, φ (ψ p) = p
  hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ V
  hψ_cont : ContinuousOn ψ U
  hφ_imm : ∀ x ∈ V, Function.Injective (fderiv ℝ φ x)

/-- `M ⊆ ℝ^n` is a compact smooth `d`-dimensional embedded submanifold of `ℝ^n`. -/
def IsCompactEmbeddedManifold (n d : ℕ) (M : Set (Euc n)) : Prop :=
  M.Nonempty ∧ IsCompact M ∧
  ∀ p ∈ M, ∃ P : SmoothParam n d M, p ∈ P.U

/-- A finite smooth atlas `{(φ_i, U_i)}_{i=1}^m` of `M` together with compact subsets
`K_i ⊆ U_i` covering `M = ⋃_i K_i`. -/
structure AtlasCover (n d : ℕ) (M : Set (Euc n)) (m : ℕ) where
  chart : Fin m → SmoothParam n d M
  K : Fin m → Set (Euc n)
  hK_compact : ∀ i, IsCompact (K i)
  hK_sub : ∀ i, K i ⊆ (chart i).U
  hK_cover : (⋃ i, K i) = M

/-- `v ∈ ℝ^n` lies in the embedded tangent space `T_p M ⊆ ℝ^n` at `p ∈ M`. -/
def InTangentSpace (n d : ℕ) (M : Set (Euc n)) (p v : Euc n) : Prop :=
  ∃ P : SmoothParam n d M, ∃ x ∈ P.V, P.φ x = p ∧ v ∈ Set.range (fderiv ℝ P.φ x)

/-- `F : ℝ^n → ℝ^n` is smooth on a subset `S ⊆ ℝ^n` if around each point of `S` it agrees on `S`
with a `C^∞` map defined on an open neighborhood in `ℝ^n`. -/
def SmoothMapOn (n : ℕ) (S : Set (Euc n)) (F : Euc n → Euc n) : Prop :=
  ∀ p ∈ S, ∃ W : Set (Euc n), IsOpen W ∧ p ∈ W ∧
    ∃ F_loc : Euc n → Euc n, ContDiffOn ℝ (⊤ : ℕ∞) F_loc W ∧ ∀ q ∈ S ∩ W, F_loc q = F q

/-- `X ∈ 𝔛(M)`: `X` is smooth on `M` and `X(p) ∈ T_p M ⊆ ℝ^n` for all `p ∈ M`. -/
def IsSmoothVectorField (n d : ℕ) (M : Set (Euc n)) (X : Euc n → Euc n) : Prop :=
  SmoothMapOn n M X ∧ ∀ p ∈ M, InTangentSpace n d M p (X p)

/-- `Y` is a smooth tangent vector field of `M` defined on a subset `K ⊆ M`. -/
def IsSmoothVectorFieldOn (n d : ℕ) (M K : Set (Euc n)) (Y : Euc n → Euc n) : Prop :=
  SmoothMapOn n K Y ∧ ∀ p ∈ K, InTangentSpace n d M p (Y p)

/-- `K ⊆ M` is a compact connected smooth submanifold with boundary of `M` of dimension
`dim K = dim M = d`, modeled locally in smooth charts of `M` on the half-space `{x_0 ≥ 0}`. -/
def IsCodimZeroSubmanifoldWithBoundary (n d : ℕ) (hd : 1 ≤ d)
    (M K : Set (Euc n)) : Prop :=
  IsCompact K ∧ IsConnected K ∧ K ⊆ M ∧
  ∀ p ∈ K, ∃ P : SmoothParam n d M, p ∈ P.U ∧
    {x ∈ P.V | P.φ x ∈ K} = {x ∈ P.V | 0 ≤ x ⟨0, by omega⟩}

/-- The atlas `C^r` norm `‖Z‖_r = max_{i, j ≤ r} sup_{x ∈ φ_i⁻¹(K_i)} ‖d^j(Z ∘ φ_i)(x)‖`. -/
noncomputable def crNorm {n d m : ℕ} {M : Set (Euc n)}
    (A : AtlasCover n d M m) (r : ℕ) (Z : Euc n → Euc n) : ℝ :=
  sSup {v : ℝ | ∃ (i : Fin m) (j : ℕ), j ≤ r ∧
    ∃ x ∈ (A.chart i).V, (A.chart i).φ x ∈ A.K i ∧
      v = ‖iteratedFDeriv ℝ j (Z ∘ (A.chart i).φ) x‖}

/-- The restricted `C^r` distance on `K`:
`max_{i, j ≤ r} sup_{x ∈ φ_i⁻¹(K_i ∩ K)} ‖d^j(X ∘ φ_i)(x) - d^j(Y ∘ φ_i)(x)‖`, where derivatives
of `Y ∘ φ_i` are taken within `φ_i⁻¹(K)` so the quantity depends only on `Y|_K`. -/
noncomputable def crDiffOn {n d m : ℕ} {M : Set (Euc n)}
    (A : AtlasCover n d M m) (r : ℕ) (K : Set (Euc n)) (X Y : Euc n → Euc n) : ℝ :=
  sSup {v : ℝ | ∃ (i : Fin m) (j : ℕ), j ≤ r ∧
    ∃ x ∈ (A.chart i).V, (A.chart i).φ x ∈ A.K i ∩ K ∧
      v = ‖iteratedFDeriv ℝ j (X ∘ (A.chart i).φ) x -
            iteratedFDerivWithin ℝ j (Y ∘ (A.chart i).φ)
              {z ∈ (A.chart i).V | (A.chart i).φ z ∈ K} x‖}

/-- Does there exist a constant `A > 0` depending only on `d = dim M` (for a given regularity
order `r`) such that every smooth tangent vector field `Y` on a compact connected `d`-dimensional
submanifold with boundary `K ⊆ M` with `C^r` distance `< ε` from `X ∈ 𝔛(M)` on `K` extends to
`Y_ext ∈ 𝔛(M)` agreeing with `Y` on `K` and satisfying `‖X - Y_ext‖_r < A * ε`? -/
theorem main :
    ∀ (d : ℕ) (hd : 1 ≤ d) (r : ℕ),
    ∃ A : ℝ, 0 < A ∧
    ∀ (n : ℕ) (M : Set (Euc n)),
      IsCompactEmbeddedManifold n d M →
    ∀ (m : ℕ) (atlas : AtlasCover n d M m),
    ∀ (K : Set (Euc n)),
      IsCodimZeroSubmanifoldWithBoundary n d hd M K →
    ∀ (X : Euc n → Euc n),
      IsSmoothVectorField n d M X →
    ∀ (Y : Euc n → Euc n),
      IsSmoothVectorFieldOn n d M K Y →
    ∀ (ε : ℝ), 0 < ε →
      crDiffOn atlas r K X Y < ε →
      ∃ Y_ext : Euc n → Euc n,
        IsSmoothVectorField n d M Y_ext ∧
        (∀ p ∈ K, Y_ext p = Y p) ∧
        crNorm atlas r (fun p => X p - Y_ext p) < A * ε := by
  sorry

end OMA.S_mo_326241
