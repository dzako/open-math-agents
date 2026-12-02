import Mathlib

/-!
Problem: mo-249652 — Time-dependent Sobolev spaces
Source: https://mathoverflow.net/questions/249652
LeftToSolve: https://lefttosolve.com/p/mo-249652

Given `a < b`, the Bochner–Sobolev space `H¹((a, b); H²(ℝ))`, a function `g` in that space,
and a smooth compactly supported function `f ∈ C_c^∞((a, b) × ℝ)`, for almost every `t ∈ (a, b)`
the product `f(t) g(t)` belongs to `H²(ℝ)` and the 1D Laplacian `Δ = ∂²_x : H²(ℝ) → L²(ℝ)` yields
`Δ(f(t) g(t)) ∈ L²(ℝ)`. Likewise, differentiating the product in time first gives
`(d/dt)(f(·) g(·)) ∈ L²((a, b); H²(ℝ))` and hence `Δ((d/dt)(f(t) g(t))) ∈ L²(ℝ)` for a.e. `t`.

The question asks whether `t ↦ Δ(f(t) g(t))` belongs to `H¹((a, b); L²(ℝ))` and whether
`(d/dt)(Δ(f(t) g(t))) = Δ((d/dt)(f(t) g(t)))` for almost every `t ∈ (a, b)`.
-/

namespace OMA.S_mo_249652

open MeasureTheory
open scoped ContDiff

/-- The real Hilbert space `L²(ℝ)` with respect to Lebesgue measure. -/
abbrev L2Space : Type :=
  Lp ℝ 2 (volume : Measure ℝ)

/-- Ambient Hilbert space `L²(ℝ)³` carrying triples `(u, ∂_x u, ∂²_x u)` equipped with the
standard Sobolev `H²(ℝ)` norm `‖w‖ = (‖w 0‖² + ‖w 1‖² + ‖w 2‖²)^(1/2)`. -/
abbrev H2Carrier : Type :=
  PiLp 2 (fun _ : Fin 3 => L2Space)

/-- `v ∈ L²(ℝ)` is the weak spatial derivative `∂_x u` of `u ∈ L²(ℝ)`. -/
def IsWeakSpatialDeriv (u v : L2Space) : Prop :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ x : ℝ, (u : ℝ → ℝ) x * deriv ψ x = - ∫ x : ℝ, (v : ℝ → ℝ) x * ψ x

/-- A triple `w = (u, u_x, u_{xx})` belongs to `H²(ℝ)` when `u_x = ∂_x u` and `u_{xx} = ∂_x u_x`
in the weak sense on `ℝ`. -/
def IsH2Element (w : H2Carrier) : Prop :=
  IsWeakSpatialDeriv (w 0) (w 1) ∧ IsWeakSpatialDeriv (w 1) (w 2)

/-- The 1D spatial Laplacian `Δw = ∂²_x w ∈ L²(ℝ)` of an `H²(ℝ)` element `w`. -/
def laplacian1D (w : H2Carrier) : L2Space :=
  w 2

/-- `u' : ℝ → E` is the Bochner weak time derivative `(d/dt) u` on `(a, b)`. -/
def IsWeakTimeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (u u' : ℝ → E) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo a b →
    ∫ t in Set.Ioo a b, deriv φ t • u t = - ∫ t in Set.Ioo a b, φ t • u' t

/-- Membership `u ∈ H¹((a, b); L²(ℝ))` with Bochner weak time derivative `u' ∈ L²((a, b); L²(ℝ))`. -/
def InBochnerH1_L2 (a b : ℝ) (u u' : ℝ → L2Space) : Prop :=
  MemLp u 2 (volume.restrict (Set.Ioo a b)) ∧
  MemLp u' 2 (volume.restrict (Set.Ioo a b)) ∧
  IsWeakTimeDeriv a b u u'

/-- Membership `g ∈ H¹((a, b); H²(ℝ))` with Bochner weak time derivative `g' ∈ L²((a, b); H²(ℝ))`. -/
def InBochnerH1_H2 (a b : ℝ) (g g' : ℝ → H2Carrier) : Prop :=
  (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), IsH2Element (g t)) ∧
  (∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), IsH2Element (g' t)) ∧
  MemLp g 2 (volume.restrict (Set.Ioo a b)) ∧
  MemLp g' 2 (volume.restrict (Set.Ioo a b)) ∧
  IsWeakTimeDeriv a b g g'

/-- `f ∈ C_c^∞((a, b) × ℝ)`: `f` is smooth on `ℝ × ℝ` with compact support contained in
`(a, b) × ℝ`. -/
def IsSmoothCompactSupportedOnStrip (a b : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioo a b ×ˢ Set.univ

/-- `fg : ℝ → H2Carrier` represents the spatial `H²(ℝ)` product `t ↦ f(t, ·) g(t)` on `(a, b)`. -/
def IsPointwiseProductH2 (a b : ℝ) (f : ℝ × ℝ → ℝ) (g fg : ℝ → H2Carrier) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
    IsH2Element (fg t) ∧
    ∀ᵐ x ∂(volume : Measure ℝ), ((fg t) 0 : ℝ → ℝ) x = f (t, x) * ((g t) 0 : ℝ → ℝ) x

/-- For every `g ∈ H¹((a, b); H²(ℝ))` and `f ∈ C_c^∞((a, b) × ℝ)`, the product `f · g` belongs
to `H¹((a, b); H²(ℝ))`, `t ↦ Δ(f(t) g(t))` belongs to `H¹((a, b); L²(ℝ))`, and
`(d/dt)(Δ(f(t) g(t))) = Δ((d/dt)(f(t) g(t)))` in `L²(ℝ)` for almost every `t ∈ (a, b)`. -/
theorem main :
    ∀ (a b : ℝ), a < b →
    ∀ (g g' : ℝ → H2Carrier), InBochnerH1_H2 a b g g' →
    ∀ (f : ℝ × ℝ → ℝ), IsSmoothCompactSupportedOnStrip a b f →
      (∃ fg fg' : ℝ → H2Carrier,
        IsPointwiseProductH2 a b f g fg ∧ InBochnerH1_H2 a b fg fg') ∧
      (∀ fg fg' : ℝ → H2Carrier,
        IsPointwiseProductH2 a b f g fg →
        MemLp fg' 2 (volume.restrict (Set.Ioo a b)) →
        IsWeakTimeDeriv a b fg fg' →
        InBochnerH1_H2 a b fg fg' ∧
        InBochnerH1_L2 a b (fun t => laplacian1D (fg t)) (fun t => laplacian1D (fg' t)) ∧
        ∀ w' : ℝ → L2Space,
          InBochnerH1_L2 a b (fun t => laplacian1D (fg t)) w' →
          ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), w' t = laplacian1D (fg' t)) := by
  sorry

end OMA.S_mo_249652
