import OMAStatements.S_mo_390751
import Mathlib

open EuclideanGeometry

theorem OMA.refl_congr {n : ℕ} (t s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    [Nonempty t] [Nonempty s] [t.direction.HasOrthogonalProjection]
    [s.direction.HasOrthogonalProjection] (h : t = s) (p : EuclideanSpace ℝ (Fin n)) :
    reflection t p = reflection s p := by
  subst h; rfl

theorem OMA.solution : type_of% @OMA.S_mo_390751.main := by
  intro n s _
  set r := reflection s with hr
  have rr : r * r = 1 := by
    ext x; simp [r, AffineIsometryEquiv.coe_mul]
  have rinv : r⁻¹ = r := by rw [inv_eq_iff_mul_eq_one]; exact rr
  have key : ∀ g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n),
      r * g = g * r → s.map g.toAffineEquiv.toAffineMap ≤ s := by
    intro g hc x hx
    rcases (AffineSubspace.mem_map).1 hx with ⟨y, hy, rfl⟩
    have := congrArg (fun h => h y) hc
    simp only [AffineIsometryEquiv.coe_mul, Function.comp] at this
    rw [← reflection_eq_self_iff]
    have hy' : r y = y := (reflection_eq_self_iff y).2 hy
    show r (g y) = g y
    rw [this, hy']
  refine ⟨MulAut.conj r, ?_, ?_⟩
  · intro g
    simp only [MulAut.conj_apply, rinv]
    calc r * (r * g * r) * r = (r * r) * g * (r * r) := by simp only [mul_assoc]
      _ = g := by rw [rr, one_mul, mul_one]
  · intro g
    rw [MulAut.conj_apply, rinv]
    constructor
    · intro h
      have hc : r * g = g * r := by
        calc r * g = r * g * (r * r) := by rw [rr, mul_one]
          _ = r * g * r * r := by simp only [mul_assoc]
          _ = g * r := by rw [h]
      apply le_antisymm (key g hc)
      have hc' : r * g⁻¹ = g⁻¹ * r := by
        calc r * g⁻¹ = g⁻¹ * (g * r) * g⁻¹ := by group
          _ = g⁻¹ * (r * g) * g⁻¹ := by rw [hc]
          _ = g⁻¹ * r := by group
      intro x hx
      refine (AffineSubspace.mem_map).2 ⟨g⁻¹ x, key g⁻¹ hc' ((AffineSubspace.mem_map).2 ⟨x, hx, rfl⟩), ?_⟩
      show g (g⁻¹ x) = x
      simp
    · intro h
      have hm : ∀ p, reflection (s.map g.toAffineIsometry.toAffineMap) (g p) = g (r p) :=
        fun p => reflection_map s g.toAffineIsometry p
      have hcomm : ∀ p, r (g p) = g (r p) := by
        intro p
        rw [← hm p]
        exact (OMA.refl_congr _ _ h (g p)).symm
      refine AffineIsometryEquiv.ext fun p => ?_
      show r (g (r p)) = g p
      rw [hcomm (r p)]
      simp [r]
