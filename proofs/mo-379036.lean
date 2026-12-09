import OMAStatements.S_mo_379036

-- Disproof for MathOverflow 379036 (counterexample of Piotr Achinger in the comments):
-- `A = ℤ_[2]` (henselian, `2 ∈ 𝔪`), `R = A[X]`, `S = R[1/(2X - 1)]`. The localization `R → S` is
-- smooth; modulo `𝔪` the element `2X - 1` becomes `-1`, a unit, so the special fibre map has a
-- section; but a section `S → R` of `R → S` would make `2X - 1` a unit of `ℤ_[2][X]`, forcing `2`
-- to be nilpotent.

namespace OMA.P379036

open Polynomial

/-- `ℤ_[2]` is a henselian local ring: it is complete for its maximal ideal. -/
instance henselZ2 : HenselianLocalRing ℤ_[2] :=
  { is_henselian := fun f hf a₀ h₁ h₂ =>
      HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal ℤ_[2]) f hf a₀ h₁ (h₂.map _) }

/-- The element `2X - 1` of `ℤ_[2][X]`. -/
noncomputable def u : ℤ_[2][X] := C (2 : ℤ_[2]) * X - 1

/-- The ring `S = ℤ_[2][X][1/(2X - 1)]`. -/
abbrev S : Type := Localization.Away u

instance : Algebra.FiniteType ℤ_[2] S := by
  have : Algebra.FinitePresentation ℤ_[2][X] S := IsLocalization.Away.finitePresentation u
  exact Algebra.FiniteType.trans (S := ℤ_[2][X]) inferInstance inferInstance

theorem two_mem : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  have h : ‖((2 : ℕ) : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 2)
  have h2 : ((2 : ℕ) : ℤ_[2]) = 2 := by norm_num
  rw [h2] at h
  rw [h]
  norm_num

end OMA.P379036

open OMA.P379036 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379036.main) := by
  intro h
  set J := (IsLocalRing.maximalIdeal ℤ_[2]).map (algebraMap ℤ_[2] ℤ_[2][X])
  have hu : IsUnit (Ideal.Quotient.mk J u) := by
    have h2 : Ideal.Quotient.mk J (C (2 : ℤ_[2])) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ two_mem
    simp only [u, map_sub, map_mul, h2, zero_mul, zero_sub, map_one]
    exact (isUnit_one (M := ℤ_[2][X] ⧸ J)).neg
  obtain ⟨g, hg⟩ := h ℤ_[2] ℤ_[2][X] S
    ⟨IsLocalization.Away.lift u hu, IsLocalization.lift_comp _⟩
  have hU : IsUnit (g (algebraMap ℤ_[2][X] S u)) :=
    (IsLocalization.Away.algebraMap_isUnit u).map g
  rw [← RingHom.comp_apply, hg, RingHom.id_apply] at hU
  have hn := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.1 hU).2 1 one_ne_zero
  have hc : u.coeff 1 = 2 := by simp [u, coeff_one]
  rw [hc] at hn
  have := hn.eq_zero
  norm_num at this
