import OMAStatements.S_mo_300929
import Mathlib

/-!
A = ℤ[1/2] is a localization away from 2, hence of finite type. Ring maps out of A into a
ring P correspond to ring maps ℤ → P sending 2 to a unit: there is at most one, and it exists
iff 2 is invertible in P. In ℤ/(2) the element 2 is zero, in ℤ/(3) it is its own inverse.
-/

theorem OMA.solution : type_of% @OMA.S_mo_300929.main := by
  intro A m₂ m₃
  have hm2 : m₂.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (Int.castRingHom (ZMod 2)) ZMod.intCast_surjective
  have hm3 : m₃.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (Int.castRingHom (ZMod 3)) ZMod.intCast_surjective
  have h2m2 : (2 : ℤ) ∈ m₂ := by
    rw [RingHom.mem_ker]
    decide
  have hfield : ∀ (K : Type) [Field K], Subsingleton (A →+* K) ∧
      (Nonempty (A →+* K) ↔ (2 : K) ≠ 0) := by
    intro K _
    refine ⟨⟨fun f g => IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ))
      (RingHom.ext_int _ _)⟩, ⟨fun ⟨f⟩ => ?_, fun hK => ?_⟩⟩
    · have h := (IsLocalization.Away.algebraMap_isUnit (S := A) (2 : ℤ)).map f
      rw [map_ofNat, map_ofNat] at h
      exact h.ne_zero
    · refine ⟨IsLocalization.Away.lift (S := A) (2 : ℤ) (g := Int.castRingHom K) ?_⟩
      rw [map_ofNat]
      exact isUnit_iff_ne_zero.mpr hK
  refine ⟨IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (2 : ℤ)) A, hm2, hm3, ?_,
    hfield, (hfield ℂ).2.2 two_ne_zero, ⟨fun f => ?_⟩, ?_⟩
  · intro h
    have h2 := h2m2
    rw [h, RingHom.mem_ker] at h2
    exact absurd h2 (by decide)
  · have h := (IsLocalization.Away.algebraMap_isUnit (S := A) (2 : ℤ)).map f
    rw [map_ofNat, map_ofNat] at h
    have hz : (2 : ℤ ⧸ m₂) = 0 := by
      rw [← map_ofNat (Ideal.Quotient.mk m₂) 2]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr h2m2
    have : Nontrivial (ℤ ⧸ m₂) := Ideal.Quotient.nontrivial_iff.mpr hm2.ne_top
    rw [hz] at h
    exact not_isUnit_zero h
  · have hu : Ideal.Quotient.mk m₃ 2 * Ideal.Quotient.mk m₃ 2 = 1 := by
      rw [← map_mul, ← map_one (Ideal.Quotient.mk m₃), Ideal.Quotient.eq, RingHom.mem_ker]
      decide
    exact ⟨IsLocalization.Away.lift (S := A) (2 : ℤ) (g := Ideal.Quotient.mk m₃)
      (IsUnit.of_mul_eq_one _ hu)⟩
