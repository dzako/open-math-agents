import OMAStatements.S_mo_256123
import Mathlib

namespace OMA.P256123

universe u

theorem fwd (R : Type u) [Ring R]
    (H : ∀ (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M]
      (f g : M →ₗ[R] R ⧸ (I : Submodule R R)), f ≠ g →
      ∃ h : (R ⧸ (I : Submodule R R)) →ₗ[R] R, h.comp f ≠ h.comp g)
    (I : Ideal R) (a : R) : a ∈ I ↔ ∀ b : R, (∀ x ∈ I, x * b = 0) → a * b = 0 := by
  constructor
  · intro ha b hb
    exact hb a ha
  · intro hab
    by_contra ha
    let f : R →ₗ[R] R ⧸ (I : Submodule R R) :=
      LinearMap.toSpanSingleton R _ (Submodule.Quotient.mk a)
    have hf : f ≠ 0 := by
      intro h0
      have := LinearMap.congr_fun h0 1
      simp only [f, LinearMap.toSpanSingleton_apply, one_smul, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero] at this
      exact ha this
    obtain ⟨h, hh⟩ := H I R f 0 hf
    let b : R := h (Submodule.Quotient.mk 1)
    have hx : ∀ x : R, h (Submodule.Quotient.mk x) = x * b := by
      intro x
      have : (Submodule.Quotient.mk x : R ⧸ (I : Submodule R R)) =
          x • Submodule.Quotient.mk 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul]
    have hb : ∀ x ∈ I, x * b = 0 := by
      intro x hxI
      rw [← hx, (Submodule.Quotient.mk_eq_zero _).2 hxI, map_zero]
    have hab' := hab b hb
    apply hh
    ext
    simp only [LinearMap.comp_apply, f, LinearMap.toSpanSingleton_apply, LinearMap.zero_apply,
      map_zero, map_smul, smul_eq_mul]
    rw [hx, hab', mul_zero]

theorem bwd (R : Type u) [Ring R]
    (H : ∀ (I : Ideal R) (a : R), a ∈ I ↔ ∀ b : R, (∀ x ∈ I, x * b = 0) → a * b = 0)
    (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M]
    (f g : M →ₗ[R] R ⧸ (I : Submodule R R)) (hfg : f ≠ g) :
    ∃ h : (R ⧸ (I : Submodule R R)) →ₗ[R] R, h.comp f ≠ h.comp g := by
  obtain ⟨m, hm⟩ : ∃ m, f m ≠ g m := by
    by_contra hall
    push Not at hall
    exact hfg (LinearMap.ext hall)
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (I : Submodule R R) (f m - g m)
  have haI : a ∉ I := by
    intro haI
    apply hm
    rw [← sub_eq_zero, ← ha]
    exact (Submodule.Quotient.mk_eq_zero _).2 haI
  have : ¬ ∀ b : R, (∀ x ∈ I, x * b = 0) → a * b = 0 := fun h => haI ((H I a).2 h)
  push Not at this
  obtain ⟨b, hb, hab⟩ := this
  let h : (R ⧸ (I : Submodule R R)) →ₗ[R] R :=
    (I : Submodule R R).liftQ (LinearMap.toSpanSingleton R R b) (by
      intro x hx
      simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact hb x hx)
  refine ⟨h, fun hc => ?_⟩
  have h1 := LinearMap.congr_fun hc m
  simp only [LinearMap.comp_apply] at h1
  have h2 : h (f m - g m) = 0 := by rw [map_sub, h1, sub_self]
  rw [← ha] at h2
  simp only [h, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul] at h2
  exact hab h2

end OMA.P256123

theorem OMA.solution : type_of% @OMA.S_mo_256123.main := by
  intro R _
  exact ⟨fun H I a => OMA.P256123.fwd R H I a, fun H I M _ _ f g hfg => OMA.P256123.bwd R H I M f g hfg⟩
