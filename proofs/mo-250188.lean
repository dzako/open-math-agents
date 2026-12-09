import OMAStatements.S_mo_250188
import Mathlib

namespace OMA.P_mo_250188
open OMA.S_mo_250188

variable {A G : Type*} [Group A] [Group G] [TopologicalSpace A] [TopologicalSpace G]

theorem coc_one (φ : G →* MulAut A) (f : Cocycles φ) : f.val 1 = 1 := by
  have h := f.2.2 1 1
  rw [one_mul, map_one, MulAut.one_apply] at h
  exact (mul_eq_left.mp h.symm)

def toSec (φ : G →* MulAut A) (f : Cocycles φ) : Sections φ :=
  ⟨{ toFun := fun g => ⟨f.val g, g⟩
     map_one' := by
       ext
       · simp [coc_one φ f]
       · rfl
     map_mul' := by
       intro g h
       ext
       · simp [f.2.2 g h]
       · rfl }, fun _ => rfl, f.2.1⟩

def toCoc (φ : G →* MulAut A) (s : Sections φ) : Cocycles φ :=
  ⟨fun g => (s.val g).left, s.2.2, by
    intro g h
    have := congrArg SemidirectProduct.left (s.val.map_mul g h)
    rw [SemidirectProduct.mul_left, s.2.1 g] at this
    exact this⟩

def eqv (φ : G →* MulAut A) : Cocycles φ ≃ Sections φ where
  toFun := toSec φ
  invFun := toCoc φ
  left_inv f := rfl
  right_inv s := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    ext
    · rfl
    · exact (s.2.1 g).symm

theorem rel_iff (φ : G →* MulAut A) (f h : Cocycles φ) :
    CocycleRelated φ f h ↔ SectionRelated φ (eqv φ f) (eqv φ h) := by
  change (∃ a : A, ∀ g, h.val g = a * f.val g * φ g a⁻¹) ↔
    ∃ a : A, ∀ g, (toSec φ h).val g =
      SemidirectProduct.inl a * (toSec φ f).val g * (SemidirectProduct.inl a)⁻¹
  apply exists_congr
  intro a
  apply forall_congr'
  intro g
  rw [SemidirectProduct.ext_iff]
  simp [toSec, mul_assoc]

end OMA.P_mo_250188

open OMA.S_mo_250188 OMA.P_mo_250188 in
theorem OMA.solution : type_of% @OMA.S_mo_250188.main := by
  intro A G _ _ _ _ φ
  refine ⟨Quot.congr (eqv φ) (rel_iff φ), ?_, ?_⟩
  · rw [Quot.congr_mk]
    congr 1
  · intro f s hs
    rw [Quot.congr_mk]
    congr 1
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    ext
    · exact (hs g).symm
    · exact (s.2.1 g).symm
