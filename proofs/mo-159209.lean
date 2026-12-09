import OMAStatements.S_mo_159209
import Mathlib

namespace OMA.P_mo_159209

open CategoryTheory
open scoped ModuleCat.Algebra

universe u

private theorem example_of_projection_with_kernel {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (s : S →+ R)
    (hs : ∀ r x, s (f r * x) = r * s x)
    (hsection : ∀ x, f (s x) = x)
    (a : R) (ha : f a = 0) (hane : a ≠ 0) :
    OMA.S_mo_159209.IsExample f := by
  letI : Algebra R S := f.toAlgebra
  let projection : R →ₗ[R] S := {
    toFun := f
    map_add' := f.map_add
    map_smul' r x := by
      change f (r * x) = f r * f x
      exact f.map_mul r x }
  let sectionMap : S →ₗ[R] R := {
    toFun := s
    map_add' := s.map_add
    map_smul' r x := hs r x }
  change Module.Finite R S ∧ Module.Projective R S ∧
    ¬ IsMoritaEquivalent R R (Module.End R S)
  refine ⟨Module.Finite.of_surjective projection (fun x => ⟨s x, hsection x⟩),
    Module.Projective.of_split sectionMap projection (LinearMap.ext hsection), ?_⟩
  rintro ⟨⟨e⟩⟩
  have haEnd : algebraMap R (Module.End R S) a = 0 := by
    apply LinearMap.ext
    intro x
    rw [Module.algebraMap_end_apply]
    change f a * x = 0
    rw [ha, zero_mul]
  let regular : ModuleCat.{u} R := ModuleCat.of R R
  let F := e.eqv.functor
  have hmap : F.map (a • 𝟙 regular) = 0 := by
    rw [Functor.map_smul]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [ModuleCat.hom_smul, LinearMap.smul_apply]
    change algebraMap R (Module.End R S) a • (F.map (𝟙 regular)).hom x = 0
    rw [haEnd, zero_smul]
  have hzero : a • (𝟙 regular : regular ⟶ regular) = 0 := by
    apply F.map_injective
    rw [hmap, F.map_zero]
  have hval := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hzero) (1 : R)
  change a * 1 = 0 at hval
  exact hane (by simpa only [mul_one] using hval)

end OMA.P_mo_159209

theorem OMA.solution : type_of% @OMA.S_mo_159209.main := by
  intro S T _ _ _ _
  constructor
  · refine OMA.P_mo_159209.example_of_projection_with_kernel
      (RingHom.fst S T) (AddMonoidHom.inl S T) ?_ (fun _ => rfl) (0, 1) rfl ?_
    · intro r x
      change (r.1 * x, (0 : T)) = (r.1 * x, r.2 * 0)
      rw [mul_zero]
    · intro h
      exact one_ne_zero (congrArg Prod.snd h)
  · refine OMA.P_mo_159209.example_of_projection_with_kernel
      (RingHom.snd S T) (AddMonoidHom.inr S T) ?_ (fun _ => rfl) (1, 0) rfl ?_
    · intro r x
      change ((0 : S), r.2 * x) = (r.1 * 0, r.2 * x)
      rw [mul_zero]
    · intro h
      exact one_ne_zero (congrArg Prod.fst h)
