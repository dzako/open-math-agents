import OMAStatements.S_mo_475757
import Mathlib

open CategoryTheory MonoidalCategory OMA.S_mo_475757

theorem OMA.solution : type_of% @OMA.S_mo_475757.main := by
  intro C _ _ _ D _ _ _ F _ X Y
  apply MonoidalClosed.uncurry_injective
  have h1 : (F.obj X) ◁ F.map (dualToHom X Y) ≫ Functor.LaxMonoidal.μ F X (X ⟶[C] Y) ≫
      F.map ((ihom.ev X).app Y)
      = Functor.LaxMonoidal.μ F X _ ≫
        F.map ((α_ X (X ⟶[C] 𝟙_ C) Y).inv ≫ (ihom.ev X).app (𝟙_ C) ▷ Y ≫ (λ_ Y).hom) := by
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp]
    congr 2
    rw [dualToHom, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  have h2 : (F.obj X) ◁ dualComparison F X ≫ (ihom.ev (F.obj X)).app (𝟙_ D)
      = Functor.LaxMonoidal.μ F X _ ≫ F.map ((ihom.ev X).app (𝟙_ C)) ≫
        Functor.OplaxMonoidal.η F := by
    rw [← MonoidalClosed.uncurry_eq, dualComparison, homComparison,
      MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.assoc]
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, homComparison,
    MonoidalClosed.uncurry_curry, h1, MonoidalClosed.uncurry_natural_left, dualToHom,
    MonoidalClosed.uncurry_curry, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, h2]
  rw [Functor.map_comp, Functor.LaxMonoidal.associativity_inv_assoc, Functor.map_comp,
    ← Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.map_leftUnitor]
  simp only [Functor.id_obj, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight, Category.assoc]
