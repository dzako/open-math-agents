import OMAStatements.S_mo_484119
import Mathlib

/-!
After forgetting the target algebra structure, the functor is the composite of the
source forgetful functor and the base functor. The target forgetful functor reflects
these colimits.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_484119.main := by
  intro C _ D _ _ _ S T _ _ F m _ _ _
  obtain ⟨κ, hκ, hC⟩ := IsLocallyPresentable.exists_cardinal C
  have := hC.toHasColimitsOfSize
  have := hasColimitsOfSizeShrink.{0, 0} C
  have : PreservesColimitsOfShape WalkingReflexivePair (m.algebraFunctor ⋙ Monad.forget T) := by
    change PreservesColimitsOfShape WalkingReflexivePair (Monad.forget S ⋙ F)
    infer_instance
  exact preservesColimitsOfShape_of_reflects_of_preserves m.algebraFunctor (Monad.forget T)
