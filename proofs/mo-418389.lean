import OMAStatements.S_mo_418389

/-!
The proof uses the conservative equalizer-preserving criterion in
Mesablishvili, *Monads of effective descent type and comonadicity*, Proposition 3.21.
A cartesian unit makes the free functor conservative. Equalizer preservation
can be checked after composing with the forgetful functor.
-/

open CategoryTheory CategoryTheory.Limits

universe u v

private theorem comparison_equivalence {C : Type v} [Category.{u} C] [HasEqualizers C]
    (T : Monad C)
    (preservesConnected : ∀ (J : Type u) [SmallCategory J] [IsConnected J],
      PreservesLimitsOfShape J T.toFunctor)
    (unitPullback : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      IsPullback f (T.η.app X) (T.η.app Y) (T.map f)) :
    (Comonad.comparison T.adj).IsEquivalence := by
  let shape := ULiftHom.{u} (ULift.{u} WalkingParallelPair)
  let shapeEquiv : WalkingParallelPair ≌ shape :=
    ULiftHomULiftCategory.equiv WalkingParallelPair
  let : IsConnected shape := isConnected_of_equivalent shapeEquiv
  let : PreservesLimitsOfShape shape T.toFunctor := preservesConnected shape
  let : PreservesLimitsOfShape WalkingParallelPair (T.free ⋙ T.forget) :=
    preservesLimitsOfShape_of_equiv shapeEquiv.symm T.toFunctor
  let : PreservesLimitsOfShape WalkingParallelPair T.free :=
    preservesLimitsOfShape_of_reflects_of_preserves T.free T.forget
  let : T.free.ReflectsIsomorphisms := ⟨fun f freeIso => by
    let : IsIso (T.free.map f) := freeIso
    have : IsIso (T.map f) := inferInstanceAs (IsIso (T.forget.map (T.free.map f)))
    exact (unitPullback f).isIso_fst_of_isIso⟩
  let : Comonad.PreservesLimitOfIsCoreflexivePair T.free := ⟨fun _ _ => inferInstance⟩
  exact (Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms T.adj).eqv

theorem OMA.solution : type_of% @OMA.S_mo_418389.main := by
  intro C _ T preservesConnected unitPullback _
  exact comparison_equivalence T preservesConnected unitPullback
