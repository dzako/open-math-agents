import OMAStatements.S_mo_504932
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_504932.main := by
  intro C _ D _ F hF
  haveI : (coyoneda (C := D)).Full := Coyoneda.fullyFaithful.full
  haveI : (coyoneda (C := D)).Faithful := Coyoneda.fullyFaithful.faithful
  have hG : ∀ j, (coyoneda (C := D)).essImage (F.obj j) := by
    intro j
    obtain ⟨Y, ⟨e⟩⟩ := hF j
    exact ⟨Opposite.op Y, ⟨e⟩⟩
  let G' : Cᵒᵖ ⥤ Dᵒᵖ := Functor.essImage.liftFunctor F coyoneda hG
  refine ⟨⟨G'.unop, ⟨Functor.isoWhiskerRight (Functor.opUnopIso G') coyoneda ≪≫
    Functor.essImage.liftFunctorCompIso F coyoneda hG⟩⟩, ?_⟩
  rintro G1 G2 ⟨e1⟩ ⟨e2⟩
  have hff := (Coyoneda.fullyFaithful (C := D)).whiskeringRight Cᵒᵖ
  exact ⟨NatIso.removeOp (hff.preimageIso (e2 ≪≫ e1.symm))⟩
