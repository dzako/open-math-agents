import OMAStatements.S_mo_501505

open OMA.S_mo_501505
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

theorem OMA.solution : type_of% @OMA.S_mo_501505.main := by
  intro G H _ _ φ ψ η θ
  constructor
  · intro x
    exact Discrete.eq_of_hom (η.naturality (⟨x⟩ : base G ⟶ base G)).hom
  · constructor
    · intro x
      exact Discrete.eq_of_hom (θ.naturality (⟨x⟩ : base G ⟶ base G)).hom
    · constructor
      · constructor
        intro a b
        ext Y
        exact Subsingleton.elim _ _
      · constructor
        · intro ⟨m⟩
          exact Discrete.eq_of_hom (m.app (base G))
        · intro h
          refine ⟨{ app := ?_, naturality := ?_ }⟩
          · intro a
            have ha : a = base G := by
              cases a with
              | mk a => cases a; rfl
            subst a
            exact eqToHom (congrArg Discrete.mk h)
          · intros
            exact Subsingleton.elim _ _
