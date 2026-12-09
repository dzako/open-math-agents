import OMAStatements.S_mo_282403
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_282403 in
def phi282 {J : Type u} [Category.{v} J] (F : Jᵒᵖ ⥤ J ⥤ Type (max w u)) :
    (diagram F).Elements → Types.coend F
  | ⟨.left f, y⟩ => Quot.mk _ ⟨f.left, (diagram F).map (WalkingMultispan.Hom.fst f) y⟩
  | ⟨.right j, x⟩ => Quot.mk _ ⟨j, x⟩

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_282403 in
lemma phi282_aux {J : Type u} [Category.{v} J] (F : Jᵒᵖ ⥤ J ⥤ Type (max w u)) :
    ∀ {X Y : WalkingMultispan (multispanShapeCoend J)} (g : WalkingMultispan.Hom X Y)
      (x : (diagram F).obj X), phi282 F ⟨X, x⟩ = phi282 F ⟨Y, (diagram F).map g x⟩
  | _, _, .id A, x => by cases A <;> rfl
  | _, _, .fst f, x => rfl
  | _, _, .snd f, x => Quot.sound (Types.coendRel.mk f.hom x)

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_282403 in
lemma phi282_hom {J : Type u} [Category.{v} J] (F : Jᵒᵖ ⥤ J ⥤ Type (max w u))
    {a b : (diagram F).Elements} (g : a ⟶ b) : phi282 F a = phi282 F b := by
  obtain ⟨X, x⟩ := a
  obtain ⟨Y, y⟩ := b
  obtain ⟨g, hg⟩ := g
  change (diagram F).map g x = y at hg
  have := phi282_aux F g x
  rw [hg] at this
  exact this

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_282403 in
def phiBar282 {J : Type u} [Category.{v} J] (F : Jᵒᵖ ⥤ J ⥤ Type (max w u)) :
    CategoryTheory.ConnectedComponents (diagram F).Elements → Types.coend F :=
  Quotient.lift (phi282 F) (fun a b h => by
    change Zigzag a b at h
    induction h with
    | refl => rfl
    | tail _ hbc ih =>
      rw [ih]
      rcases hbc with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
      · exact phi282_hom F g
      · exact (phi282_hom F g).symm)

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_282403 in
def psi282 {J : Type u} [Category.{v} J] (F : Jᵒᵖ ⥤ J ⥤ Type (max w u)) :
    Types.coend F → CategoryTheory.ConnectedComponents (diagram F).Elements :=
  Quot.lift (fun p => Quotient.mk (Zigzag.setoid _) ((diagram F).elementsMk (.right p.1) p.2))
    (fun a b h => by
      cases h with
      | mk f y =>
        apply Quotient.sound
        change Zigzag _ _
        have h1 : (diagram F).elementsMk (WalkingMultispan.left (J := multispanShapeCoend J) (Arrow.mk f)) y ⟶
            (diagram F).elementsMk (.right _)
              ((diagram F).map (WalkingMultispan.Hom.fst (J := multispanShapeCoend J) (Arrow.mk f)) y) :=
          CategoryOfElements.homMk _ _ (WalkingMultispan.Hom.fst (J := multispanShapeCoend J) (Arrow.mk f) :
            WalkingMultispan.left (J := multispanShapeCoend J) (Arrow.mk f) ⟶
              WalkingMultispan.right ((multispanShapeCoend J).fst (Arrow.mk f))) rfl
        have h2 : (diagram F).elementsMk (WalkingMultispan.left (J := multispanShapeCoend J) (Arrow.mk f)) y ⟶
            (diagram F).elementsMk (.right _)
              ((diagram F).map (WalkingMultispan.Hom.snd (J := multispanShapeCoend J) (Arrow.mk f)) y) :=
          CategoryOfElements.homMk _ _ (WalkingMultispan.Hom.snd (J := multispanShapeCoend J) (Arrow.mk f) :
            WalkingMultispan.left (J := multispanShapeCoend J) (Arrow.mk f) ⟶
              WalkingMultispan.right ((multispanShapeCoend J).snd (Arrow.mk f))) rfl
        exact (Zigzag.of_inv h1).trans (Zigzag.of_hom h2))

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_282403 in
theorem T282 {J : Type u} [Category.{v} J] (F : Jᵒᵖ ⥤ J ⥤ Type (max w u)) :
    ∃ e : CategoryTheory.ConnectedComponents (diagram F).Elements ≃ Types.coend F,
      ∀ (j : J) (x : (F.obj (op j)).obj j),
        e (CategoryTheory.ConnectedComponents.mk (diagonal F j x)) = Types.coend.ι F j x := by
  refine ⟨⟨phiBar282 F, psi282 F, ?_, ?_⟩, fun j x => rfl⟩
  · intro c
    induction c using Quotient.inductionOn with
    | h e =>
      obtain ⟨X, x⟩ := e
      cases X with
      | right j => rfl
      | left f =>
        apply Quotient.sound
        change Zigzag _ _
        have h1 : (diagram F).elementsMk (WalkingMultispan.left f) x ⟶
            (diagram F).elementsMk (.right _) ((diagram F).map (WalkingMultispan.Hom.fst f) x) :=
          CategoryOfElements.homMk _ _ (WalkingMultispan.Hom.fst f :
            WalkingMultispan.left f ⟶ WalkingMultispan.right ((multispanShapeCoend J).fst f)) rfl
        exact Zigzag.of_inv h1
  · intro q
    induction q using Quot.ind
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_282403.main := by
  intro J _ F
  exact T282 F
