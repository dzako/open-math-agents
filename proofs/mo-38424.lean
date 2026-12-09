import OMAStatements.S_mo_38424
import Mathlib

/-!
The two projections `Type × Type ⥤ Type` are logical (they are right adjoints, the power map is
the identity, sums are computed componentwise). Write `X0 = (Unit, Empty)`, `Y0 = (Empty, Unit)`.
A product `P` of the two projections has arrows to both, so `P X0` and `P Y0` are empty; then
`P (X0 + Y0)` is empty, while it receives a map from the nonempty `P (Unit, Unit)`.
A coproduct `C` receives arrows from both, so `C X0` and `C Y0` are nonempty; since `X0 + Y0`
is a retract of the terminal object, `C (X0 + Y0)` is a subsingleton, which contradicts the
injectivity of the comparison map from `C X0 ⊕ C Y0`.
-/

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_38424.main := by
  let L1 : Type ⥤ Type × Type :=
    { obj := fun X => (X, Empty)
      map := fun f => (f, 𝟙 Empty) }
  let L2 : Type ⥤ Type × Type :=
    { obj := fun X => (Empty, X)
      map := fun f => (𝟙 Empty, f) }
  have adj1 : L1 ⊣ CategoryTheory.Prod.fst Type Type :=
    { unit := { app := fun X => 𝟙 X }
      counit :=
        { app := fun Y => (𝟙 Y.1, TypeCat.ofHom (fun e : Empty => Empty.elim e))
          naturality := fun _ _ _ => CategoryTheory.Prod.hom_ext
            (ConcreteCategory.hom_ext _ _ (fun _ => rfl))
            (ConcreteCategory.hom_ext _ _ (fun e => Empty.elim e)) }
      left_triangle_components := fun _ => CategoryTheory.Prod.hom_ext
        (ConcreteCategory.hom_ext _ _ (fun _ => rfl))
        (ConcreteCategory.hom_ext _ _ (fun e => Empty.elim e))
      right_triangle_components := fun _ => ConcreteCategory.hom_ext _ _ (fun _ => rfl) }
  have adj2 : L2 ⊣ CategoryTheory.Prod.snd Type Type :=
    { unit := { app := fun X => 𝟙 X }
      counit :=
        { app := fun Y => (TypeCat.ofHom (fun e : Empty => Empty.elim e), 𝟙 Y.2)
          naturality := fun _ _ _ => CategoryTheory.Prod.hom_ext
            (ConcreteCategory.hom_ext _ _ (fun e => Empty.elim e))
            (ConcreteCategory.hom_ext _ _ (fun _ => rfl)) }
      left_triangle_components := fun _ => CategoryTheory.Prod.hom_ext
        (ConcreteCategory.hom_ext _ _ (fun e => Empty.elim e))
        (ConcreteCategory.hom_ext _ _ (fun _ => rfl))
      right_triangle_components := fun _ => ConcreteCategory.hom_ext _ _ (fun _ => rfl) }
  have hlog1 : OMA.S_mo_38424.Logical (CategoryTheory.Prod.fst Type Type) := by
    refine ⟨?_, fun X => ?_, fun X Y => ?_, ⟨()⟩, ?_⟩
    · have := adj1.rightAdjoint_preservesLimits
      infer_instance
    · have hpm : ∀ s, OMA.S_mo_38424.powerMap (CategoryTheory.Prod.fst Type Type) X s = s := by
        intro s
        ext x
        constructor
        · rintro ⟨r, rfl, rfl⟩
          exact r.2
        · intro hx
          exact Exists.intro (⟨(s, x), hx⟩ : OMA.S_mo_38424.mems X.1) ⟨rfl, rfl⟩
      exact ⟨fun s t h => by rwa [hpm, hpm] at h, fun s => ⟨s, hpm s⟩⟩
    · have h : ∀ z, Sum.elim ((CategoryTheory.Prod.fst Type Type).map (OMA.S_mo_38424.inl X Y))
          ((CategoryTheory.Prod.fst Type Type).map (OMA.S_mo_38424.inr X Y)) z = z := by
        rintro (a | a) <;> rfl
      exact ⟨fun a b hab => by rwa [h, h] at hab, fun z => ⟨z, h z⟩⟩
    · exact (inferInstance : Subsingleton Unit)
  have hlog2 : OMA.S_mo_38424.Logical (CategoryTheory.Prod.snd Type Type) := by
    refine ⟨?_, fun X => ?_, fun X Y => ?_, ⟨()⟩, ?_⟩
    · have := adj2.rightAdjoint_preservesLimits
      infer_instance
    · have hpm : ∀ s, OMA.S_mo_38424.powerMap (CategoryTheory.Prod.snd Type Type) X s = s := by
        intro s
        ext x
        constructor
        · rintro ⟨r, rfl, rfl⟩
          exact r.2
        · intro hx
          exact Exists.intro (⟨(s, x), hx⟩ : OMA.S_mo_38424.mems X.2) ⟨rfl, rfl⟩
      exact ⟨fun s t h => by rwa [hpm, hpm] at h, fun s => ⟨s, hpm s⟩⟩
    · have h : ∀ z, Sum.elim ((CategoryTheory.Prod.snd Type Type).map (OMA.S_mo_38424.inl X Y))
          ((CategoryTheory.Prod.snd Type Type).map (OMA.S_mo_38424.inr X Y)) z = z := by
        rintro (a | a) <;> rfl
      exact ⟨fun a b hab => by rwa [h, h] at hab, fun z => ⟨z, h z⟩⟩
    · exact (inferInstance : Subsingleton Unit)
  let M1 : OMA.S_mo_38424.Models := ⟨CategoryTheory.Prod.fst Type Type, hlog1⟩
  let M2 : OMA.S_mo_38424.Models := ⟨CategoryTheory.Prod.snd Type Type, hlog2⟩
  let X0 : OMA.S_mo_38424.E := (Unit, Empty)
  let Y0 : OMA.S_mo_38424.E := (Empty, Unit)
  let g : ((Unit, Unit) : OMA.S_mo_38424.E) ⟶ OMA.S_mo_38424.plus X0 Y0 :=
    (TypeCat.ofHom (fun _ => Sum.inl ()), TypeCat.ofHom (fun _ => Sum.inr ()))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let P := M1 ⨯ M2
    obtain ⟨-, -, hsum, ⟨u⟩, -⟩ := P.property
    have e1 : ∀ a : P.obj.obj X0, False :=
      fun a => Empty.elim ((Limits.prod.snd : P ⟶ M2).hom.app X0 a)
    have e2 : ∀ a : P.obj.obj Y0, False :=
      fun a => Empty.elim ((Limits.prod.fst : P ⟶ M1).hom.app Y0 a)
    obtain ⟨w, -⟩ := (hsum X0 Y0).2 (P.obj.map g u)
    rcases w with a | a
    · exact e1 a
    · exact e2 a
  · let C := M1 ⨿ M2
    obtain ⟨-, -, hsum, -, hsub⟩ := C.property
    let a : C.obj.obj X0 := (Limits.coprod.inl : M1 ⟶ C).hom.app X0 ()
    let b : C.obj.obj Y0 := (Limits.coprod.inr : M2 ⟶ C).hom.app Y0 ()
    let k : OMA.S_mo_38424.plus X0 Y0 ⟶ ((Unit, Unit) : OMA.S_mo_38424.E) :=
      (TypeCat.ofHom (fun _ => ()), TypeCat.ofHom (fun _ => ()))
    have hkg : k ≫ g = 𝟙 _ := by
      refine CategoryTheory.Prod.hom_ext (ConcreteCategory.hom_ext _ _ (fun x => ?_))
        (ConcreteCategory.hom_ext _ _ (fun x => ?_))
      · rcases x with ⟨⟩ | e
        · rfl
        · exact Empty.elim e
      · rcases x with e | ⟨⟩
        · exact Empty.elim e
        · rfl
    have hret : ∀ s : C.obj.obj (OMA.S_mo_38424.plus X0 Y0), C.obj.map g (C.obj.map k s) = s := by
      intro s
      rw [← Functor.map_comp_apply, hkg, Functor.map_id_apply]
    have hab : C.obj.map (OMA.S_mo_38424.inl X0 Y0) a = C.obj.map (OMA.S_mo_38424.inr X0 Y0) b :=
      calc C.obj.map (OMA.S_mo_38424.inl X0 Y0) a
          = C.obj.map g (C.obj.map k (C.obj.map (OMA.S_mo_38424.inl X0 Y0) a)) := (hret _).symm
        _ = C.obj.map g (C.obj.map k (C.obj.map (OMA.S_mo_38424.inr X0 Y0) b)) :=
          congrArg _ (@Subsingleton.elim _ hsub _ _)
        _ = C.obj.map (OMA.S_mo_38424.inr X0 Y0) b := hret _
    have hi := (hsum X0 Y0).1
    exact Sum.inl_ne_inr (@hi (Sum.inl a) (Sum.inr b) hab)
