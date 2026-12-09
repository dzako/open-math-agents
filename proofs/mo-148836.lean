import OMAStatements.S_mo_148836

/-!
# Proof of MathOverflow 148836

For a small category `C`, let `KaroubiEnvelope C` be the full subcategory of `Cᵒᵖ ⥤ Type u`
spanning retracts of representable presheaves `yoneda.obj c`, and let `toK : C ⥤ KaroubiEnvelope C`
be the restricted Yoneda embedding.
We construct an equivalence `((KaroubiEnvelope C)ᵒᵖ ⥤ Type u) ≌ (Cᵒᵖ ⥤ Type u)` using:
* `ext F`, mapping `X : (KaroubiEnvelope C)ᵒᵖ` to `X.unop.obj ⟶ F`, and
* `res G := toK.op ⋙ G`.
Here `res (ext F) ≅ F` is given by `yonedaEquiv`, while `G ≅ ext (res G)` sends
`x : G.obj X` to `p ↦ G.map { hom := yonedaEquiv.symm p }.op x`, whose inverse at `X`
is extracted from any chosen retraction `X.unop.obj ⟶ yoneda.obj c₀ ⟶ X.unop.obj`.
-/

namespace OMA.P148836

open CategoryTheory

universe u

abbrev toK (C : Type u) [SmallCategory C] : C ⥤ OMA.S_mo_148836.KaroubiEnvelope C where
  obj c := ⟨yoneda.obj c, ⟨c, ⟨Retract.refl _⟩⟩⟩
  map f := { hom := yoneda.map f }
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

abbrev res (C : Type u) [SmallCategory C] :
    ((OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ ⥤ Type u) ⥤ (Cᵒᵖ ⥤ Type u) where
  obj G := (toK C).op ⋙ G
  map η := Functor.whiskerLeft (toK C).op η

abbrev ext (C : Type u) [SmallCategory C] :
    (Cᵒᵖ ⥤ Type u) ⥤ ((OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ ⥤ Type u) where
  obj F :=
    { obj := fun X => X.unop.obj ⟶ F
      map := fun f => TypeCat.ofHom (fun α => f.unop.hom ≫ α)
      map_id := fun _ => by
        ext α
        simp
      map_comp := fun _ _ => by
        ext α
        simp }
  map η :=
    { app := fun _ => TypeCat.ofHom (fun α => α ≫ η) }

private lemma yonedaEquiv_comp_left {C : Type u} [SmallCategory C] {X Y : C}
    {F : Cᵒᵖ ⥤ Type u} (f : X ⟶ Y) (x : F.obj (Opposite.op Y)) :
    yoneda.map f ≫ yonedaEquiv.symm x = yonedaEquiv.symm (F.map f.op x) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv.apply_symm_apply]
  change (yonedaEquiv.symm x).app (Opposite.op X) (𝟙 X ≫ f) = F.map f.op x
  rw [Category.id_comp]
  have hnat := ConcreteCategory.congr_hom ((yonedaEquiv.symm x).naturality f.op) (𝟙 Y)
  have hL : ((yoneda.obj Y).map f.op ≫ (yonedaEquiv.symm x).app (Opposite.op X)) (𝟙 Y) =
      (yonedaEquiv.symm x).app (Opposite.op X) f := by
    change (yonedaEquiv.symm x).app (Opposite.op X) (f ≫ 𝟙 Y) = _
    rw [Category.comp_id]
  have hR : ((yonedaEquiv.symm x).app (Opposite.op Y) ≫ F.map f.op) (𝟙 Y) = F.map f.op x := by
    change F.map f.op ((yonedaEquiv.symm x).app (Opposite.op Y) (𝟙 Y)) = _
    have happ : (yonedaEquiv.symm x).app (Opposite.op Y) (𝟙 Y) = x := by
      rw [← yonedaEquiv_apply, yonedaEquiv.apply_symm_apply]
    rw [happ]
  rw [← hL, hnat, hR]

private lemma yonedaEquiv_comp_right {C : Type u} [SmallCategory C] {X : C}
    {F F' : Cᵒᵖ ⥤ Type u} (x : F.obj (Opposite.op X)) (η : F ⟶ F') :
    yonedaEquiv.symm x ≫ η = yonedaEquiv.symm (η.app (Opposite.op X) x) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv.apply_symm_apply, yonedaEquiv_apply]
  change η.app (Opposite.op X) ((yonedaEquiv.symm x).app (Opposite.op X) (𝟙 X)) = _
  rw [← yonedaEquiv_apply, yonedaEquiv.apply_symm_apply]

noncomputable def unitIso (C : Type u) [SmallCategory C] :
    𝟭 (Cᵒᵖ ⥤ Type u) ≅ ext C ⋙ res C :=
  NatIso.ofComponents
    (fun F => NatIso.ofComponents
      (fun c => match c with
        | .op c₀ => (yonedaEquiv : (yoneda.obj c₀ ⟶ F) ≃ F.obj (.op c₀)).symm.toIso)
      (fun {c d} f => by
        cases c
        cases d
        ext x
        change yonedaEquiv.symm (F.map f x) = yoneda.map f.unop ≫ yonedaEquiv.symm x
        exact (yonedaEquiv_comp_left f.unop x).symm))
    (fun {F F'} η => by
      apply NatTrans.ext
      funext c
      cases c
      ext x
      change yonedaEquiv.symm (η.app (.op _) x) = yonedaEquiv.symm x ≫ η
      exact (yonedaEquiv_comp_right x η).symm)

noncomputable def phi (C : Type u) [SmallCategory C]
    (G : (OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ ⥤ Type u) :
    G ⟶ (ext C).obj ((res C).obj G) where
  app X := TypeCat.ofHom fun x =>
    { app := fun c => TypeCat.ofHom fun p =>
        G.map (Quiver.Hom.op ({ hom := yonedaEquiv.symm p } :
          (toK C).obj c.unop ⟶ X.unop)) x
      naturality := fun {c d} f => by
        ext p
        change G.map (Quiver.Hom.op ({ hom := yonedaEquiv.symm (X.unop.obj.map f p) } :
            (toK C).obj d.unop ⟶ X.unop)) x =
          (G.map (Quiver.Hom.op ({ hom := yonedaEquiv.symm p } :
              (toK C).obj c.unop ⟶ X.unop)) ≫
            G.map (Quiver.Hom.op ((toK C).map f.unop))) x
        rw [← G.map_comp]
        apply congrArg (fun k : (toK C).obj d.unop ⟶ X.unop => G.map (Quiver.Hom.op k) x)
        have heq : yonedaEquiv.symm (X.unop.obj.map f p) = yoneda.map f.unop ≫ yonedaEquiv.symm p :=
          (yonedaEquiv_comp_left f.unop p).symm
        ext
        simp [heq] }
  naturality := fun {X Y} g => by
    ext x c p
    change (G.map g ≫ G.map (Quiver.Hom.op ({ hom := yonedaEquiv.symm p } :
        (toK C).obj c.unop ⟶ Y.unop))) x =
      G.map (Quiver.Hom.op ({ hom := yonedaEquiv.symm (g.unop.hom.app c p) } :
        (toK C).obj c.unop ⟶ X.unop)) x
    rw [← G.map_comp]
    apply congrArg (fun k : (toK C).obj c.unop ⟶ X.unop => G.map (Quiver.Hom.op k) x)
    have heq : yonedaEquiv.symm (g.unop.hom.app c p) = yonedaEquiv.symm p ≫ g.unop.hom := by
      cases c
      exact (yonedaEquiv_comp_right p g.unop.hom).symm
    ext
    simp [heq]

noncomputable def psiApp (C : Type u) [SmallCategory C]
    (G : (OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ ⥤ Type u)
    (X : (OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ) :
    ((ext C).obj ((res C).obj G)).obj X ⟶ G.obj X :=
  let c₀ := X.unop.property.choose
  let ret : Retract X.unop.obj (yoneda.obj c₀) := X.unop.property.choose_spec.some
  TypeCat.ofHom fun α =>
    G.map (Quiver.Hom.op ({ hom := ret.i } : X.unop ⟶ (toK C).obj c₀))
      (α.app (Opposite.op c₀) (yonedaEquiv ret.r))

private lemma psiApp_phi (C : Type u) [SmallCategory C]
    (G : (OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ ⥤ Type u)
    (X : (OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ) (x : G.obj X) :
    psiApp C G X ((phi C G).app X x) = x := by
  let c₀ := X.unop.property.choose
  let ret : Retract X.unop.obj (yoneda.obj c₀) := X.unop.property.choose_spec.some
  change (G.map (Quiver.Hom.op ({ hom := yonedaEquiv.symm (yonedaEquiv ret.r) } :
        (toK C).obj c₀ ⟶ X.unop)) ≫
      G.map (Quiver.Hom.op ({ hom := ret.i } : X.unop ⟶ (toK C).obj c₀))) x = x
  rw [← G.map_comp]
  have hid : (({ hom := ret.i } : X.unop ⟶ (toK C).obj c₀) ≫
      ({ hom := yonedaEquiv.symm (yonedaEquiv ret.r) } :
        (toK C).obj c₀ ⟶ X.unop)) = 𝟙 X.unop := by
    ext
    simp
  have hid_op : Quiver.Hom.op ({ hom := yonedaEquiv.symm (yonedaEquiv ret.r) } :
        (toK C).obj c₀ ⟶ X.unop) ≫
      Quiver.Hom.op ({ hom := ret.i } : X.unop ⟶ (toK C).obj c₀) = 𝟙 X := by
    change Quiver.Hom.op (({ hom := ret.i } : X.unop ⟶ (toK C).obj c₀) ≫
      ({ hom := yonedaEquiv.symm (yonedaEquiv ret.r) } : (toK C).obj c₀ ⟶ X.unop)) =
      Quiver.Hom.op (𝟙 X.unop)
    rw [hid, op_id]
  rw [hid_op, G.map_id]
  rfl

private lemma phi_psiApp (C : Type u) [SmallCategory C]
    (G : (OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ ⥤ Type u)
    (X : (OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ)
    (α : ((ext C).obj ((res C).obj G)).obj X) :
    (phi C G).app X (psiApp C G X α) = α := by
  apply NatTrans.ext
  funext c
  ext p
  let c₀ := X.unop.property.choose
  let ret : Retract X.unop.obj (yoneda.obj c₀) := X.unop.property.choose_spec.some
  change (G.map (Quiver.Hom.op ({ hom := ret.i } : X.unop ⟶ (toK C).obj c₀)) ≫
      G.map (Quiver.Hom.op ({ hom := yonedaEquiv.symm p } :
        (toK C).obj c.unop ⟶ X.unop))) (α.app (Opposite.op c₀) (yonedaEquiv ret.r)) = α.app c p
  rw [← G.map_comp]
  let g : c.unop ⟶ c₀ := yonedaEquiv (yonedaEquiv.symm p ≫ ret.i)
  have hg : yoneda.map g = yonedaEquiv.symm p ≫ ret.i := by
    apply yonedaEquiv.injective
    change yonedaEquiv (yoneda.map g) = g
    rw [yonedaEquiv_apply]
    exact Category.id_comp g
  have hmap : Quiver.Hom.op ({ hom := ret.i } : X.unop ⟶ (toK C).obj c₀) ≫
      Quiver.Hom.op ({ hom := yonedaEquiv.symm p } :
        (toK C).obj c.unop ⟶ X.unop) = Quiver.Hom.op ((toK C).map g) := by
    change Quiver.Hom.op (({ hom := yonedaEquiv.symm p } :
        (toK C).obj c.unop ⟶ X.unop) ≫
      ({ hom := ret.i } : X.unop ⟶ (toK C).obj c₀)) = Quiver.Hom.op ((toK C).map g)
    congr 1
    ext
    simp [← hg]
  rw [hmap]
  have hnat := ConcreteCategory.congr_hom (α.naturality (Quiver.Hom.op g)) (yonedaEquiv ret.r)
  have hp : X.unop.obj.map g.op (yonedaEquiv ret.r) = p := by
    apply yonedaEquiv.symm.injective
    rw [← yonedaEquiv_comp_left g (yonedaEquiv ret.r), yonedaEquiv.symm_apply_apply, hg,
      Category.assoc, ret.retract, Category.comp_id]
  cases c
  change ((α.app (Opposite.op c₀)) ≫ ((res C).obj G).map g.op) (yonedaEquiv ret.r) =
    α.app (Opposite.op _) p
  rw [← hnat]
  change α.app (Opposite.op _) (X.unop.obj.map g.op (yonedaEquiv ret.r)) = α.app (Opposite.op _) p
  rw [hp]

noncomputable def isoObj (C : Type u) [SmallCategory C]
    (G : (OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ ⥤ Type u) :
    G ≅ (ext C).obj ((res C).obj G) :=
  NatIso.ofComponents
    (fun X =>
      { hom := (phi C G).app X
        inv := psiApp C G X
        hom_inv_id := by ext x; exact psiApp_phi C G X x
        inv_hom_id := by
          ext α c p
          change ((phi C G).app X (psiApp C G X α)).app c p = α.app c p
          rw [phi_psiApp C G X α] })
    (fun {X Y} f => (phi C G).naturality f)

private lemma phi_natural (C : Type u) [SmallCategory C]
    {G G' : (OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ ⥤ Type u} (η : G ⟶ G') :
    η ≫ phi C G' = phi C G ≫ (ext C).map ((res C).map η) := by
  ext X x c p
  exact (ConcreteCategory.congr_hom
    (η.naturality (Quiver.Hom.op ({ hom := yonedaEquiv.symm p } :
      (toK C).obj c.unop ⟶ X.unop))) x).symm

noncomputable def counitIso (C : Type u) [SmallCategory C] :
    res C ⋙ ext C ≅ 𝟭 ((OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ ⥤ Type u) :=
  (NatIso.ofComponents (isoObj C) (fun η => phi_natural C η)).symm

noncomputable def equivFunctor (C : Type u) [SmallCategory C] :
    ((OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ ⥤ Type u) ≌ (Cᵒᵖ ⥤ Type u) :=
  ({ functor := ext C
     inverse := res C
     unitIso := unitIso C
     counitIso := counitIso C
     functor_unitIso_comp := fun H => by
       have hcomp : (ext C).map ((unitIso C).hom.app H) = phi C ((ext C).obj H) := by
         ext X α c p
         cases c with
         | op c₀ =>
           change yonedaEquiv.symm (α.app (Opposite.op c₀) p) = yonedaEquiv.symm p ≫ α
           exact (yonedaEquiv_comp_right p α).symm
       have hinv : (counitIso C).hom.app ((ext C).obj H) = (isoObj C ((ext C).obj H)).inv := rfl
       rw [hinv, hcomp]
       exact (isoObj C ((ext C).obj H)).hom_inv_id } :
    (Cᵒᵖ ⥤ Type u) ≌ ((OMA.S_mo_148836.KaroubiEnvelope C)ᵒᵖ ⥤ Type u)).symm

end OMA.P148836

theorem OMA.solution : type_of% @OMA.S_mo_148836.main :=
  fun C _ => ⟨OMA.P148836.equivFunctor C⟩
