import OMAStatements.S_mo_281511
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Proof of mo-281511

Credit: @Andyi955

We prove that in any simplicially enriched category `C` equipped with a compatible simplicial
tensoring `T : SimplicialTensoring C` (with no cotensoring hypothesis needed), the composition
`T.diamondComp` constructed from the tensoring and underlying 0-categorical composition
coincides with the enriched simplicial composition `sHomComp`.
-/

namespace OMA.S_mo_281511_Proof

open CategoryTheory Category Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SimplicialCategory OMA.S_mo_281511

universe u v

section SSetHelpers

private lemma eHomEquiv_comp_left {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet (f ≫ g) = eHomEquiv SSet f ≫ eHomWhiskerLeft SSet X g := by
  rw [eHomEquiv_comp]
  dsimp [eHomWhiskerLeft]
  rw [tensorHom_def]
  have hunit : (λ_ (𝟙_ SSet.{v})).inv ≫ (eHomEquiv SSet f ▷ 𝟙_ SSet.{v}) =
      eHomEquiv SSet f ≫ (ρ_ (X ⟶[SSet] Y)).inv := by
    apply CartesianMonoidalCategory.hom_ext <;> (ext Δ ⟨⟩; rfl)
  rw [← Category.assoc, ← Category.assoc, hunit, Category.assoc, Category.assoc]

private lemma eHomEquiv_comp_right {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet (f ≫ g) = eHomEquiv SSet g ≫ eHomWhiskerRight SSet f Z := by
  rw [eHomEquiv_comp]
  dsimp [eHomWhiskerRight]
  rw [tensorHom_def']
  have hunit : (λ_ (𝟙_ SSet.{v})).inv ≫ (𝟙_ SSet.{v} ◁ eHomEquiv SSet g) =
      eHomEquiv SSet g ≫ (λ_ (Y ⟶[SSet] Z)).inv := by
    apply CartesianMonoidalCategory.hom_ext <;> (ext Δ ⟨⟩; rfl)
  rw [← Category.assoc, ← Category.assoc, hunit, Category.assoc, Category.assoc]

private lemma postComp_app_app_apply {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : SSet.{v}) (X Y Z : C)
    (Δ : SimplexCategoryᵒᵖ) (a : (sHom K (sHom X Y)).obj Δ) (g : (sHom Y Z).obj Δ)
    (d : SimplexCategoryᵒᵖ) (b : Δ ⟶ d) (x : K.obj d) :
    ((((postComp K X Y Z).app Δ) (a, g)).app d b) x =
      ((sHomComp X Y Z).app d) ((a.app d b) x, (sHom Y Z).map b g) := by
  change ((sHomComp X Y Z).app d)
    (((((sHom K (sHom X Y)).map b a).app d (𝟙 d)) x), (sHom Y Z).map b g) = _
  congr 2
  change (a.app d (b ≫ 𝟙 d)) x = (a.app d b) x
  rw [Category.comp_id]

end SSetHelpers

section TensoringLemmas

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (T : SimplicialTensoring C)

private lemma homIso_natural_right_zero (X : C) (K : SSet.{v}) {Y Z : C} (g : Y ⟶ Z) :
    eHomWhiskerLeft SSet ((T.tensor.obj X).obj K) g ≫ (T.homIso X K Z).hom =
      (T.homIso X K Y).hom ≫ eHomWhiskerLeft SSet K (eHomWhiskerLeft SSet X g) := by
  have hlhs : eHomWhiskerLeft SSet ((T.tensor.obj X).obj K) g ≫ (T.homIso X K Z).hom =
      (T.homIso X K Y).hom ≫ (ρ_ (sHom K (sHom X Y))).inv ≫
        (sHom K (sHom X Y) ◁ eHomEquiv SSet g) ≫ postComp K X Y Z := by
    dsimp [eHomWhiskerLeft]
    rw [Category.assoc, Category.assoc, T.homIso_natural_right]
    have hcomm :
        (ρ_ (sHom ((T.tensor.obj X).obj K) Y)).inv ≫
          (sHom ((T.tensor.obj X).obj K) Y ◁ eHomEquiv SSet g) ≫
          ((T.homIso X K Y).hom ▷ sHom Y Z) =
        (T.homIso X K Y).hom ≫ (ρ_ (sHom K (sHom X Y))).inv ≫
          (sHom K (sHom X Y) ◁ eHomEquiv SSet g) := by
      apply CartesianMonoidalCategory.hom_ext <;> (ext Δ x; rfl)
    calc
      (ρ_ (sHom ((T.tensor.obj X).obj K) Y)).inv ≫
          (sHom ((T.tensor.obj X).obj K) Y ◁ eHomEquiv SSet g) ≫
          ((T.homIso X K Y).hom ▷ sHom Y Z) ≫ postComp K X Y Z
        = ((ρ_ (sHom ((T.tensor.obj X).obj K) Y)).inv ≫
            (sHom ((T.tensor.obj X).obj K) Y ◁ eHomEquiv SSet g) ≫
            ((T.homIso X K Y).hom ▷ sHom Y Z)) ≫ postComp K X Y Z := by
            simp only [Category.assoc]
      _ = ((T.homIso X K Y).hom ≫ (ρ_ (sHom K (sHom X Y))).inv ≫
            (sHom K (sHom X Y) ◁ eHomEquiv SSet g)) ≫ postComp K X Y Z := by
            rw [hcomm]
      _ = _ := by simp only [Category.assoc]
  rw [hlhs]
  congr 1
  ext Δ a
  apply Functor.functorHom_ext
  intro d b
  ext x
  change ((((postComp K X Y Z).app Δ) (a, (eHomEquiv SSet g).app Δ PUnit.unit)).app d b) x =
    ((sHomComp X Y Z).app d) ((a.app d b) x, (eHomEquiv SSet g).app d PUnit.unit)
  rw [postComp_app_app_apply]
  congr 2
  exact (ConcreteCategory.congr_hom ((eHomEquiv SSet g).naturality b) PUnit.unit).symm

private lemma tensorAdjEquiv_natural_right {X Y Z : C} (K : SSet.{v})
    (h : (T.tensor.obj X).obj K ⟶ Y) (g : Y ⟶ Z) :
    T.tensorAdjEquiv X K Z (h ≫ g) =
      T.tensorAdjEquiv X K Y h ≫ eHomWhiskerLeft SSet X g := by
  apply (eHomEquiv SSet).injective
  dsimp [SimplicialTensoring.tensorAdjEquiv]
  simp only [Equiv.apply_symm_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
  rw [eHomEquiv_comp_left, Category.assoc, homIso_natural_right_zero]
  rw [eHomEquiv_comp_left]
  simp only [Equiv.apply_symm_apply]
  rfl

private lemma tensorAdjEquiv_natural_left {X X' Y : C} (f : X ⟶ X') (K : SSet.{v})
    (h : (T.tensor.obj X').obj K ⟶ Y) :
    T.tensorAdjEquiv X K Y ((T.tensor.map f).app K ≫ h) =
      T.tensorAdjEquiv X' K Y h ≫ eHomWhiskerRight SSet f Y := by
  apply (eHomEquiv SSet).injective
  dsimp [SimplicialTensoring.tensorAdjEquiv]
  simp only [Equiv.apply_symm_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
  rw [eHomEquiv_comp_right, Category.assoc, T.homIso_natural_left]
  rw [eHomEquiv_comp_left]
  simp only [Equiv.apply_symm_apply]
  rfl

private lemma tensorAdjEquiv_natural_middle {X Y : C} {K K' : SSet.{v}} (φ : K ⟶ K')
    (h : (T.tensor.obj X).obj K' ⟶ Y) :
    T.tensorAdjEquiv X K Y ((T.tensor.obj X).map φ ≫ h) =
      φ ≫ T.tensorAdjEquiv X K' Y h := by
  apply (eHomEquiv SSet).injective
  dsimp [SimplicialTensoring.tensorAdjEquiv]
  simp only [Equiv.apply_symm_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
  rw [eHomEquiv_comp_right, Category.assoc, T.homIso_natural_middle]
  rw [eHomEquiv_comp_right]
  simp only [Equiv.apply_symm_apply]
  rfl

private lemma tensorAdjEquiv_assocHomEquiv (X : C) (K L : SSet.{v}) (W : C)
    (h : (T.tensor.obj ((T.tensor.obj X).obj K)).obj L ⟶ W) :
    T.tensorAdjEquiv X (K ⊗ L) W (T.assocHomEquiv X K L W h) =
      ((ihom.adjunction K).homEquiv L (sHom X W)).symm
        (T.tensorAdjEquiv ((T.tensor.obj X).obj K) L W h ≫ (T.homIso X K W).hom) := by
  change T.tensorAdjEquiv X (K ⊗ L) W
    ((T.tensorAdjEquiv X (K ⊗ L) W).symm
      (((ihom.adjunction K).homEquiv L (sHom X W)).symm
        (𝟙 L ≫ T.tensorAdjEquiv ((T.tensor.obj X).obj K) L W h ≫ (T.homIso X K W).hom))) = _
  rw [Equiv.apply_symm_apply, Category.id_comp]

private lemma assocHom_comp_eq (X : C) (K L : SSet.{v}) {W : C}
    (h : (T.tensor.obj ((T.tensor.obj X).obj K)).obj L ⟶ W) :
    T.assocHom X K L ≫ h = T.assocHomEquiv X K L W h := by
  apply (T.tensorAdjEquiv X (K ⊗ L) W).injective
  rw [tensorAdjEquiv_natural_right]
  rw [SimplicialTensoring.assocHom, tensorAdjEquiv_assocHomEquiv, tensorAdjEquiv_assocHomEquiv]
  have hmid :
      (T.tensorAdjEquiv ((T.tensor.obj X).obj K) L
          ((T.tensor.obj ((T.tensor.obj X).obj K)).obj L) (𝟙 _) ≫
        (T.homIso X K ((T.tensor.obj ((T.tensor.obj X).obj K)).obj L)).hom) ≫
        eHomWhiskerLeft SSet K (eHomWhiskerLeft SSet X h) =
      T.tensorAdjEquiv ((T.tensor.obj X).obj K) L W h ≫ (T.homIso X K W).hom := by
    rw [Category.assoc, ← homIso_natural_right_zero, ← Category.assoc,
      ← tensorAdjEquiv_natural_right, Category.id_comp]
  ext Δ ⟨x, y⟩
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hmid Δ) y
  have h2 := Functor.HomObj.congr_app h1 Δ (𝟙 Δ)
  exact ConcreteCategory.congr_hom h2 x

private lemma tensorAdjEquiv_diamond {X Y Z : C} (K : SSet.{v})
    (fHat : K ⟶ sHom X Y) (gHat : K ⟶ sHom Y Z) :
    T.tensorAdjEquiv X K Z
      ((T.tensor.obj X).map (lift (𝟙 K) (𝟙 K)) ≫
        T.assocHom X K K ≫
        (T.tensor.map ((T.tensorAdjEquiv X K Y).symm fHat)).app K ≫
        (T.tensorAdjEquiv Y K Z).symm gHat) =
      lift (𝟙 K) (𝟙 K) ≫ (fHat ⊗ₘ gHat) ≫ sHomComp X Y Z := by
  set f' := (T.tensorAdjEquiv X K Y).symm fHat
  set g' := (T.tensorAdjEquiv Y K Z).symm gHat
  rw [tensorAdjEquiv_natural_middle]
  congr 1
  rw [assocHom_comp_eq, tensorAdjEquiv_assocHomEquiv]
  rw [tensorAdjEquiv_natural_left]
  have hg : T.tensorAdjEquiv Y K Z g' = gHat := Equiv.apply_symm_apply _ _
  rw [hg]
  have hf : eHomEquiv SSet f' ≫ (T.homIso X K Y).hom = eHomEquiv SSet fHat := by
    have h1 : T.tensorAdjEquiv X K Y f' = fHat := Equiv.apply_symm_apply _ _
    have h2 := congrArg (eHomEquiv SSet) h1
    dsimp [SimplicialTensoring.tensorAdjEquiv] at h2
    simpa only [Equiv.apply_symm_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp] using h2
  have harg : (gHat ≫ eHomWhiskerRight SSet f' Z) ≫ (T.homIso X K Z).hom =
      gHat ≫ (λ_ (sHom Y Z)).inv ≫ (eHomEquiv SSet fHat ▷ sHom Y Z) ≫ postComp K X Y Z := by
    dsimp [eHomWhiskerRight]
    rw [Category.assoc, Category.assoc, Category.assoc, T.homIso_natural_right,
      ← comp_whiskerRight_assoc, hf]
  ext Δ ⟨x, y⟩
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app harg Δ) y
  have h2 := Functor.HomObj.congr_app h1 Δ (𝟙 Δ)
  have h3 := ConcreteCategory.congr_hom h2 x
  refine h3.trans ?_
  change ((((postComp K X Y Z).app Δ) ((eHomEquiv SSet fHat).app Δ PUnit.unit, gHat.app Δ y)).app Δ
      (𝟙 Δ)) x = ((sHomComp X Y Z).app Δ) (fHat.app Δ x, gHat.app Δ y)
  rw [postComp_app_app_apply]
  congr 1
  exact Prod.ext rfl (Functor.map_id_apply (sHom Y Z) Δ (gHat.app Δ y))

end TensoringLemmas

end OMA.S_mo_281511_Proof

theorem OMA.solution : type_of% @OMA.S_mo_281511.main := by
  intro C _ _ T X Y Z n f g
  open CategoryTheory Category Simplicial MonoidalCategory CartesianMonoidalCategory
    Opposite SimplicialCategory in
  dsimp [OMA.S_mo_281511.SimplicialTensoring.diamondComp,
    OMA.S_mo_281511.SimplicialTensoring.simplexEquiv]
  rw [OMA.S_mo_281511_Proof.tensorAdjEquiv_diamond]
  rw [SSet.yonedaEquiv_comp]
  change ((sHomComp X Y Z).app (op ⦋n⦌))
    (((SSet.yonedaEquiv.symm f ⊗ₘ SSet.yonedaEquiv.symm g).app (op ⦋n⦌))
      (SSet.yonedaEquiv (lift (𝟙 Δ[n]) (𝟙 Δ[n])))) = _
  congr 1
  exact Prod.ext (SSet.yonedaEquiv_symm_app_id f) (SSet.yonedaEquiv_symm_app_id g)
