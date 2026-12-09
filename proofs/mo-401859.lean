import OMAStatements.S_mo_401859
open OMA.S_mo_401859
open CategoryTheory CategoryTheory.Limits

namespace Mo401859

def SpaceObject := Bool

def zeroObject : SpaceObject := false

def infiniteObject : SpaceObject := true

def index (x : SpaceObject) : Type :=
  if (show Bool from x) then ℕ else Empty

abbrev space (x : SpaceObject) := index x → ℤ

instance : SmallCategory SpaceObject where
  Hom x y := space x →ₗ[ℤ] space y
  id _ := LinearMap.id
  comp f g := g.comp f

instance : Preadditive SpaceObject where
  homGroup x y := inferInstanceAs (AddCommGroup (space x →ₗ[ℤ] space y))
  add_comp P Q R f g h := by
    change (space P →ₗ[ℤ] space Q) at f g
    change (space Q →ₗ[ℤ] space R) at h
    change h.comp (f + g) = h.comp f + h.comp g
    apply LinearMap.ext
    intro x
    simp
  comp_add P Q R f g h := by
    change (space P →ₗ[ℤ] space Q) at f
    change (space Q →ₗ[ℤ] space R) at g h
    change (g + h).comp f = g.comp f + h.comp f
    rfl

instance : IsEmpty (index zeroObject) := inferInstanceAs (IsEmpty Empty)

lemma zeroSpaceSubsingleton : Subsingleton (space zeroObject) :=
  ⟨fun f g => funext fun i => isEmptyElim i⟩

lemma fromZero {x : SpaceObject} (f : zeroObject ⟶ x) : f = 0 := by
  letI := zeroSpaceSubsingleton
  change (space zeroObject →ₗ[ℤ] space x) at f
  change f = 0
  apply LinearMap.ext
  intro u
  change f u = 0
  rw [Subsingleton.elim u 0, map_zero]

lemma toZero {x : SpaceObject} (f : x ⟶ zeroObject) : f = 0 := by
  letI := zeroSpaceSubsingleton
  change (f : space x →ₗ[ℤ] space zeroObject) = 0
  exact LinearMap.ext fun _ => Subsingleton.elim _ _

instance : HasZeroObject SpaceObject :=
  ⟨⟨zeroObject, ⟨fun _ => ⟨⟨⟨0⟩, fromZero⟩⟩, fun _ => ⟨⟨⟨0⟩, toZero⟩⟩⟩⟩⟩

def sumObject (x y : SpaceObject) : SpaceObject :=
  (show Bool from x) || (show Bool from y)

def indexSum (x y : Bool) : index x ⊕ index y ≃ index (sumObject x y) := by
  cases x <;> cases y
  · exact Equiv.sumEmpty Empty Empty
  · exact Equiv.emptySum Empty ℕ
  · exact Equiv.sumEmpty ℕ Empty
  · exact Equiv.natSumNatEquivNat

def split (x y : SpaceObject) :
    space (sumObject x y) ≃ₗ[ℤ] space x × space y :=
  (LinearEquiv.funCongrLeft ℤ ℤ (indexSum x y)).trans
    (LinearEquiv.sumArrowLequivProdArrow (index x) (index y) ℤ ℤ)

def sumBicone (x y : SpaceObject) : BinaryBicone x y where
  pt := sumObject x y
  fst := (LinearMap.fst ℤ (space x) (space y)).comp (split x y).toLinearMap
  snd := (LinearMap.snd ℤ (space x) (space y)).comp (split x y).toLinearMap
  inl := (split x y).symm.toLinearMap.comp (LinearMap.inl ℤ (space x) (space y))
  inr := (split x y).symm.toLinearMap.comp (LinearMap.inr ℤ (space x) (space y))
  inl_fst := by
    apply LinearMap.ext
    intro u
    change ((split x y) ((split x y).symm (u, 0))).1 = u
    simp
  inl_snd := by
    apply LinearMap.ext
    intro u
    change ((split x y) ((split x y).symm (u, 0))).2 = 0
    simp
  inr_fst := by
    apply LinearMap.ext
    intro u
    change ((split x y) ((split x y).symm (0, u))).1 = 0
    simp
  inr_snd := by
    apply LinearMap.ext
    intro u
    change ((split x y) ((split x y).symm (0, u))).2 = u
    simp

lemma sumTotal (x y : SpaceObject) :
    (sumBicone x y).fst ≫ (sumBicone x y).inl +
      (sumBicone x y).snd ≫ (sumBicone x y).inr = 𝟙 (sumBicone x y).pt := by
  apply LinearMap.ext
  intro u
  change (split x y).symm ((split x y u).1, 0) +
    (split x y).symm (0, (split x y u).2) = u
  rw [← map_add]
  simpa using (split x y).symm_apply_apply u

instance : HasBinaryBiproducts SpaceObject :=
  ⟨fun x y => ⟨⟨sumBicone x y, isBinaryBilimitOfTotal _ (sumTotal x y)⟩⟩⟩

instance : HasFiniteBiproducts SpaceObject := by
  letI : HasFiniteProducts SpaceObject := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

def ZeroCategory := InducedCategory SpaceObject (fun _ : PUnit.{1} => zeroObject)

instance : SmallCategory ZeroCategory :=
  inferInstanceAs (SmallCategory (InducedCategory SpaceObject (fun _ : PUnit.{1} => zeroObject)))

def inclusion : ZeroCategory ⥤ SpaceObject :=
  inducedFunctor (fun _ : PUnit.{1} => zeroObject)

def inclusionFF : inclusion.FullyFaithful where
  preimage := InducedCategory.homMk
  map_preimage := by intros; rfl
  preimage_map := by intros; rfl

instance : inclusion.Full := inclusionFF.full

instance : inclusion.Faithful := inclusionFF.faithful

instance : Preadditive ZeroCategory :=
  Preadditive.ofFullyFaithful inclusionFF

instance : inclusion.Additive where
  map_add := by
    intro X Y f g
    exact (fromZero (inclusion.map (f + g))).trans
      (fromZero (inclusion.map f + inclusion.map g)).symm

def zeroPoint : ZeroCategory := PUnit.unit

instance : Subsingleton ZeroCategory := inferInstanceAs (Subsingleton PUnit.{1})

lemma zeroHom {x y : ZeroCategory} (f g : x ⟶ y) : f = g := by
  apply inclusion.map_injective
  exact (fromZero (inclusion.map f)).trans (fromZero (inclusion.map g)).symm

instance : HasZeroObject ZeroCategory :=
  ⟨⟨zeroPoint, ⟨fun _ => ⟨⟨⟨0⟩, fun f => zeroHom f 0⟩⟩,
    fun _ => ⟨⟨⟨0⟩, fun f => zeroHom f 0⟩⟩⟩⟩⟩

instance : HasBinaryBiproducts ZeroCategory := by
  refine ⟨fun x y => ?_⟩
  let b : BinaryBicone x y :=
    ⟨zeroPoint, 0, 0, 0, 0, zeroHom _ _, zeroHom _ _, zeroHom _ _, zeroHom _ _⟩
  exact ⟨⟨b, isBinaryBilimitOfTotal b (zeroHom _ _)⟩⟩

instance : HasFiniteBiproducts ZeroCategory := by
  letI : HasFiniteProducts ZeroCategory := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

def complex : ChainComplex SpaceObject ℤ where
  X _ := infiniteObject
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

lemma nonzeroIdentity : 𝟙 infiniteObject ≠ (0 : infiniteObject ⟶ infiniteObject) := by
  intro h
  change (LinearMap.id : space infiniteObject →ₗ[ℤ] space infiniteObject) = 0 at h
  have hh := DFunLike.congr_fun h (fun _ => 1)
  have he := congrFun hh (0 : ℕ)
  change (1 : ℤ) = 0 at he
  exact one_ne_zero he

noncomputable def absorbs (x : SpaceObject) : x ⊞ infiniteObject ≅ infiniteObject := by
  have h : sumObject x infiniteObject = infiniteObject := by
    exact Bool.or_true x
  let d := getBinaryBiproductData x infiniteObject
  exact (IsLimit.conePointUniqueUpToIso d.isBilimit.isLimit
    (isBinaryBilimitOfTotal _ (sumTotal x infiniteObject)).isLimit).trans (eqToIso h)

end Mo401859

open Mo401859

theorem OMA.solution : type_of% @OMA.S_mo_401859.main := by
  refine ⟨ZeroCategory, SpaceObject, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inclusion, inferInstance, inferInstance,
    inferInstance, ?_, ?_⟩
  · constructor
    · intro x y _
      refine Quotient.inductionOn₂ x y ?_
      intro p q
      exact congrArg (Quotient.mk _) (Subsingleton.elim p q)
    · intro y
      let x : K0 ZeroCategory := Quotient.mk _ (zeroPoint, zeroPoint)
      refine ⟨x, ?_⟩
      refine Quotient.inductionOn₂ (K0Map inclusion x) y ?_
      intro p q
      exact Quotient.sound ⟨infiniteObject,
        ⟨(absorbs (p.1 ⊞ q.2)).trans (absorbs (q.1 ⊞ p.2)).symm⟩⟩
  · refine ⟨complex, fun D => ⟨fun e => ?_⟩⟩
    have hz : e.hom.f 0 = 0 := toZero (e.hom.f 0)
    have hcomp : (e.hom ≫ e.inv).f 0 = 0 := by
      rw [HomologicalComplex.comp_f, hz]
      exact zero_comp
    have hd : dNext (0 : ℤ) e.homotopyHomInvId.hom = 0 := by
      simp [dNext, complex]
      rfl
    have hp : prevD (0 : ℤ) e.homotopyHomInvId.hom = 0 := by
      simp [prevD, complex]
      rfl
    have h := e.homotopyHomInvId.comm (0 : ℤ)
    have hh : 𝟙 (complex.X (0 : ℤ)) = 0 := by
      simpa only [hcomp, hd, hp, zero_add, HomologicalComplex.id_f] using h.symm
    exact nonzeroIdentity hh
