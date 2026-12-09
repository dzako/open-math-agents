import OMAStatements.S_mo_492915
import Mathlib

/-!
Disproof of mo-492915 as formalized. The formal `IsIndecomposable` counts a zero object as
indecomposable, so in any category with a zero object the zero object has decompositions
into indecomposables of length 0 and of length 1, contradicting the uniqueness clause of
`IsKrullSchmidtCategory`. We instantiate with `k = ℚ`, `A` the zero ring `PUnit` (trivially
graded), and a derived category whose every object is zero.
-/

namespace OMA492915Aux

open CategoryTheory CategoryTheory.Limits ZeroObject

universe w

noncomputable section

/-- One object, one morphism (in `Type w`). -/
def TPt : Type 1 := PUnit.{2}

instance trivCat : Category.{w} TPt where
  Hom _ _ := PUnit.{w + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

abbrev CC := CochainComplex (ModuleCat.{0} PUnit.{1}) ℤ

instance subsMod (M : ModuleCat.{0} PUnit.{1}) : Subsingleton M :=
  Module.subsingleton PUnit.{1} M

instance hom_subsingleton (K L : CC) : Subsingleton (K ⟶ L) := ⟨fun f g => by
  ext i x
  exact Subsingleton.elim _ _⟩

def Lfun : CC ⥤ TPt where
  obj _ := (PUnit.unit : PUnit.{2})
  map _ := (PUnit.unit : PUnit.{w + 1})

instance : (Lfun.{w}).IsEquivalence where
  faithful := ⟨fun {X Y} f g _ => Subsingleton.elim f g⟩
  full := ⟨fun {X Y} _ => ⟨0, rfl⟩⟩
  essSurj := ⟨fun Y => ⟨0, ⟨{ hom := (PUnit.unit : PUnit.{w + 1}), inv := (PUnit.unit : PUnit.{w + 1}) }⟩⟩⟩

lemma hW : HomologicalComplex.quasiIso (ModuleCat.{0} PUnit.{1}) (ComplexShape.up ℤ) ≤
    MorphismProperty.isomorphisms CC := by
  intro K L f _
  exact ⟨⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

instance hasDer : HasDerivedCategory.{w} (ModuleCat.{0} PUnit.{1}) where
  D := TPt
  L := Lfun.{w}
  hL := Functor.IsLocalization.of_isEquivalence _ _ hW

lemma der_sub (X Y : DerivedCategory.{w} (ModuleCat.{0} PUnit.{1})) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g => rfl⟩

def der_hom (X Y : DerivedCategory.{w} (ModuleCat.{0} PUnit.{1})) : X ⟶ Y :=
  (PUnit.unit : PUnit.{w + 1})

abbrev σ0 : ℤ → Submodule ℚ PUnit.{1} := fun _ => ⊤

instance grAlg : GradedAlgebra σ0 where
  one_mem := Submodule.mem_top
  mul_mem := fun _ _ _ _ _ _ => Submodule.mem_top
  decompose' := fun _ => 0
  left_inv := fun _ => Subsingleton.elim _ _
  right_inv := fun _ => DFinsupp.ext (fun _ => Subsingleton.elim _ _)

abbrev DD : Type 1 := OMA.S_mo_492915.Dfd.{w} ℚ PUnit.{1}

lemma prop0 (X : DerivedCategory.{w} (ModuleCat.{0} PUnit.{1})) :
    OMA.S_mo_492915.HasFiniteDimensionalTotalCohomology.{w} ℚ PUnit.{1} X := by
  refine ⟨Set.finite_empty.subset (fun n hn => (hn (ModuleCat.isZero_of_subsingleton _)).elim), ?_⟩
  intro n M
  let _ := ModuleCat.moduleOfAlgebraModule (k := ℚ) M
  exact Module.Finite.of_finite

def X0 : DD.{w} := ⟨(PUnit.unit : PUnit.{2}), prop0 _⟩

lemma dd_sub (X Y : DD.{w}) : Subsingleton (X ⟶ Y) :=
  ⟨fun f g => ObjectProperty.hom_ext _ ((der_sub X.obj Y.obj).elim _ _)⟩

def dd_hom (X Y : DD.{w}) : X ⟶ Y := ObjectProperty.homMk (der_hom X.obj Y.obj)

lemma dd_isZero (X : DD.{w}) : IsZero X where
  unique_to Y := ⟨⟨⟨dd_hom X Y⟩, fun _ => (dd_sub X Y).elim _ _⟩⟩
  unique_from Y := ⟨⟨⟨dd_hom Y X⟩, fun _ => (dd_sub Y X).elim _ _⟩⟩

def dd_iso (X Y : DD.{w}) : X ≅ Y where
  hom := dd_hom X Y
  inv := dd_hom Y X
  hom_inv_id := (dd_sub X X).elim _ _
  inv_hom_id := (dd_sub Y Y).elim _ _

instance zInst : HasZeroObject DD.{w} := ⟨⟨X0, dd_isZero X0⟩⟩

instance colimInst (J : Type) [Category J] : HasColimitsOfShape J DD.{w} :=
  ⟨fun F => ⟨⟨⟨{ pt := X0, ι := { app := fun j => dd_hom _ _, naturality := fun _ _ _ => (dd_sub _ _).elim _ _ } },
    { desc := fun s => dd_hom _ _,
      fac := fun _ _ => (dd_sub _ _).elim _ _,
      uniq := fun _ _ _ => (dd_sub _ _).elim _ _ }⟩⟩⟩⟩

instance fcInst : HasFiniteCoproducts DD.{w} := ⟨fun _ => inferInstance⟩

end

end OMA492915Aux

open CategoryTheory CategoryTheory.Limits OMA492915Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492915.main) := by
  intro h
  obtain ⟨n, Y, _, _, huniq⟩ := h ℚ PUnit.{1} σ0 X0
  obtain ⟨e0, _⟩ := huniq 0 Fin.elim0 (fun j => j.elim0) ⟨dd_iso _ _⟩
  obtain ⟨e1, _⟩ := huniq 1 (fun _ => X0) (fun _ _ _ _ => Or.inl (dd_isZero _)) ⟨dd_iso _ _⟩
  have h0 := Fintype.card_congr e0
  have h1 := Fintype.card_congr e1
  simp at h0 h1
  omega
