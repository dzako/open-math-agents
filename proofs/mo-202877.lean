import OMAStatements.S_mo_202877
import Mathlib

open CategoryTheory

namespace OMA.P_mo_202877

/-- If the generating class contains a category with infinitely many morphisms, no
pseudovariety (all of whose members are finite) contains it, so the generated class is
everything. -/
theorem catGen_top (S : OMA.S_mo_202877.CatClass) (D : Type) [SmallCategory D] (hD : S D)
    (hinf : ¬ Finite (Σ (X : D) (Y : D), X ⟶ Y)) (C : Type) [SmallCategory C] :
    OMA.S_mo_202877.CatGen S C := by
  intro V hV hS
  exact absurd (hV.finite D (hS D hD)) hinf

theorem codiscrete_infinite : ¬ Finite (Σ (X : Codiscrete ℕ) (Y : Codiscrete ℕ), X ⟶ Y) := by
  have : Infinite (Σ (X : Codiscrete ℕ) (Y : Codiscrete ℕ), X ⟶ Y) := by
    refine Infinite.of_injective
      (fun n : ℕ => (⟨⟨n⟩, ⟨n⟩, ()⟩ : Σ (X : Codiscrete ℕ) (Y : Codiscrete ℕ), X ⟶ Y)) ?_
    intro a b h
    have := congrArg (fun s => s.1.as) h
    simpa using this
  exact not_finite_iff_infinite.mpr this

def toSingle : Codiscrete ℕ ⥤ SingleObj PUnit where
  obj _ := SingleObj.star PUnit
  map _ := (PUnit.unit : PUnit)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : toSingle.IsEquivalence where
  faithful := ⟨fun {_ _} _ _ _ => rfl⟩
  full := ⟨fun {_ _} _ => ⟨(), rfl⟩⟩
  essSurj := ⟨fun _ => ⟨⟨0⟩, ⟨Iso.refl _⟩⟩⟩

theorem g_top (V : OMA.S_mo_202877.MonClass) (hV : V PUnit)
    (C : Type) [SmallCategory C] : OMA.S_mo_202877.g V C :=
  catGen_top _ (Codiscrete ℕ) ⟨PUnit, inferInstance, hV, ⟨toSingle.asEquivalence⟩⟩
    codiscrete_infinite C

abbrev constF : Codiscrete ℕ ⥤ Cat.{0, 0} :=
  (Functor.const (Codiscrete ℕ)).obj (Cat.of (Discrete PUnit))

theorem groth_infinite : ¬ Finite (Σ (X : Grothendieck constF) (Y : Grothendieck constF), X ⟶ Y) := by
  have : Infinite (Σ (X : Grothendieck constF) (Y : Grothendieck constF), X ⟶ Y) := by
    refine Infinite.of_injective
      (fun n : ℕ => (⟨⟨⟨n⟩, (⟨PUnit.unit⟩ : Discrete PUnit)⟩, _, 𝟙 _⟩ :
        Σ (X : Grothendieck constF) (Y : Grothendieck constF), X ⟶ Y)) ?_
    intro a b h
    have := congrArg (fun s => s.1.base.as) h
    simpa using this
  exact not_finite_iff_infinite.mpr this

end OMA.P_mo_202877

open OMA.P_mo_202877 in
theorem OMA.solution : type_of% @OMA.S_mo_202877.main := by
  intro V W hV hW
  funext C inst
  apply propext
  constructor
  · intro _
    exact catGen_top _ (Grothendieck constF)
      ⟨Codiscrete ℕ, inferInstance, constF, g_top W hW.unit _, fun c => g_top V hV.unit _,
        ⟨CategoryTheory.Equivalence.refl⟩⟩ groth_infinite C
  · intro _
    have hVW : OMA.S_mo_202877.MonSD V W PUnit := fun V' hV' _ => hV'.unit
    exact g_top _ hVW C
