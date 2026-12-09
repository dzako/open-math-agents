import OMAStatements.S_mo_106442
import Mathlib
open CategoryTheory MonoidalCategory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106442.main) := by
  intro h
  let r : ((Bool : Type) ⊗ (Bool : Type) ⟶ (Bool : Type) ⊗ (Bool : Type)) :=
    TypeCat.ofHom (fun (p : Bool × Bool) => ((p.1, true) : Bool × Bool))
  let nIso : (Bool : Type) ≅ (Bool : Type) :=
    { hom := TypeCat.ofHom (fun (b : Bool) => !b), inv := TypeCat.ofHom (fun (b : Bool) => !b),
      hom_inv_id := by ext b; simp, inv_hom_id := by ext b; simp }
  have hb : OMA.S_mo_106442.BraidRelation r := by
    unfold OMA.S_mo_106442.BraidRelation
    rfl
  have := h (Type) Bool r hb Bool (Iso.refl _) nIso
  have h2 := congrArg (fun φ : (Bool : Type) ⊗ (Bool : Type) ⟶ (Bool : Type) ⊗ (Bool : Type) =>
    (ConcreteCategory.hom φ) ((true, true) : Bool × Bool)) this
  change ((true, true) : Bool × Bool) = ((true, false) : Bool × Bool) at h2
  simp at h2
