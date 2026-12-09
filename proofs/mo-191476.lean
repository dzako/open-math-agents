import OMAStatements.S_mo_191476
import Mathlib

open CategoryTheory

universe u v w

theorem OMA.helper_nat {C : Type u} [Groupoid.{v} C] (G H : C ⥤ GrpCat.{w})
    (σ : ∀ x, H.obj x ⟶ G.obj x)
    (hl : ∀ x (ℓ : x ⟶ x), H.map ℓ ≫ σ x = σ x ≫ G.map ℓ)
    {y y' : C} (f : y ⟶ y') : ∀ (x0 x1 : C) (h : x0 = x1) (γ : x0 ⟶ y) (γ' : x1 ⟶ y'),
    H.map f ≫ (H.map (inv γ') ≫ σ x1 ≫ G.map γ') =
      (H.map (inv γ) ≫ σ x0 ≫ G.map γ) ≫ G.map f := by
  intro x0 x1 h γ γ'
  subst h
  have key := hl x0 (γ ≫ f ≫ inv γ')
  have e := congrArg (fun t => H.map (inv γ) ≫ t ≫ G.map γ') key
  simp only [Functor.map_comp, Category.assoc] at e
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, IsIso.inv_hom_id, Category.assoc,
    IsIso.inv_hom_id_assoc, Functor.map_id, Category.id_comp, Category.comp_id] at e
  simp only [Functor.map_comp, Category.assoc] at e
  simp only [Category.assoc]
  exact e

theorem OMA.solution_aux : ∀ (C : Type u) [Groupoid.{v} C] (A : Type w) [CommGroup A]
    (G H : C ⥤ GrpCat.{w})
    (i : (Functor.const C).obj (GrpCat.of A) ⟶ G) (p : G ⟶ H),
    (∀ x, Function.Injective (i.app x)) →
    (∀ x, Function.Surjective (p.app x)) →
    (∀ x (g : G.obj x), p.app x g = 1 ↔ ∃ a : A, i.app x a = g) →
    ((∃ s : H ⟶ G, s ≫ p = 𝟙 H) ↔
      ∀ x : C, ∃ σ : H.obj x ⟶ G.obj x,
        σ ≫ p.app x = 𝟙 (H.obj x) ∧
        ∀ ℓ : x ⟶ x, H.map ℓ ≫ σ = σ ≫ G.map ℓ) := by
  intro C _ A _ G H i p _ _ _
  constructor
  · rintro ⟨s, hs⟩ x
    refine ⟨s.app x, ?_, fun ℓ => s.naturality ℓ⟩
    have := NatTrans.congr_app hs x
    simpa using this
  · intro hσ
    choose σ hsec hl using hσ
    let S : Setoid C := ⟨fun x y => Nonempty (x ⟶ y),
      ⟨fun x => ⟨𝟙 x⟩, fun ⟨f⟩ => ⟨inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩⟩
    let r : C → C := fun y => (Quotient.mk S y).out
    have hr : ∀ y, Nonempty (r y ⟶ y) := fun y => Quotient.mk_out (s := S) y
    let γ : ∀ y, r y ⟶ y := fun y => (hr y).some
    have hreq : ∀ {y y' : C} (_ : y ⟶ y'), r y = r y' := fun f =>
      congrArg Quotient.out (Quotient.sound (s := S) ⟨f⟩)
    refine ⟨{ app := fun y => H.map (inv (γ y)) ≫ σ (r y) ≫ G.map (γ y)
              naturality := ?_ }, ?_⟩
    · intro y y' f
      exact OMA.helper_nat G H σ hl f (r y) (r y') (hreq f) (γ y) (γ y')
    · ext1
      funext y
      simp only [NatTrans.comp_app, NatTrans.id_app, Category.assoc]
      rw [p.naturality, reassoc_of% (hsec (r y))]
      simp only [← Functor.map_comp, IsIso.inv_hom_id]
      exact H.map_id y


theorem OMA.solution : type_of% @OMA.S_mo_191476.main := by
  exact OMA.solution_aux
