import OMAStatements.S_mo_256392
import Mathlib

open CategoryTheory

namespace E9M256

universe u

abbrev Endo := Endofunctor.Algebra (𝟭 (Type u))
abbrev U : Endo.{u} ⥤ Type u := Endofunctor.Algebra.forget (𝟭 (Type u))

abbrev FObj (X : Type u) : Endo.{u} :=
  Endofunctor.Algebra.mk (X × ℕ) (TypeCat.ofHom fun p : X × ℕ => (p.1, p.2 + 1))

lemma hom_apply {X Y : Endo.{u}} (g : X ⟶ Y) (p : X.a) : g.f (X.str p) = Y.str (g.f p) := by
  have := ConcreteCategory.congr_hom g.h p
  simpa using this.symm

lemma free_apply {X : Type u} {Y : Endo.{u}} (g : FObj X ⟶ Y) (x : X) (n : ℕ) :
    g.f ((x, n) : X × ℕ) = (fun y => Y.str y)^[n] (g.f ((x, 0) : X × ℕ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact hom_apply g ((x, n) : X × ℕ)

def e (X : Type u) (Y : Endo.{u}) : (FObj X ⟶ Y) ≃ (X ⟶ U.obj Y) where
  toFun g := TypeCat.ofHom fun x => g.f ((x, 0) : X × ℕ)
  invFun h :=
    { f := TypeCat.ofHom fun p : X × ℕ => (fun y => Y.str y)^[p.2] (h p.1)
      h := by
        refine ConcreteCategory.hom_ext _ _ (fun p => ?_)
        simp only [types_comp_apply, TypeCat.ofHom_apply, Functor.id_map]
        exact (Function.iterate_succ_apply' _ _ _).symm }
  left_inv g := by
    refine Endofunctor.Algebra.Hom.ext (ConcreteCategory.hom_ext _ _ (fun p => ?_))
    obtain ⟨x, n⟩ := p
    simp only [TypeCat.ofHom_apply]
    exact (free_apply g x n).symm
  right_inv h := by
    refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
    simp only [TypeCat.ofHom_apply]
    rfl

lemma he (X : Type u) (Y Y' : Endo.{u}) (g : Y ⟶ Y') (h : FObj X ⟶ Y) :
    e X Y' (h ≫ g) = e X Y h ≫ U.map g := by
  refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
  rfl

lemma part1 : ∃ F : Type u ⥤ Endo.{u}, Nonempty (F ⊣ U) :=
  ⟨Adjunction.leftAdjointOfEquiv (G := U) (F_obj := FObj) e he,
    ⟨Adjunction.adjunctionOfEquivLeft e he⟩⟩

variable (F : Type u ⥤ Endo.{u}) (adj : F ⊣ U.{u})

lemma tri (X : Endo.{u}) (x : X.a) : (adj.counit.app X).f (adj.unit.app X.a x) = x := by
  have h2 := ConcreteCategory.congr_hom (adj.right_triangle_components X) x
  exact h2

lemma cnt (X : Endo.{u}) (y : (F.obj X.a).a) :
    (adj.counit.app X).f ((F.obj X.a).str y) = X.str ((adj.counit.app X).f y) :=
  hom_apply (adj.counit.app X) y

lemma fmap {A B : Type u} (g : A ⟶ B) (y : (F.obj A).a) :
    (F.map g).f ((F.obj A).str y) = (F.obj B).str ((F.map g).f y) :=
  hom_apply (F.map g) y

lemma unat {A B : Type u} (g : A ⟶ B) (x : A) :
    adj.unit.app B (g x) = (F.map g).f (adj.unit.app A x) := by
  have := ConcreteCategory.congr_hom (adj.unit.naturality g) x
  exact this

lemma str_formula (X : Endo.{u}) (x : X.a) :
    X.str x = (adj.counit.app X).f ((F.obj X.a).str (adj.unit.app X.a x)) := by
  have h1 := cnt F adj X (adj.unit.app X.a x)
  have h2 := tri F adj X x
  exact (h1.trans (congrArg (fun y => X.str y) h2)).symm

lemma alg_ext {T : Monad (Type u)} (P Q : T.Algebra) (hA : P.A = Q.A) (ha : HEq P.a Q.a) :
    P = Q := by
  cases P; cases Q; subst hA; cases eq_of_heq ha; rfl

lemma full_part : (Monad.comparison adj).Full where
  map_surjective {X Y} g := by
    let gf : X.a ⟶ Y.a := g.f
    have hg : ∀ z : (F.obj X.a).a,
        (adj.counit.app Y).f ((F.map gf).f z) = gf ((adj.counit.app X).f z) := by
      intro z
      have := ConcreteCategory.congr_hom g.h z
      exact this
    have key : ∀ x : X.a, Y.str (gf x) = gf (X.str x) := by
      intro x
      calc Y.str (gf x)
          = (adj.counit.app Y).f ((F.obj Y.a).str (adj.unit.app Y.a (gf x))) :=
            str_formula F adj Y (gf x)
        _ = (adj.counit.app Y).f ((F.obj Y.a).str ((F.map gf).f (adj.unit.app X.a x))) := by
            exact congrArg (fun w => (adj.counit.app Y).f ((F.obj Y.a).str w)) (unat F adj gf x)
        _ = (adj.counit.app Y).f ((F.map gf).f ((F.obj X.a).str (adj.unit.app X.a x))) := by
            exact congrArg (fun w => (adj.counit.app Y).f w) (fmap F gf _).symm
        _ = gf ((adj.counit.app X).f ((F.obj X.a).str (adj.unit.app X.a x))) := hg _
        _ = gf (X.str x) := by exact congrArg (fun w => gf w) (str_formula F adj X x).symm
    refine ⟨⟨gf, ?_⟩, ?_⟩
    · refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
      exact key x
    · rfl

lemma inj_part : Function.Injective (Monad.comparison adj).obj := by
  intro X Y h
  obtain ⟨A, s⟩ := X
  obtain ⟨B, t⟩ := Y
  have hA : A = B := congrArg (fun P => P.A) h
  subst hA
  have ha : (adj.counit.app ⟨A, s⟩).f = (adj.counit.app ⟨A, t⟩).f :=
    eq_of_heq (congr_arg_heq (fun P => P.a) h)
  have hst : s = t := by
    refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
    have e1 := str_formula F adj ⟨A, s⟩ x
    have e2 := str_formula F adj ⟨A, t⟩ x
    refine e1.trans (Eq.trans ?_ e2.symm)
    exact ConcreteCategory.congr_hom ha _
  rw [hst]

lemma surj_part : Function.Surjective (Monad.comparison adj).obj := by
  intro alg
  obtain ⟨A, a, hunit, hassoc⟩ := alg
  have hu : ∀ x : A, a (adj.unit.app A x) = x := by
    intro x
    have := ConcreteCategory.congr_hom hunit x
    exact this
  have has : ∀ z : (F.obj (F.obj A).a).a,
      a ((adj.counit.app (F.obj A)).f z) = a ((F.map a).f z) := by
    intro z
    have := ConcreteCategory.congr_hom hassoc z
    exact this
  let s : A ⟶ A := TypeCat.ofHom fun x => a ((F.obj A).str (adj.unit.app A x))
  let X : Endo.{u} := ⟨A, s⟩
  have hkey : ∀ y : (F.obj A).a, s (a y) = a ((F.obj A).str y) := by
    intro y
    calc s (a y) = a ((F.obj A).str (adj.unit.app A (a y))) := rfl
      _ = a ((F.obj A).str ((F.map a).f (adj.unit.app (F.obj A).a y))) := by
          exact congrArg (fun w => a ((F.obj A).str w)) (unat F adj a y)
      _ = a ((F.map a).f ((F.obj (F.obj A).a).str (adj.unit.app (F.obj A).a y))) := by
          exact congrArg (fun w => a w) (fmap F a _).symm
      _ = a ((adj.counit.app (F.obj A)).f
            ((F.obj (F.obj A).a).str (adj.unit.app (F.obj A).a y))) := (has _).symm
      _ = a ((F.obj A).str ((adj.counit.app (F.obj A)).f (adj.unit.app (F.obj A).a y))) := by
          exact congrArg (fun w => a w) (cnt F adj (F.obj A) _)
      _ = a ((F.obj A).str y) := congrArg (fun w => a ((F.obj A).str w)) (tri F adj (F.obj A) y)
  let φ : F.obj A ⟶ X :=
    { f := a
      h := ConcreteCategory.hom_ext _ _ (fun y => hkey y) }
  have hφ : φ = adj.counit.app X := by
    apply (adj.homEquiv _ _).injective
    refine (adj.homEquiv_unit A X φ).trans (Eq.trans ?_ (adj.homEquiv_unit A X (adj.counit.app X : F.obj A ⟶ X)).symm)
    refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
    exact (hu x).trans (tri F adj X x).symm
  have hf : (adj.counit.app X).f = a := (congrArg Endofunctor.Algebra.Hom.f hφ).symm
  exact ⟨X, alg_ext _ _ rfl (heq_of_eq hf)⟩

theorem main_e9 :
    (∃ F : Type u ⥤ Endo.{u}, Nonempty (F ⊣ U)) ∧
    ∀ (F : Type u ⥤ Endo.{u}) (adj : F ⊣ U),
      Function.Bijective (Monad.comparison adj).obj ∧
      (Monad.comparison adj).Full ∧ (Monad.comparison adj).Faithful :=
  ⟨part1, fun F adj => ⟨⟨inj_part F adj, surj_part F adj⟩, full_part F adj, inferInstance⟩⟩

end E9M256

theorem OMA.solution : type_of% @OMA.S_mo_256392.main :=
  E9M256.main_e9
