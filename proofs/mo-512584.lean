import OMAStatements.S_mo_512584
import Mathlib

/-!
# Disproof of MathOverflow 512584: Global initial algebra need not be pointwise initial

Let `A = {z → o}` be the walking arrow category and `C = {bot} ⊔ (ℕ, ≤)`. Define
`F(z, c) = c`, `F(o, bot) = bot`, and `F(o, nat n) = nat (n + 1)`.
Any global `F̂`-algebra `H : A ⥤ C` satisfies `F(o, H(o)) ⟶ H(o)`, forcing `H(o) = bot`
and hence `H(z) = bot`. Thus the constant `bot`-algebra `M` is the unique (hence initial)
global `F̂`-algebra, whereas `pointwiseAlgebra F M z` admits no morphism to the
`F(z, -)`-algebra `(nat 0, id)` and is not pointwise initial.
-/

namespace OMA.P_mo_512584

open OMA.S_mo_512584
open CategoryTheory

private inductive Two : Type
  | z
  | o

private inductive TwoHom : Two → Two → Type
  | refl (a : Two) : TwoHom a a
  | step : TwoHom .z .o

private def twoComp {a b c : Two} : TwoHom a b → TwoHom b c → TwoHom a c
  | .refl _, g => g
  | .step, .refl .o => .step

private instance : SmallCategory Two where
  Hom := TwoHom
  id := TwoHom.refl
  comp := twoComp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private inductive Obj : Type
  | bot
  | nat (n : ℕ)

private inductive ObjHom : Obj → Obj → Type
  | bot : ObjHom .bot .bot
  | nat {m n : ℕ} (h : m ≤ n) : ObjHom (.nat m) (.nat n)

private def objId : (X : Obj) → ObjHom X X
  | .bot => .bot
  | .nat _ => .nat le_rfl

private def objComp {X Y Z : Obj} : ObjHom X Y → ObjHom Y Z → ObjHom X Z
  | .bot, .bot => .bot
  | .nat h₁, .nat h₂ => .nat (h₁.trans h₂)

private lemma objHom_subsingleton {X Y : Obj} (f g : ObjHom X Y) : f = g := by
  cases f <;> cases g <;> rfl

private instance : SmallCategory Obj where
  Hom := ObjHom
  id := objId
  comp := objComp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := objHom_subsingleton _ _

private instance instSubsingletonHomObj (X Y : Obj) : Subsingleton (X ⟶ Y) where
  allEq f g := objHom_subsingleton f g

private def counterObj : Two × Obj → Obj
  | (.z, c) => c
  | (.o, .bot) => .bot
  | (.o, .nat n) => .nat (n + 1)

private def counterMap : ∀ {p q : Two × Obj}, (p ⟶ q) → (counterObj p ⟶ counterObj q)
  | (.z, _), (.z, _), (.refl .z, g) => g
  | (.o, .bot), (.o, .bot), (.refl .o, .bot) => ObjHom.bot
  | (.o, .nat _), (.o, .nat _), (.refl .o, .nat h) => ObjHom.nat (Nat.add_le_add_right h 1)
  | (.z, .bot), (.o, .bot), (.step, .bot) => ObjHom.bot
  | (.z, .nat _), (.o, .nat _), (.step, .nat h) => ObjHom.nat (h.trans (Nat.le_succ _))

private def counterF : Two × Obj ⥤ Obj where
  obj := counterObj
  map := counterMap
  map_id p := by
    rcases p with ⟨a, c⟩
    cases a <;> cases c <;> rfl
  map_comp _ _ := Subsingleton.elim _ _

private def constBot : Two ⥤ Obj where
  obj _ := .bot
  map _ := .bot
  map_id _ := rfl
  map_comp _ _ := rfl

private def botAlgebra : Endofunctor.Algebra (globalEndofunctor counterF) where
  a := constBot
  str :=
    { app := fun a => by cases a <;> exact ObjHom.bot
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

private lemma algebra_eq_bot (N : Endofunctor.Algebra (globalEndofunctor counterF)) :
    ∀ a : Two, N.a.obj a = .bot := by
  have ho : N.a.obj .o = .bot := by
    have hs : counterF.obj (.o, N.a.obj .o) ⟶ N.a.obj .o := N.str.app .o
    cases h : N.a.obj .o with
    | bot => rfl
    | nat n =>
      rw [h] at hs
      change ObjHom (.nat (n + 1)) (.nat n) at hs
      cases hs with
      | nat hle => omega
  have hz : N.a.obj .z = .bot := by
    have hm := N.a.map TwoHom.step
    rw [ho] at hm
    cases h : N.a.obj .z with
    | bot => rfl
    | nat m =>
      rw [h] at hm
      change ObjHom (.nat m) .bot at hm
      cases hm
  intro a
  cases a with
  | z => exact hz
  | o => exact ho

private noncomputable def botInitial : Limits.IsInitial botAlgebra := by
  refine Limits.IsInitial.ofUniqueHom
    (fun N =>
      { f :=
          { app := fun a => by
              rw [algebra_eq_bot N a]
              exact ObjHom.bot
            naturality := fun _ _ _ => Subsingleton.elim _ _ }
        h := by
          ext a
          exact Subsingleton.elim _ _ })
    (fun N φ => by
      ext a
      exact Subsingleton.elim _ _)

private lemma bot_not_pointwise_initial :
    ¬ Nonempty (Limits.IsInitial (pointwiseAlgebra counterF botAlgebra Two.z)) := by
  rintro ⟨hinit⟩
  let X : Endofunctor.Algebra (pointwiseEndofunctor counterF Two.z) :=
    { a := .nat 0
      str := ObjHom.nat le_rfl }
  have φ : pointwiseAlgebra counterF botAlgebra Two.z ⟶ X := hinit.to X
  have hf : ObjHom .bot (.nat 0) := φ.f
  cases hf

theorem disproof_main :
    ¬ (∀ (A C : Type) [SmallCategory A] [SmallCategory C]
        (F : A × C ⥤ C)
        (M : Endofunctor.Algebra (globalEndofunctor F)),
        Nonempty (Limits.IsInitial M) ↔
          ∀ a : A, Nonempty (Limits.IsInitial (pointwiseAlgebra F M a))) := by
  intro h
  have hiff := h Two Obj counterF botAlgebra
  have hpt : ∀ a : Two, Nonempty (Limits.IsInitial (pointwiseAlgebra counterF botAlgebra a)) :=
    hiff.mp ⟨botInitial⟩
  exact bot_not_pointwise_initial (hpt Two.z)

end OMA.P_mo_512584

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512584.main) := @OMA.P_mo_512584.disproof_main
