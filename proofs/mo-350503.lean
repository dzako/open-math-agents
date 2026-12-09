import OMAStatements.S_mo_350503
open OMA.S_mo_350503
open CategoryTheory

inductive Mo350503Point where
  | star

instance : Subsingleton Mo350503Point where
  allEq x y := by cases x; cases y; rfl

instance : Groupoid.{0} Mo350503Point where
  Hom _ _ := Bool
  id _ := false
  comp f g := f != g
  id_comp := by
    intro x y f
    cases f <;> rfl
  comp_id := by
    intro x y f
    cases f <;> rfl
  assoc := by
    intro w x y z f g h
    cases f <;> cases g <;> cases h <;> rfl
  inv f := f
  inv_comp := by
    intro x y f
    cases f <;> rfl
  comp_inv := by
    intro x y f
    cases f <;> rfl

def mo350503Functor : Discrete Unit ⥤ Mo350503Point where
  obj _ := Mo350503Point.star
  map _ := false
  map_id _ := rfl
  map_comp _ _ := rfl

lemma mo350503_zero {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y]
    [Subsingleton X] [Subsingleton Y] (x : X) (F : X ⥤ Y) :
    IsZeroEquiv F := by
  intro A
  constructor
  · intro g h eq
    apply Subtype.ext
    funext y
    have hh := congrArg (fun k : MapsToSet X A => k.val x) eq
    change g.val (F.obj x) = h.val (F.obj x) at hh
    rw [Subsingleton.elim y (F.obj x)]
    exact hh
  · intro g
    refine ⟨⟨fun _ => g.val x, by intros; rfl⟩, ?_⟩
    apply Subtype.ext
    funext y
    change g.val x = g.val y
    rw [Subsingleton.elim y x]

lemma mo350503_identity_fibers (B : Type) [Groupoid.{0} B] :
    HasSetFibers (𝟭 B) := by
  intro b x y p q
  constructor
  intro f g
  apply Subtype.ext
  apply (cancel_epi p).1
  exact f.property.trans g.property.symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350503.main) := by
  intro h
  haveI : Subsingleton (Discrete Unit) :=
    ⟨by rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩; rfl⟩
  have hp : HasSetFibers mo350503Functor := by
    intro b x y p q
    infer_instance
  obtain ⟨e, _⟩ := h (Discrete Unit) Mo350503Point (Discrete Unit) Mo350503Point
    (𝟭 _) mo350503Functor mo350503Functor (𝟭 _)
    ⟨Iso.refl _⟩ hp (mo350503_identity_fibers _)
    (mo350503_zero (Discrete.mk ()) _) (mo350503_zero (Discrete.mk ()) _)
  let a : Mo350503Point.star ⟶ Mo350503Point.star := false
  let b : Mo350503Point.star ⟶ Mo350503Point.star := true
  have hab : a = b := e.inverse.map_injective (Subsingleton.elim _ _)
  change false = true at hab
  cases hab
