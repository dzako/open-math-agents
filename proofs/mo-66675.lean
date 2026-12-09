import OMAStatements.S_mo_66675

namespace Mo66675Proof

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory

/-- Objects of our counterexample category `PosC` are natural numbers `n` (lifted to `Type 1`),
representing `ℤ^n`. Morphisms `m ⟶ n` are functions `(Fin m → ℤ) → (Fin n → ℤ)` preserving the
nonnegative orthant. -/
private abbrev PosC : Type 1 := ULift.{1} ℕ

private def PosHom (m n : PosC) : Type 0 :=
  { f : (Fin m.down → ℤ) → (Fin n.down → ℤ) //
    ∀ x, (∀ j, 0 ≤ x j) → ∀ i, 0 ≤ f x i }

private instance : LargeCategory PosC where
  Hom m n := PosHom m n
  id _ := ⟨id, fun _ hx => hx⟩
  comp f g := ⟨g.1 ∘ f.1, fun _ hx => g.2 _ (f.2 _ hx)⟩
  id_comp _ := Subtype.ext rfl
  comp_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

private def finAppend {m n : ℕ} (x : Fin m → ℤ) (y : Fin n → ℤ) : Fin (m + n) → ℤ :=
  Fin.addCases x y

private lemma finAppend_nonneg {m n : ℕ} {x : Fin m → ℤ} {y : Fin n → ℤ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) : ∀ k, 0 ≤ finAppend x y k := by
  intro k
  refine Fin.addCases (motive := fun k => 0 ≤ finAppend x y k) ?_ ?_ k
  · intro i; simp [finAppend, hx i]
  · intro j; simp [finAppend, hy j]

private def posFst (m n : PosC) : ULift.up (m.down + n.down) ⟶ m :=
  ⟨fun z i => z (Fin.castAdd n.down i), fun _ hz _ => hz _⟩

private def posSnd (m n : PosC) : ULift.up (m.down + n.down) ⟶ n :=
  ⟨fun z j => z (Fin.natAdd m.down j), fun _ hz _ => hz _⟩

private def posLift {k m n : PosC} (f : k ⟶ m) (g : k ⟶ n) :
    k ⟶ ULift.up (m.down + n.down) :=
  ⟨fun z => finAppend (f.1 z) (g.1 z),
   fun _ hz => finAppend_nonneg (f.2 _ hz) (g.2 _ hz)⟩

private def posToUnit (m : PosC) : m ⟶ ULift.up 0 :=
  ⟨fun _ => Fin.elim0, fun _ _ i => Fin.elim0 i⟩

private def posTerminal : IsTerminal (ULift.up 0 : PosC) :=
  IsTerminal.ofUniqueHom posToUnit (fun _ f => by
    apply Subtype.ext
    funext _ i
    exact Fin.elim0 i)

private def posBinaryFan (m n : PosC) : BinaryFan m n :=
  BinaryFan.mk (P := ULift.up (m.down + n.down)) (posFst m n) (posSnd m n)

private def posIsLimit (m n : PosC) : IsLimit (posBinaryFan m n) :=
  BinaryFan.isLimitMk
    (fun s => posLift s.fst s.snd)
    (fun s => by
      apply Subtype.ext
      funext z i
      change Fin.addCases (s.fst.1 z) (s.snd.1 z) (Fin.castAdd n.down i) = s.fst.1 z i
      exact Fin.addCases_left _
    )
    (fun s => by
      apply Subtype.ext
      funext z j
      change Fin.addCases (s.fst.1 z) (s.snd.1 z) (Fin.natAdd m.down j) = s.snd.1 z j
      exact Fin.addCases_right _
    )
    (fun s f hf1 hf2 => by
      apply Subtype.ext
      funext z k
      refine Fin.addCases (motive := fun k => f.1 z k = finAppend (s.fst.1 z) (s.snd.1 z) k)
        ?_ ?_ k
      · intro i
        have h : f.1 z (Fin.castAdd n.down i) = s.fst.1 z i :=
          congr_fun (congr_fun (congr_arg Subtype.val hf1) z) i
        have h2 : finAppend (s.fst.1 z) (s.snd.1 z) (Fin.castAdd n.down i) = s.fst.1 z i :=
          Fin.addCases_left i
        exact h.trans h2.symm
      · intro j
        have h : f.1 z (Fin.natAdd m.down j) = s.snd.1 z j :=
          congr_fun (congr_fun (congr_arg Subtype.val hf2) z) j
        have h2 : finAppend (s.fst.1 z) (s.snd.1 z) (Fin.natAdd m.down j) = s.snd.1 z j :=
          Fin.addCases_right j
        exact h.trans h2.symm)

private noncomputable instance : CartesianMonoidalCategory PosC :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    ⟨asEmptyCone (ULift.up 0), posTerminal⟩
    (fun m n => ⟨posBinaryFan m n, posIsLimit m n⟩)

/-- Forgetful functor `PosS : PosC ⥤ Type 0` sending `n` to `Fin n → ℤ`. -/
private def PosS : PosC ⥤ Type 0 where
  obj n := Fin n.down → ℤ
  map f := TypeCat.ofHom f.1
  map_id _ := rfl
  map_comp _ _ := rfl

private instance : PosS.Faithful where
  map_injective h := Subtype.ext (funext fun x => ConcreteCategory.congr_hom h x)

private instance posS_preservesTerminal : PreservesLimit (Functor.empty.{0} PosC) PosS :=
  preservesLimit_of_preserves_limit_cone posTerminal
    ((isLimitMapConeEmptyConeEquiv PosS (ULift.up 0)).symm
      (IsTerminal.ofUniqueHom (Y := PosS.obj (ULift.up 0))
        (fun _ => TypeCat.ofHom (fun _ => Fin.elim0)) (fun _ _ => by
          ext _
          funext i
          exact Fin.elim0 i)))

private instance posS_preservesBinaryProduct (m n : PosC) :
    PreservesLimit (pair m n) PosS :=
  preservesLimit_of_preserves_limit_cone (posIsLimit m n)
    ((isLimitMapConeBinaryFanEquiv PosS (posFst m n) (posSnd m n)).symm
      (BinaryFan.isLimitMk
        (fun s => TypeCat.ofHom (fun x => finAppend (s.fst x) (s.snd x)))
        (fun s => by
          ext x
          funext i
          change Fin.addCases (s.fst x) (s.snd x) (Fin.castAdd n.down i) = s.fst x i
          exact Fin.addCases_left _)
        (fun s => by
          ext x
          funext j
          change Fin.addCases (s.fst x) (s.snd x) (Fin.natAdd m.down j) = s.snd x j
          exact Fin.addCases_right _)
        (fun s f hf1 hf2 => by
          ext x
          funext k
          refine Fin.addCases (motive := fun k => f x k = finAppend (s.fst x) (s.snd x) k)
            ?_ ?_ k
          · intro i
            have h : f x (Fin.castAdd n.down i) = s.fst x i :=
              congr_fun (ConcreteCategory.congr_hom hf1 x) i
            have h2 : finAppend (s.fst x) (s.snd x) (Fin.castAdd n.down i) = s.fst x i :=
              Fin.addCases_left i
            exact h.trans h2.symm
          · intro j
            have h : f x (Fin.natAdd m.down j) = s.snd x j :=
              congr_fun (ConcreteCategory.congr_hom hf2 x) j
            have h2 : finAppend (s.fst x) (s.snd x) (Fin.natAdd m.down j) = s.snd x j :=
              Fin.addCases_right j
            exact h.trans h2.symm)))

private instance : PreservesFiniteProducts PosS := by
  have : PreservesLimitsOfShape (Discrete WalkingPair) PosS :=
    ⟨fun {K} => preservesLimit_of_iso_diagram PosS (diagramIsoPair K).symm⟩
  have : PreservesLimitsOfShape (Discrete PEmpty) PosS :=
    ⟨fun {K} => preservesLimit_of_iso_diagram PosS (Functor.emptyExt (Functor.empty PosC) K)⟩
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal PosS

/-- The monoid object `G = 1` in `PosC` (representing `(ℤ, +, 0)`). -/
private abbrev PosG : PosC := ULift.up 1

private def posOne : 𝟙_ PosC ⟶ PosG :=
  ⟨fun _ _ => 0, fun _ _ _ => le_refl 0⟩

private noncomputable def posMul : PosG ⊗ PosG ⟶ PosG :=
  ⟨fun x _ => (fst PosG PosG).1 x 0 + (snd PosG PosG).1 x 0,
   fun x hx _ => add_nonneg ((fst PosG PosG).2 x hx 0) ((snd PosG PosG).2 x hx 0)⟩

private lemma posC_hom_apply {X Y Z : PosC} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Fin X.down → ℤ) :
    (f ≫ g).1 x = g.1 (f.1 x) := rfl

private noncomputable instance : MonObj PosG where
  one := posOne
  mul := posMul
  one_mul := by
    apply Subtype.ext
    funext x i
    fin_cases i
    have h1 : (posOne ▷ PosG ≫ fst PosG PosG).1 x 0 = 0 := by
      rw [whiskerRight_fst]
      rfl
    have h2 : (posOne ▷ PosG ≫ snd PosG PosG).1 x 0 = (snd (𝟙_ PosC) PosG).1 x 0 := by
      rw [whiskerRight_snd]
    have h3 : (snd (𝟙_ PosC) PosG).1 x 0 = (λ_ PosG).hom.1 x 0 := by
      rw [leftUnitor_hom]
    change (posOne ▷ PosG ≫ fst PosG PosG).1 x 0 + (posOne ▷ PosG ≫ snd PosG PosG).1 x 0 =
      (λ_ PosG).hom.1 x 0
    rw [h1, h2, h3, zero_add]
  mul_one := by
    apply Subtype.ext
    funext x i
    fin_cases i
    have h1 : (PosG ◁ posOne ≫ fst PosG PosG).1 x 0 = (fst PosG (𝟙_ PosC)).1 x 0 := by
      rw [whiskerLeft_fst]
    have h2 : (PosG ◁ posOne ≫ snd PosG PosG).1 x 0 = 0 := by
      rw [whiskerLeft_snd]
      rfl
    have h3 : (fst PosG (𝟙_ PosC)).1 x 0 = (ρ_ PosG).hom.1 x 0 := by
      rw [rightUnitor_hom]
    change (PosG ◁ posOne ≫ fst PosG PosG).1 x 0 + (PosG ◁ posOne ≫ snd PosG PosG).1 x 0 =
      (ρ_ PosG).hom.1 x 0
    rw [h1, h2, h3, add_zero]
  mul_assoc := by
    apply Subtype.ext
    funext x i
    fin_cases i
    have hL1 : (posMul ▷ PosG ≫ fst PosG PosG).1 x 0 =
        (fst (PosG ⊗ PosG) PosG ≫ fst PosG PosG).1 x 0 +
        (fst (PosG ⊗ PosG) PosG ≫ snd PosG PosG).1 x 0 := by
      rw [whiskerRight_fst]
      rfl
    have hL2 : (posMul ▷ PosG ≫ snd PosG PosG).1 x 0 =
        (snd (PosG ⊗ PosG) PosG).1 x 0 := by
      rw [whiskerRight_snd]
    have hR1 : ((α_ PosG PosG PosG).hom ≫ PosG ◁ posMul ≫ fst PosG PosG).1 x 0 =
        (fst (PosG ⊗ PosG) PosG ≫ fst PosG PosG).1 x 0 := by
      rw [whiskerLeft_fst, associator_hom_fst]
    have hR2 : ((α_ PosG PosG PosG).hom ≫ PosG ◁ posMul ≫ snd PosG PosG).1 x 0 =
        (fst (PosG ⊗ PosG) PosG ≫ snd PosG PosG).1 x 0 +
        (snd (PosG ⊗ PosG) PosG).1 x 0 := by
      have ha1 : ((α_ PosG PosG PosG).hom ≫ snd PosG (PosG ⊗ PosG) ≫ fst PosG PosG).1 x 0 =
          (fst (PosG ⊗ PosG) PosG ≫ snd PosG PosG).1 x 0 := by
        rw [associator_hom_snd_fst]
      have ha2 : ((α_ PosG PosG PosG).hom ≫ snd PosG (PosG ⊗ PosG) ≫ snd PosG PosG).1 x 0 =
          (snd (PosG ⊗ PosG) PosG).1 x 0 := by
        rw [associator_hom_snd_snd]
      rw [whiskerLeft_snd]
      change ((α_ PosG PosG PosG).hom ≫ snd PosG (PosG ⊗ PosG) ≫ fst PosG PosG).1 x 0 +
        ((α_ PosG PosG PosG).hom ≫ snd PosG (PosG ⊗ PosG) ≫ snd PosG PosG).1 x 0 = _
      rw [ha1, ha2]
    change (posMul ▷ PosG ≫ fst PosG PosG).1 x 0 + (posMul ▷ PosG ≫ snd PosG PosG).1 x 0 =
      ((α_ PosG PosG PosG).hom ≫ PosG ◁ posMul ≫ fst PosG PosG).1 x 0 +
      ((α_ PosG PosG PosG).hom ≫ PosG ◁ posMul ≫ snd PosG PosG).1 x 0
    rw [hL1, hL2, hR1, hR2, add_assoc]

/-- Explicit formula for the induced multiplication on `PosS.obj PosG`. -/
private lemma posS_mul_apply (x y : PosS.obj PosG) (i : Fin 1) :
    letI : PosS.Monoidal := Functor.Monoidal.ofChosenFiniteProducts PosS
    letI : MonObj (PosS.obj PosG) := PosS.monObjObj PosG
    (MonObj.mul (X := PosS.obj PosG) (x, y)) i = x 0 + y 0 := by
  let : PosS.Monoidal := Functor.Monoidal.ofChosenFiniteProducts PosS
  let : MonObj (PosS.obj PosG) := PosS.monObjObj PosG
  set p : PosS.obj PosG ⊗ PosS.obj PosG := (x, y)
  set z : PosS.obj (PosG ⊗ PosG) := Functor.LaxMonoidal.μ PosS PosG PosG p
  have hfst : PosS.map (fst PosG PosG) z = x :=
    ConcreteCategory.congr_hom (Functor.Monoidal.μ_fst PosS PosG PosG) p
  have hsnd : PosS.map (snd PosG PosG) z = y :=
    ConcreteCategory.congr_hom (Functor.Monoidal.μ_snd PosS PosG PosG) p
  have hz0 : (fst PosG PosG).1 z 0 = x 0 := congr_fun hfst 0
  have hz1 : (snd PosG PosG).1 z 0 = y 0 := congr_fun hsnd 0
  change posMul.1 z i = x 0 + y 0
  change (fst PosG PosG).1 z 0 + (snd PosG PosG).1 z 0 = x 0 + y 0
  rw [hz0, hz1]

/-- Explicit formula for the induced unit on `PosS.obj PosG`. -/
private lemma posS_one_apply (u : 𝟙_ (Type 0)) (i : Fin 1) :
    letI : PosS.Monoidal := Functor.Monoidal.ofChosenFiniteProducts PosS
    letI : MonObj (PosS.obj PosG) := PosS.monObjObj PosG
    (MonObj.one (X := PosS.obj PosG) u) i = 0 := by
  rfl

/-- `PosG` is a `(Type 0)`-virtual group object along `PosS`, with inverse `x ↦ -x`. -/
private lemma posG_isDVirtualGroupObject :
    OMA.S_mo_66675.IsDVirtualGroupObject PosS PosG := by
  let : PosS.Monoidal := Functor.Monoidal.ofChosenFiniteProducts PosS
  let : MonObj (PosS.obj PosG) := PosS.monObjObj PosG
  refine ⟨TypeCat.ofHom (fun (x : PosS.obj PosG) (i : Fin 1) => -(x i)), ?_, ?_⟩
  · ext x
    funext i
    change (MonObj.mul (X := PosS.obj PosG) (fun j => -(x j), x)) i =
      (MonObj.one (X := PosS.obj PosG) (toUnit (PosS.obj PosG) x)) i
    rw [posS_mul_apply (fun j => -(x j)) x i, posS_one_apply]
    ring
  · ext x
    funext i
    change (MonObj.mul (X := PosS.obj PosG) (x, fun j => -(x j))) i =
      (MonObj.one (X := PosS.obj PosG) (toUnit (PosS.obj PosG) x)) i
    rw [posS_mul_apply x (fun j => -(x j)) i, posS_one_apply]
    ring

/-- No endofunctor `F : PosC ⥤ PosC` with `α : F ⋙ PosS ≅ PosS` makes `PosG` an
`(F, Type 0)`-virtual group object. -/
private lemma posG_not_isFDVirtualGroupObject
    (F : PosC ⥤ PosC) (α : F ⋙ PosS ≅ PosS) :
    ¬ OMA.S_mo_66675.IsFDVirtualGroupObject PosS F α PosG := by
  rintro ⟨i, hleft, _⟩
  let : PosS.Monoidal := Functor.Monoidal.ofChosenFiniteProducts PosS
  let : MonObj (PosS.obj PosG) := PosS.monObjObj PosG
  have hinv_eq : ∀ x : PosS.obj PosG, α.hom.app PosG (i.1 x) = (fun _ : Fin 1 => -(x 0)) := by
    intro x
    funext j
    have h0 := congr_fun (ConcreteCategory.congr_hom hleft x) j
    change (MonObj.mul (X := PosS.obj PosG) (α.hom.app PosG (i.1 x), x)) j =
      (MonObj.one (X := PosS.obj PosG) (toUnit (PosS.obj PosG) x)) j at h0
    rw [posS_mul_apply (α.hom.app PosG (i.1 x)) x j, posS_one_apply] at h0
    have h0' : (α.hom.app PosG (i.1 x)) 0 = -(x 0) := by linarith
    fin_cases j
    exact h0'
  set k : ℕ := (F.obj PosG).down
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    have hsub : Subsingleton (Fin k → ℤ) := by
      refine ⟨fun a b => ?_⟩
      funext j
      exact Fin.elim0 (hk_eq ▸ j)
    have h1 : α.inv.app PosG (fun _ : Fin 1 => (0 : ℤ)) =
        α.inv.app PosG (fun _ : Fin 1 => (1 : ℤ)) :=
      hsub.elim _ _
    have h2 := congr_arg (fun v => α.hom.app PosG v) h1
    have h3 : (fun _ : Fin 1 => (0 : ℤ)) = (fun _ : Fin 1 => (1 : ℤ)) := by
      have hl : α.hom.app PosG (α.inv.app PosG (fun _ : Fin 1 => (0 : ℤ))) = fun _ => 0 :=
        ConcreteCategory.congr_hom (α.inv_hom_id_app PosG) (fun _ => (0 : ℤ))
      have hr : α.hom.app PosG (α.inv.app PosG (fun _ : Fin 1 => (1 : ℤ))) = fun _ => 1 :=
        ConcreteCategory.congr_hom (α.inv_hom_id_app PosG) (fun _ => (1 : ℤ))
      exact hl.symm.trans (h2.trans hr)
    have h4 := congr_fun h3 0
    omega
  have hall_nonneg : ∀ y : Fin k → ℤ, ∀ j : Fin k, 0 ≤ y j := by
    intro y j
    set c : ℤ := (α.hom.app PosG y) 0
    have hy_eq : α.hom.app PosG y = (fun _ : Fin 1 => c) := by
      funext t
      fin_cases t
      rfl
    by_cases hc : 0 ≤ c
    · let constC : ULift.up 0 ⟶ PosG := ⟨fun _ _ => c, fun _ _ _ => hc⟩
      have hnat := α.hom.naturality constC
      have h0_sub : Subsingleton (Fin (F.obj (ULift.up 0)).down → ℤ) := by
        refine ⟨fun a b => ?_⟩
        have h1 : α.hom.app (ULift.up 0) a = α.hom.app (ULift.up 0) b := by
          funext t
          exact Fin.elim0 t
        have h2 := congr_arg (fun v => α.inv.app (ULift.up 0) v) h1
        have hl : α.inv.app (ULift.up 0) (α.hom.app (ULift.up 0) a) = a :=
          ConcreteCategory.congr_hom (α.hom_inv_id_app (ULift.up 0)) a
        have hr : α.inv.app (ULift.up 0) (α.hom.app (ULift.up 0) b) = b :=
          ConcreteCategory.congr_hom (α.hom_inv_id_app (ULift.up 0)) b
        exact hl.symm.trans (h2.trans hr)
      have hz0 : Fin (F.obj (ULift.up 0)).down → ℤ := α.inv.app (ULift.up 0) Fin.elim0
      have hz0_nonneg : ∀ t : Fin (F.obj (ULift.up 0)).down, 0 ≤ hz0 t := by
        intro t
        have heq0 : (F.obj (ULift.up 0)).down = 0 := by
          by_contra hne
          have hpos : 0 < (F.obj (ULift.up 0)).down := Nat.pos_of_ne_zero hne
          have h01 : (fun _ : Fin (F.obj (ULift.up 0)).down => (0 : ℤ)) =
              (fun _ => (1 : ℤ)) := h0_sub.elim _ _
          have h01' := congr_fun h01 ⟨0, hpos⟩
          omega
        exact Fin.elim0 (heq0 ▸ t)
      have himg : α.hom.app PosG ((F.map constC).1 hz0) = (fun _ : Fin 1 => c) :=
        ConcreteCategory.congr_hom hnat hz0
      have hy_eq' : y = (F.map constC).1 hz0 := by
        have h1 := congr_arg (fun v => α.inv.app PosG v) (hy_eq.trans himg.symm)
        have hl : α.inv.app PosG (α.hom.app PosG y) = y :=
          ConcreteCategory.congr_hom (α.hom_inv_id_app PosG) y
        have hr : α.inv.app PosG (α.hom.app PosG ((F.map constC).1 hz0)) = (F.map constC).1 hz0 :=
          ConcreteCategory.congr_hom (α.hom_inv_id_app PosG) ((F.map constC).1 hz0)
        exact hl.symm.trans (h1.trans hr)
      rw [hy_eq']
      exact (F.map constC).2 hz0 hz0_nonneg j
    · have hnc : 0 ≤ -c := by omega
      let x : PosS.obj PosG := fun _ => -c
      have hx_nonneg : ∀ t : Fin 1, 0 ≤ x t := fun _ => hnc
      have himg : α.hom.app PosG (i.1 x) = (fun _ : Fin 1 => c) := by
        rw [hinv_eq x]
        funext _
        change -(-c) = c
        ring
      have hy_eq' : y = i.1 x := by
        have h1 := congr_arg (fun v => α.inv.app PosG v) (hy_eq.trans himg.symm)
        have hl : α.inv.app PosG (α.hom.app PosG y) = y :=
          ConcreteCategory.congr_hom (α.hom_inv_id_app PosG) y
        have hr : α.inv.app PosG (α.hom.app PosG (i.1 x)) = i.1 x :=
          ConcreteCategory.congr_hom (α.hom_inv_id_app PosG) (i.1 x)
        exact hl.symm.trans (h1.trans hr)
      rw [hy_eq']
      exact i.2 x hx_nonneg j
  have hbad := hall_nonneg (fun _ => (-1 : ℤ)) ⟨0, hk_pos⟩
  omega

end Mo66675Proof

theorem OMA.solution : type_of% @OMA.S_mo_66675.main := by
  intro hall
  obtain ⟨F, α, hFD⟩ := hall Mo66675Proof.PosC (Type 0) Mo66675Proof.PosS Mo66675Proof.PosG
    Mo66675Proof.posG_isDVirtualGroupObject
  exact Mo66675Proof.posG_not_isFDVirtualGroupObject F α hFD
