import OMAStatements.S_mo_464098
import Mathlib

open AlgebraicGeometry AlgebraicGeometry.AffineSpace CategoryTheory Limits

namespace OMA.S_mo_464098

universe u

section Disproof

private abbrev K2 : Type u := AlgebraicClosure (ULift.{u} (ZMod 2))

private lemma K2_charP : CharP K2.{u} 2 := by
  have h1 : CharP (ULift.{u} (ZMod 2)) 2 := by
    refine ⟨fun n => ?_⟩
    have hc : CharP (ZMod 2) 2 := inferInstance
    rw [← hc.cast_eq_zero_iff (R := ZMod 2) (p := 2) n]
    constructor
    · intro h; exact congrArg ULift.down h
    · intro h; exact ULift.ext _ _ h
  exact (Algebra.charP_iff (ULift.{u} (ZMod 2)) K2.{u} 2).mp h1

private lemma K2_two_eq_zero : (2 : K2.{u}) = 0 := by
  have : CharP K2.{u} 2 := K2_charP.{u}
  simpa using (CharP.cast_eq_zero_iff K2.{u} 2 2).mpr dvd_rfl

private lemma K2_ringChar_ne_zero : ringChar K2.{u} ≠ 0 := by
  have : CharP K2.{u} 2 := K2_charP.{u}
  rw [ringChar.eq K2.{u} 2]
  norm_num

private lemma appTop_comp_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : Γ(Z, ⊤)) :
    (f ≫ g).appTop s = f.appTop (g.appTop s) := by
  change (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ g))) s =
    (ConcreteCategory.hom (Scheme.Hom.appTop f)) ((ConcreteCategory.hom (Scheme.Hom.appTop g)) s)
  rw [Scheme.Hom.comp_appTop]
  rfl

private lemma appTop_id_apply {X : Scheme.{u}} (s : Γ(X, ⊤)) :
    (Scheme.Hom.appTop (𝟙 X)) s = s := by
  change (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 X))) s = s
  rw [Scheme.Hom.id_appTop]
  rfl

private lemma disproof_aux :
    ¬ (∀ (k : Type u) [Field k] [IsAlgClosed k],
        ringChar k ≠ 0 →
        ∀ μ : GaAction k, μ.IsFree → μ.IsConjugateToTranslation) := by
  intro hall
  have htwo_A3 : (2 : Γ(A3 K2.{u}, ⊤)) = 0 := by
    let f : K2.{u} →+* Γ(A3 K2.{u}, ⊤) :=
      ((A3 K2.{u} ↘ Base K2.{u}).appTop.hom).comp ((Scheme.ΓSpecIso (.of K2.{u})).inv.hom)
    have h := congrArg f K2_two_eq_zero
    simpa [map_ofNat, map_zero] using h
  have hone_ne_zero_A3 : (1 : Γ(A3 K2.{u}, ⊤)) ≠ 0 := by
    intro h10
    let z : Base K2.{u} ⟶ A3 K2.{u} := homOfVector (𝟙 (Base K2.{u})) (fun _ => 0)
    let g : Γ(A3 K2.{u}, ⊤) →+* K2.{u} :=
      ((Scheme.ΓSpecIso (.of K2.{u})).hom.hom).comp (z.appTop.hom)
    have h := congrArg g h10
    simp only [map_one, map_zero] at h
    exact one_ne_zero h
  -- Define non-associative free GaAction μ: (t, (x₀, x₁, x₂)) ↦ (x₀ + t, x₁ + x₀ * t, x₂)
  let pFst : GaTimesA3 K2.{u} ⟶ Ga K2.{u} := pullback.fst _ _
  let pSnd : GaTimesA3 K2.{u} ⟶ A3 K2.{u} := pullback.snd _ _
  let actMorph : GaTimesA3 K2.{u} ⟶ A3 K2.{u} :=
    homOfVector (pSnd ≫ A3 K2.{u} ↘ Base K2.{u})
      (fun i =>
        let x := pSnd.appTop (coord (Base K2.{u}) i)
        let x0 := pSnd.appTop (coord (Base K2.{u}) (ULift.up (0 : Fin 3)))
        let t := pFst.appTop (coord (Base K2.{u}) ⟨⟩)
        if i.down = 0 then x + t else if i.down = 1 then x + x0 * t else x)
  let μ : GaAction K2.{u} :=
    { act := actMorph
      is_over := homOfVector_over _ _
      unital := by
        apply hom_ext
        · rw [Category.assoc, homOfVector_over, ← Category.assoc, Category.id_comp]
          have h1 : zeroTimesId K2.{u} ≫ pSnd = 𝟙 (A3 K2.{u}) := pullback.lift_snd _ _ _
          rw [h1, Category.id_comp]
        · intro i
          rw [appTop_comp_apply, homOfVector_appTop_coord]
          have hfst : (zeroTimesId K2.{u}).appTop (pFst.appTop (coord (Base K2.{u}) ⟨⟩)) = 0 := by
            rw [← appTop_comp_apply]
            have h1 : zeroTimesId K2.{u} ≫ pFst = A3 K2.{u} ↘ Base K2.{u} ≫ gaZero K2.{u} :=
              pullback.lift_fst _ _ _
            rw [h1, appTop_comp_apply, gaZero, homOfVector_appTop_coord, map_zero]
          have hsnd : ∀ j, (zeroTimesId K2.{u}).appTop (pSnd.appTop (coord (Base K2.{u}) j)) =
              coord (Base K2.{u}) j := by
            intro j
            rw [← appTop_comp_apply]
            have h1 : zeroTimesId K2.{u} ≫ pSnd = 𝟙 (A3 K2.{u}) := pullback.lift_snd _ _ _
            rw [h1, appTop_id_apply]
          rw [appTop_id_apply]
          split_ifs
          · rw [map_add, hsnd, hfst, add_zero]
          · rw [map_add, map_mul, hsnd, hsnd, hfst, mul_zero, add_zero]
          · rw [hsnd] }
  -- μ is free: shear μ is a split monomorphism with retraction ((y, x) ↦ (y₀ - x₀, x))
  have hfree : μ.IsFree := by
    let qFst : pullback (A3 K2.{u} ↘ Base K2.{u}) (A3 K2.{u} ↘ Base K2.{u}) ⟶ A3 K2.{u} :=
      pullback.fst _ _
    let qSnd : pullback (A3 K2.{u} ↘ Base K2.{u}) (A3 K2.{u} ↘ Base K2.{u}) ⟶ A3 K2.{u} :=
      pullback.snd _ _
    let retGa : pullback (A3 K2.{u} ↘ Base K2.{u}) (A3 K2.{u} ↘ Base K2.{u}) ⟶ Ga K2.{u} :=
      homOfVector (qSnd ≫ A3 K2.{u} ↘ Base K2.{u})
        (fun _ => qFst.appTop (coord (Base K2.{u}) (ULift.up (0 : Fin 3))) -
          qSnd.appTop (coord (Base K2.{u}) (ULift.up (0 : Fin 3))))
    let ret : pullback (A3 K2.{u} ↘ Base K2.{u}) (A3 K2.{u} ↘ Base K2.{u}) ⟶ GaTimesA3 K2.{u} :=
      pullback.lift retGa qSnd (by simp [retGa, homOfVector_over])
    have hsplit : shear μ ≫ ret = 𝟙 (GaTimesA3 K2.{u}) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
        apply hom_ext
        · rw [Category.assoc, homOfVector_over, ← Category.assoc]
          have h1 : shear μ ≫ qSnd = pSnd := pullback.lift_snd _ _ _
          rw [h1]
          exact pullback.condition.symm
        · intro i
          rcases i with ⟨⟩
          rw [appTop_comp_apply, homOfVector_appTop_coord, map_sub,
            ← appTop_comp_apply, ← appTop_comp_apply]
          have h1 : shear μ ≫ qFst = μ.act := pullback.lift_fst _ _ _
          have h2 : shear μ ≫ qSnd = pSnd := pullback.lift_snd _ _ _
          rw [h1, h2]
          change actMorph.appTop (coord (Base K2.{u}) (ULift.up (0 : Fin 3))) -
              pSnd.appTop (coord (Base K2.{u}) (ULift.up (0 : Fin 3))) =
            pFst.appTop (coord (Base K2.{u}) ⟨⟩)
          rw [homOfVector_appTop_coord]
          simp
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
        exact pullback.lift_snd _ _ _
    have : IsSplitMono (shear μ) := ⟨⟨⟨ret, hsplit⟩⟩⟩
    exact IsSplitMono.mono (shear μ)
  obtain ⟨φ, hφ, hconj⟩ := hall K2.{u} K2_ringChar_ne_zero μ hfree
  -- Evaluate at t = 1 via oneTimesId : A3 → Ga × A3
  let gaOne : Base K2.{u} ⟶ Ga K2.{u} := homOfVector (𝟙 (Base K2.{u})) (fun _ => 1)
  let oneTimesId : A3 K2.{u} ⟶ GaTimesA3 K2.{u} :=
    pullback.lift (A3 K2.{u} ↘ Base K2.{u} ≫ gaOne) (𝟙 (A3 K2.{u}))
      (by simp [gaOne, homOfVector_over])
  have hone_comm : oneTimesId ≫ idTimes φ hφ.2 = φ ≫ oneTimesId := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc]
      change oneTimesId ≫ (idTimes φ hφ.2 ≫ pFst) = φ ≫ (oneTimesId ≫ pFst)
      have h1 : idTimes φ hφ.2 ≫ pFst = pFst ≫ 𝟙 (Ga K2.{u}) := pullback.lift_fst _ _ _
      have h2 : oneTimesId ≫ pFst = A3 K2.{u} ↘ Base K2.{u} ≫ gaOne := pullback.lift_fst _ _ _
      rw [h1, Category.comp_id, h2, ← Category.assoc, hφ.2]
    · rw [Category.assoc, Category.assoc]
      change oneTimesId ≫ (idTimes φ hφ.2 ≫ pSnd) = φ ≫ (oneTimesId ≫ pSnd)
      have h1 : idTimes φ hφ.2 ≫ pSnd = pSnd ≫ φ := pullback.lift_snd _ _ _
      have h2 : oneTimesId ≫ pSnd = 𝟙 (A3 K2.{u}) := pullback.lift_snd _ _ _
      rw [h1, ← Category.assoc, h2, Category.id_comp, Category.comp_id]
  let act1 : A3 K2.{u} ⟶ A3 K2.{u} := oneTimesId ≫ μ.act
  let tr1 : A3 K2.{u} ⟶ A3 K2.{u} := oneTimesId ≫ translationAction K2.{u}
  have hact1_conj : act1 ≫ φ = φ ≫ tr1 := by
    calc act1 ≫ φ = oneTimesId ≫ (μ.act ≫ φ) := Category.assoc _ _ _
      _ = oneTimesId ≫ (idTimes φ hφ.2 ≫ translationAction K2.{u}) := by rw [hconj]
      _ = (oneTimesId ≫ idTimes φ hφ.2) ≫ translationAction K2.{u} := (Category.assoc _ _ _).symm
      _ = (φ ≫ oneTimesId) ≫ translationAction K2.{u} := by rw [hone_comm]
      _ = φ ≫ tr1 := Category.assoc _ _ _
  have hone_fst : oneTimesId.appTop (pFst.appTop (coord (Base K2.{u}) ⟨⟩)) = 1 := by
    rw [← appTop_comp_apply]
    have h1 : oneTimesId ≫ pFst = A3 K2.{u} ↘ Base K2.{u} ≫ gaOne := pullback.lift_fst _ _ _
    rw [h1, appTop_comp_apply]
    dsimp only [gaOne]
    rw [homOfVector_appTop_coord, map_one]
  have hone_snd : ∀ j, oneTimesId.appTop (pSnd.appTop (coord (Base K2.{u}) j)) =
      coord (Base K2.{u}) j := by
    intro j
    rw [← appTop_comp_apply]
    have h1 : oneTimesId ≫ pSnd = 𝟙 (A3 K2.{u}) := pullback.lift_snd _ _ _
    rw [h1, appTop_id_apply]
  have htr1_over : tr1 ≫ A3 K2.{u} ↘ Base K2.{u} = A3 K2.{u} ↘ Base K2.{u} := by
    dsimp only [tr1, translationAction]
    rw [Category.assoc, homOfVector_over, ← Category.assoc]
    have h1 : oneTimesId ≫ pullback.snd (Ga K2.{u} ↘ Base K2.{u}) (A3 K2.{u} ↘ Base K2.{u}) =
        𝟙 (A3 K2.{u}) := pullback.lift_snd _ _ _
    rw [h1, Category.id_comp]
  have htr1_coord : ∀ i : ULift.{u} (Fin 3),
      tr1.appTop (coord (Base K2.{u}) i) =
        if i.down = 0 then coord (Base K2.{u}) i + 1 else coord (Base K2.{u}) i := by
    intro i
    rw [appTop_comp_apply, translationAction, homOfVector_appTop_coord]
    split_ifs
    · rw [map_add]
      exact congrArg₂ (· + ·) (hone_snd i) hone_fst
    · exact hone_snd i
  have htr1_sq : tr1 ≫ tr1 = 𝟙 (A3 K2.{u}) := by
    apply hom_ext
    · rw [Category.assoc, htr1_over, htr1_over, Category.id_comp]
    · intro i
      rw [appTop_comp_apply, htr1_coord i, appTop_id_apply]
      split_ifs with hi
      · rw [map_add, map_one, htr1_coord i, if_pos hi, add_assoc]
        have h11 : (1 : Γ(A3 K2.{u}, ⊤)) + 1 = 0 := by
          have : (1 : Γ(A3 K2.{u}, ⊤)) + 1 = 2 := by ring
          rw [this, htwo_A3]
        rw [h11, add_zero]
      · rw [htr1_coord i, if_neg hi]
  have hact1_sq : act1 ≫ act1 = 𝟙 (A3 K2.{u}) := by
    have : IsIso φ := hφ.1
    apply (cancel_mono φ).mp
    calc (act1 ≫ act1) ≫ φ = act1 ≫ (act1 ≫ φ) := Category.assoc _ _ _
      _ = act1 ≫ (φ ≫ tr1) := by rw [hact1_conj]
      _ = (act1 ≫ φ) ≫ tr1 := (Category.assoc _ _ _).symm
      _ = (φ ≫ tr1) ≫ tr1 := by rw [hact1_conj]
      _ = φ ≫ (tr1 ≫ tr1) := Category.assoc _ _ _
      _ = 𝟙 (A3 K2.{u}) ≫ φ := by rw [htr1_sq, Category.comp_id, Category.id_comp]
  -- Now evaluate act1 ≫ act1 on coord 1: gives x₁ + 2*x₀ + 1 = x₁ + 1 = x₁, so 1 = 0!
  have hact1_coord0 : act1.appTop (coord (Base K2.{u}) (ULift.up (0 : Fin 3))) =
      coord (Base K2.{u}) (ULift.up (0 : Fin 3)) + 1 := by
    rw [appTop_comp_apply]
    change oneTimesId.appTop (actMorph.appTop (coord (Base K2.{u}) (ULift.up (0 : Fin 3)))) = _
    rw [homOfVector_appTop_coord]
    simp only [↓reduceIte, map_add, hone_snd, hone_fst]
  have hact1_coord1 : act1.appTop (coord (Base K2.{u}) (ULift.up (1 : Fin 3))) =
      coord (Base K2.{u}) (ULift.up (1 : Fin 3)) +
        coord (Base K2.{u}) (ULift.up (0 : Fin 3)) := by
    rw [appTop_comp_apply]
    change oneTimesId.appTop (actMorph.appTop (coord (Base K2.{u}) (ULift.up (1 : Fin 3)))) = _
    rw [homOfVector_appTop_coord]
    have h10 : (1 : Fin 3) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, map_add, map_mul, hone_snd, hone_fst, mul_one]
  have heq1 := congrArg (fun f : A3 K2.{u} ⟶ A3 K2.{u} =>
    f.appTop (coord (Base K2.{u}) (ULift.up (1 : Fin 3)))) hact1_sq
  rw [appTop_comp_apply, appTop_id_apply, hact1_coord1, map_add, hact1_coord1, hact1_coord0] at heq1
  set x0 := coord (Base K2.{u}) (ULift.up (0 : Fin 3))
  set x1 := coord (Base K2.{u}) (ULift.up (1 : Fin 3))
  have h2x0 : x0 + x0 = 0 := by
    have : x0 + x0 = 2 * x0 := by ring
    rw [this, htwo_A3, zero_mul]
  have hx1_eq : x1 + 1 = x1 := by
    calc x1 + 1 = x1 + (x0 + x0) + 1 := by rw [h2x0, add_zero]
      _ = x1 + x0 + (x0 + 1) := by ring
      _ = x1 := heq1
  have h10 : (1 : Γ(A3 K2.{u}, ⊤)) = 0 := by
    rw [← add_left_cancel_iff (a := x1), add_zero]
    exact hx1_eq
  exact hone_ne_zero_A3 h10

end Disproof

end OMA.S_mo_464098

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_464098.main) := OMA.S_mo_464098.disproof_aux
