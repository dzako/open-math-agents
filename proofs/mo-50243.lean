import OMAStatements.S_mo_50243

-- Problem: questions on central simple algebras
-- Upstream: formal-conjectures statements/mo-50243.lean:0 (declaration OMA.S_mo_50243.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section Helpers

open scoped TensorProduct
open MulOpposite

private lemma list_sum_mem_twoSidedIdeal {R : Type*} [Ring R] (I : TwoSidedIdeal R) :
    ∀ l : List R, (∀ x ∈ l, x ∈ I) → l.sum ∈ I
  | [], _ => I.zero_mem
  | x :: xs, hx => by
    simp only [List.sum_cons]
    exact I.add_mem (hx x (List.mem_cons_self))
      (list_sum_mem_twoSidedIdeal I xs fun y hy ↦ hx y (List.mem_cons_of_mem x hy))

private lemma exists_list_mul_eq_one_of_ne_zero {R : Type*} [Ring R] [IsSimpleRing R]
    {x : R} (hx : x ≠ 0) :
    ∃ l : List (R × R), (1 : R) = (l.map fun p ↦ p.1 * x * p.2).sum := by
  let S : Set R := { c | ∃ l : List (R × R), c = (l.map fun p ↦ p.1 * x * p.2).sum }
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' S ⟨[], by simp⟩
    (by
      rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
      exact ⟨l₁ ++ l₂, by simp⟩)
    (by
      rintro _ ⟨l, rfl⟩
      refine ⟨l.map fun p ↦ (-p.1, p.2), ?_⟩
      induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, neg_mul, neg_add_rev] at ih ⊢
        rw [← ih, add_comm])
    (by
      rintro a _ ⟨l, rfl⟩
      refine ⟨l.map fun p ↦ (a * p.1, p.2), ?_⟩
      induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, mul_add] at ih ⊢
        rw [← ih]
        simp only [mul_assoc])
    (by
      rintro _ b ⟨l, rfl⟩
      refine ⟨l.map fun p ↦ (p.1, p.2 * b), ?_⟩
      induction l with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, add_mul] at ih ⊢
        rw [← ih, mul_assoc (p.1 * x) p.2 b])
  have hxJ : x ∈ J := by
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨[(1, 1)], by simp⟩
  have h1 : (1 : R) ∈ J := IsSimpleRing.one_mem_of_ne_zero_mem J hx hxJ
  rwa [TwoSidedIdeal.mem_mk'] at h1

private lemma equivFinsuppOfBasisLeft_lTensor {F B C ι : Type*} [Field F] [Ring B] [Ring C]
    [Algebra F B] [Algebra F C] [DecidableEq ι] (ℬ : Module.Basis ι F B)
    (g : C →ₗ[F] C) (w : B ⊗[F] C) :
    TensorProduct.equivFinsuppOfBasisLeft ℬ (LinearMap.lTensor B g w) =
      (TensorProduct.equivFinsuppOfBasisLeft ℬ w).mapRange g g.map_zero := by
  let e := TensorProduct.equivFinsuppOfBasisLeft (R := F) (M := B) (N := C) ℬ
  apply e.symm.injective
  rw [e.symm_apply_apply]
  have h1 : e.symm ((e w).mapRange g g.map_zero) =
      ((e w).mapRange g g.map_zero).sum fun i c ↦ ℬ i ⊗ₜ[F] c :=
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply ℬ _
  have h2 : w = (e w).sum fun i c ↦ ℬ i ⊗ₜ[F] c := by
    rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply ℬ (e w), e.symm_apply_apply]
  rw [h1]
  conv_lhs => rw [h2]
  rw [Finsupp.sum, map_sum]
  simp only [LinearMap.lTensor_tmul]
  rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  rfl

private def listSandwich {F C : Type*} [Field F] [Ring C] [Algebra F C] :
    List (C × C) → (C →ₗ[F] C)
  | [] => 0
  | p :: ps =>
    { toFun := fun c ↦ p.1 * c * p.2
      map_add' := fun c₁ c₂ ↦ by simp [mul_add, add_mul]
      map_smul' := fun r c ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] } +
      listSandwich ps

private lemma listSandwich_apply {F C : Type*} [Field F] [Ring C] [Algebra F C]
    (l : List (C × C)) (c : C) :
    listSandwich (F := F) l c = (l.map fun p ↦ p.1 * c * p.2).sum := by
  induction l with
  | nil => simp [listSandwich]
  | cons p ps ih =>
    simp only [listSandwich, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      List.map_cons, List.sum_cons, ih]

private lemma lTensor_listSandwich {F B C : Type*} [Field F] [Ring B] [Ring C]
    [Algebra F B] [Algebra F C] (l : List (C × C)) (z : B ⊗[F] C) :
    LinearMap.lTensor B (listSandwich (F := F) l) z =
      (l.map fun p ↦ ((1 : B) ⊗ₜ[F] p.1) * z * ((1 : B) ⊗ₜ[F] p.2)).sum := by
  induction l with
  | nil => simp [listSandwich]
  | cons p ps ih =>
    have h_single : ∀ w : B ⊗[F] C,
        LinearMap.lTensor B
          { toFun := fun c ↦ p.1 * c * p.2
            map_add' := fun c₁ c₂ ↦ by simp [mul_add, add_mul]
            map_smul' := fun r c ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] } w =
          ((1 : B) ⊗ₜ[F] p.1) * w * ((1 : B) ⊗ₜ[F] p.2) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp [Algebra.TensorProduct.tmul_mul_tmul]
      | add u v hu hv => simp [map_add, hu, hv, mul_add, add_mul]
    simp only [listSandwich, LinearMap.lTensor_add, LinearMap.add_apply,
      List.map_cons, List.sum_cons, h_single, ih]

private lemma isSimpleRing_tensorProduct (F B C : Type*) [Field F] [Ring B] [Ring C]
    [Algebra F B] [Algebra F C] [IsSimpleRing B] [IsSimpleRing C] [Algebra.IsCentral F C] :
    IsSimpleRing (B ⊗[F] C) := by
  classical
  let ℬ := Module.Basis.ofVectorSpace F B
  let e := TensorProduct.equivFinsuppOfBasisLeft (R := F) (M := B) (N := C) ℬ
  have hnt : Nontrivial (B ⊗[F] C) := by
    refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
    have he : e (1 ⊗ₜ[F] 1) = 0 := by simpa using congrArg e h
    have h1B : (1 : B) ≠ 0 := one_ne_zero
    have hrepr : ℬ.repr 1 ≠ 0 := fun hr ↦ h1B (ℬ.repr.injective (by simp at hr))
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hrepr
    have hi0 : (ℬ.repr 1) i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have heval := congrArg (fun f : _ →₀ C ↦ f i) he
    simp only [e, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Finsupp.coe_zero,
      Pi.zero_apply, smul_eq_zero] at heval
    rcases heval with hα | h1C
    · exact hi0 hα
    · exact one_ne_zero h1C
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ ?_
  rw [or_iff_not_imp_left]
  intro hI
  rw [← I.one_mem_iff]
  have hex : ∃ n : ℕ, ∃ z ∈ I, z ≠ 0 ∧ (e z).support.card = n := by
    obtain ⟨z, hz, hz0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hI)
    exact ⟨(e z).support.card, z, hz, hz0, rfl⟩
  let n := Nat.find hex
  obtain ⟨z, hzI, hz0, hzcard⟩ := Nat.find_spec hex
  have hfz0 : e z ≠ 0 := fun h ↦ hz0 (e.injective (by simpa using h))
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hfz0
  have hci₀ : e z i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
  obtain ⟨l, hl⟩ := exists_list_mul_eq_one_of_ne_zero hci₀
  let g : C →ₗ[F] C := listSandwich (F := F) l
  let z' : B ⊗[F] C := LinearMap.lTensor B g z
  have hz'eq : z' = (l.map fun p ↦ ((1 : B) ⊗ₜ[F] p.1) * z * ((1 : B) ⊗ₜ[F] p.2)).sum :=
    lTensor_listSandwich l z
  have hz'I : z' ∈ I := by
    rw [hz'eq]
    refine list_sum_mem_twoSidedIdeal I _ fun u hu ↦ ?_
    simp only [List.mem_map] at hu
    obtain ⟨p, _, rfl⟩ := hu
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hzI)
  have hez' : e z' = (e z).mapRange g g.map_zero := equivFinsuppOfBasisLeft_lTensor ℬ g z
  have hz'i₀ : e z' i₀ = 1 := by
    rw [hez', Finsupp.mapRange_apply]
    change listSandwich l (e z i₀) = 1
    rw [listSandwich_apply]
    exact hl.symm
  have hz'0 : z' ≠ 0 := fun h ↦ by
    have := congrArg (fun x ↦ e x i₀) h
    simp [hz'i₀] at this
  have hsupp_sub : (e z').support ⊆ (e z).support := by
    rw [hez']
    exact Finsupp.support_mapRange
  have hz'card : (e z').support.card = n := by
    have hle : (e z').support.card ≤ n := by
      dsimp only [n]
      rw [← hzcard]
      exact Finset.card_le_card hsupp_sub
    have hge : n ≤ (e z').support.card := Nat.find_min' hex ⟨z', hz'I, hz'0, rfl⟩
    exact le_antisymm hle hge
  have hcomm : ∀ x : C, ∀ i, x * (e z' i) = (e z' i) * x := by
    intro x i
    let hx : C →ₗ[F] C :=
      { toFun := fun c ↦ x * c - c * x
        map_add' := fun c₁ c₂ ↦ by simp [mul_add, add_mul]; abel
        map_smul' := fun r c ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
    have hweq_all : ∀ w₀ : B ⊗[F] C,
        LinearMap.lTensor B hx w₀ = ((1 : B) ⊗ₜ[F] x) * w₀ - w₀ * ((1 : B) ⊗ₜ[F] x) := by
      intro w₀
      induction w₀ using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp [hx, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sub]
      | add u v hu hv =>
        simp only [map_add, hu, hv, mul_add, add_mul]
        abel
    let w := LinearMap.lTensor B hx z'
    have hwI : w ∈ I := by
      rw [show w = ((1 : B) ⊗ₜ[F] x) * z' - z' * ((1 : B) ⊗ₜ[F] x) from hweq_all z']
      exact I.sub_mem (I.mul_mem_left _ _ hz'I) (I.mul_mem_right _ _ hz'I)
    have hew : e w = (e z').mapRange hx hx.map_zero := equivFinsuppOfBasisLeft_lTensor ℬ hx z'
    have hw_sub : (e w).support ⊆ (e z').support := by
      rw [hew]; exact Finsupp.support_mapRange
    have hi₀_mem : i₀ ∈ (e z').support := by
      rw [Finsupp.mem_support_iff, hz'i₀]; exact one_ne_zero
    have hi₀_not : i₀ ∉ (e w).support := by
      rw [hew, Finsupp.mem_support_iff, Finsupp.mapRange_apply]
      simp [hx, hz'i₀]
    have hlt : (e w).support.card < n := by
      rw [← hz'card]
      exact Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hw_sub, fun heq ↦ hi₀_not (heq ▸ hi₀_mem)⟩)
    have hw0 : w = 0 := by
      by_contra hne
      exact Nat.find_min hex hlt ⟨w, hwI, hne, rfl⟩
    have hewi := congrArg (fun f ↦ e f i) hw0
    rw [hew, map_zero, Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] at hewi
    exact sub_eq_zero.mp hewi
  have hcenter : ∀ i, ∃ α : F, e z' i = algebraMap F C α := fun i ↦
    (Algebra.IsCentral.mem_center_iff F).mp (Subalgebra.mem_center_iff.mpr fun x ↦ hcomm x i)
  choose α hα using hcenter
  let b' : B := ∑ i ∈ (e z').support, α i • ℬ i
  have hz'_tmul : z' = b' ⊗ₜ[F] (1 : C) := by
    have hez'_eq : z' = (e z').sum fun i c ↦ ℬ i ⊗ₜ[F] c := by
      rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply ℬ (e z'), e.symm_apply_apply]
    rw [hez'_eq, Finsupp.sum]
    simp_rw [hα, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    rfl
  have hb'0 : b' ≠ 0 := fun h ↦ hz'0 (by rw [hz'_tmul, h, TensorProduct.zero_tmul])
  obtain ⟨m, hm⟩ := exists_list_mul_eq_one_of_ne_zero hb'0
  have h_tmul_list : ∀ ms : List (B × B),
      (ms.map fun p ↦ p.1 * b' * p.2).sum ⊗ₜ[F] (1 : C) =
        (ms.map fun p ↦ (p.1 ⊗ₜ[F] (1 : C)) * (b' ⊗ₜ[F] (1 : C)) * (p.2 ⊗ₜ[F] (1 : C))).sum := by
    intro ms
    induction ms with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, TensorProduct.add_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, ih]
  have h1eq : (1 : B ⊗[F] C) =
      (m.map fun p ↦ (p.1 ⊗ₜ[F] (1 : C)) * z' * (p.2 ⊗ₜ[F] (1 : C))).sum := by
    rw [hz'_tmul]
    change (1 : B) ⊗ₜ[F] (1 : C) = _
    rw [hm, h_tmul_list m]
  rw [h1eq]
  refine list_sum_mem_twoSidedIdeal I _ fun u hu ↦ ?_
  simp only [List.mem_map] at hu
  obtain ⟨p, _, rfl⟩ := hu
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hz'I)

private noncomputable def actHom {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (B : Subalgebra F A) : B ⊗[F] Aᵐᵒᵖ →ₐ[F] Module.End F A :=
  (AlgHom.mulLeftRight F A).comp (Algebra.TensorProduct.map B.val (AlgHom.id F Aᵐᵒᵖ))

private lemma actHom_apply {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (B : Subalgebra F A) (b : B) (a x : A) :
    actHom B (b ⊗ₜ[F] op a) x = (b : A) * x * a := by
  dsimp [actHom]
  rw [AlgHom.mulLeftRight_apply]
  rfl

private lemma isotypic_finrank_eq (F R A : Type*) [Field F] [Ring R] [Algebra F R]
    [IsSimpleRing R] [IsArtinianRing R] [Module.Finite F R]
    [AddCommGroup A] [Module F A] [Module R A] [IsScalarTower F R A]
    [Module.Finite F A] [Nontrivial A] :
    Module.finrank F R * Module.finrank F (Module.End R A) =
      Module.finrank F A * Module.finrank F A := by
  have : Module.Finite R A := Module.Finite.of_restrictScalars_finite F R A
  have : IsSemisimpleModule R A := inferInstance
  have : IsIsotypic R R := IsSimpleRing.isIsotypic R R
  have : IsIsotypic R A := IsSimpleRing.isIsotypic R A
  obtain ⟨s, hs, I, hI, ⟨eR⟩⟩ := (IsSimpleRing.isIsotypic R R).linearEquiv_fun
  obtain ⟨t, ht, J, hJ, ⟨eA⟩⟩ := (IsSimpleRing.isIsotypic R A).linearEquiv_fun
  obtain ⟨J', ⟨eJJ'⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule R J
  have : IsSimpleModule R J' := (eJJ'.isSimpleModule_iff).mp hJ
  obtain ⟨eJ'I⟩ := (IsSimpleRing.isIsotypic R R I) J'
  let eA' : A ≃ₗ[R] (Fin t → I) :=
    eA.trans (LinearEquiv.piCongrRight fun _ ↦ eJJ'.trans eJ'I)
  let D := Module.End R I
  have : IsScalarTower F R I := Submodule.isScalarTower I
  have : Module.Finite F I :=
    Module.Finite.of_injective (I.subtype.restrictScalars F) I.subtype_injective
  have eEndR : Rᵐᵒᵖ ≃ₐ[F] Matrix (Fin s) (Fin s) D :=
    (AlgEquiv.moduleEndSelf F).trans ((eR.conjAlgEquiv F).trans (endVecAlgEquivMatrixEnd (Fin s) F R I))
  have hdimR1 : Module.finrank F R = s * s * Module.finrank F D := by
    rw [(MulOpposite.opLinearEquiv F).finrank_eq, eEndR.toLinearEquiv.finrank_eq,
      Module.finrank_matrix, Fintype.card_fin]
  have hdimR2 : Module.finrank F R = s * Module.finrank F I := by
    rw [(eR.restrictScalars F).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hdimA : Module.finrank F A = t * Module.finrank F I := by
    rw [(eA'.restrictScalars F).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have eEndA : Module.End R A ≃ₐ[F] Matrix (Fin t) (Fin t) D :=
    (eA'.conjAlgEquiv F).trans (endVecAlgEquivMatrixEnd (Fin t) F R I)
  have hdimEndA : Module.finrank F (Module.End R A) = t * t * Module.finrank F D := by
    rw [eEndA.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin]
  have hs0 : s ≠ 0 := NeZero.ne s
  have hdimI : Module.finrank F I = s * Module.finrank F D := by
    have h := hdimR2.symm.trans hdimR1
    rw [mul_assoc] at h
    exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hs0) h
  calc Module.finrank F R * Module.finrank F (Module.End R A)
      = (s * s * Module.finrank F D) * (t * t * Module.finrank F D) := by rw [hdimR1, hdimEndA]
    _ = (t * (s * Module.finrank F D)) * (t * (s * Module.finrank F D)) := by ring
    _ = Module.finrank F A * Module.finrank F A := by rw [hdimA, hdimI]

private lemma double_centralizer_finrank {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [IsSimpleRing A] [Algebra.IsCentral F A] [Module.Finite F A]
    (B : Subalgebra F A) [IsSimpleRing B] :
    Module.finrank F B * Module.finrank F (Subalgebra.centralizer F (B : Set A)) =
      Module.finrank F A := by
  let R := B ⊗[F] Aᵐᵒᵖ
  have : IsSimpleRing R := isSimpleRing_tensorProduct F B Aᵐᵒᵖ
  have : Module.Finite F B := Module.Finite.of_injective B.toSubmodule.subtype Subtype.val_injective
  have : Module.Finite F Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv F)
  have : Module.Finite F R := inferInstance
  have : IsArtinianRing R := IsArtinianRing.of_finite F R
  let φ : R →ₐ[F] Module.End F A := actHom B
  letI : Module R A := Module.compHom A φ.toRingHom
  have hsmul_tmul : ∀ (b : B) (a x : A), (b ⊗ₜ[F] op a) • x = (b : A) * x * a :=
    actHom_apply B
  have : IsScalarTower F R A :=
    { smul_assoc := fun r y x ↦ by
        change φ (r • y) x = r • φ y x
        rw [Algebra.smul_def (A := R), map_mul, φ.commutes, Module.End.mul_apply,
          Module.algebraMap_end_apply] }
  let C := Subalgebra.centralizer F (B : Set A)
  let ψ : C ≃ₐ[F] Module.End R A :=
    { toFun := fun c ↦
        { toFun := fun x ↦ (c : A) * x
          map_add' := fun x y ↦ mul_add _ _ _
          map_smul' := fun r x ↦ by
            simp only [RingHom.id_apply]
            induction r using TensorProduct.induction_on with
            | zero =>
              change (c : A) * φ 0 x = φ 0 ((c : A) * x)
              rw [map_zero]
              simp
            | tmul b a =>
              obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
              rw [hsmul_tmul, hsmul_tmul]
              have hbc : (b : A) * (c : A) = (c : A) * (b : A) :=
                ((Subalgebra.mem_centralizer_iff F).mp c.2) b b.2
              simp only [← mul_assoc, hbc]
            | add r₁ r₂ hr₁ hr₂ =>
              simp only [add_smul, mul_add] at hr₁ hr₂ ⊢
              rw [hr₁, hr₂] }
      invFun := fun f ↦
        ⟨f 1, (Subalgebra.mem_centralizer_iff F).mpr fun b hb ↦ by
          have h1 : ((⟨b, hb⟩ : B) ⊗ₜ[F] (1 : Aᵐᵒᵖ)) • (1 : A) = (b : A) := by
            rw [← op_one, hsmul_tmul, mul_one, mul_one]
          have h2 : ((1 : B) ⊗ₜ[F] op b) • (1 : A) = (b : A) := by
            rw [hsmul_tmul, OneMemClass.coe_one, one_mul, one_mul]
          calc b * f 1
              = ((⟨b, hb⟩ : B) ⊗ₜ[F] (1 : Aᵐᵒᵖ)) • f 1 := by rw [← op_one, hsmul_tmul, mul_one]
            _ = f (((⟨b, hb⟩ : B) ⊗ₜ[F] (1 : Aᵐᵒᵖ)) • 1) := (f.map_smul _ _).symm
            _ = f ((1 : B) ⊗ₜ[F] op b • 1) := by rw [h1, h2]
            _ = ((1 : B) ⊗ₜ[F] op b) • f 1 := f.map_smul _ _
            _ = f 1 * b := by rw [hsmul_tmul, OneMemClass.coe_one, one_mul]⟩
      left_inv := fun c ↦ by ext; simp
      right_inv := fun f ↦ by
        ext x
        calc f 1 * x
            = ((1 : B) ⊗ₜ[F] op x) • f 1 := by rw [hsmul_tmul, OneMemClass.coe_one, one_mul]
          _ = f (((1 : B) ⊗ₜ[F] op x) • 1) := (f.map_smul _ _).symm
          _ = f x := by rw [hsmul_tmul, OneMemClass.coe_one, one_mul, one_mul]
      map_mul' := fun c₁ c₂ ↦ by ext x; simp [mul_assoc]
      map_add' := fun c₁ c₂ ↦ by ext x; simp [add_mul]
      commutes' := fun r ↦ by ext x; simp [Algebra.smul_def] }
  have hdimEnd : Module.finrank F C = Module.finrank F (Module.End R A) :=
    ψ.toLinearEquiv.finrank_eq
  have hdimR_prod : Module.finrank F R = Module.finrank F B * Module.finrank F A := by
    rw [Module.finrank_tensorProduct, ← (MulOpposite.opLinearEquiv F (M := A)).finrank_eq]
  have hiso := isotypic_finrank_eq F R A
  have hdimA0 : Module.finrank F A ≠ 0 := Module.finrank_pos.ne'
  have hsq : Module.finrank F B * Module.finrank F C * Module.finrank F A =
      Module.finrank F A * Module.finrank F A := by
    calc Module.finrank F B * Module.finrank F C * Module.finrank F A
        = (Module.finrank F B * Module.finrank F A) * Module.finrank F C := by ring
      _ = Module.finrank F R * Module.finrank F (Module.End R A) := by
          rw [hdimR_prod, hdimEnd]
      _ = Module.finrank F A * Module.finrank F A := hiso
  exact Nat.mul_right_cancel (Nat.pos_of_ne_zero hdimA0) hsq

private lemma finrank_eq_of_ringEquiv {R₁ R₂ M : Type*} [Ring R₁] [Ring R₂]
    [AddCommGroup M] [Module R₁ M] [Module R₂ M] (e : R₁ ≃+* R₂)
    (hsmul : ∀ (r : R₁) (m : M), e r • m = r • m) :
    Module.finrank R₁ M = Module.finrank R₂ M := by
  have hli : ∀ (s : Set M),
      LinearIndependent R₁ (Subtype.val : s → M) ↔
        LinearIndependent R₂ (Subtype.val : s → M) := by
    intro s
    constructor
    · intro h
      rw [linearIndependent_iff'] at h ⊢
      intro t g hg i hi
      have h' := h t (fun x ↦ e.symm (g x)) (by
        rw [← hg]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← hsmul, e.apply_symm_apply]) i hi
      exact e.symm.injective (by simpa using h')
    · intro h
      rw [linearIndependent_iff'] at h ⊢
      intro t g hg i hi
      have h' := h t (fun x ↦ e (g x)) (by
        rw [← hg]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hsmul]) i hi
      exact e.injective (by simpa using h')
  have hrank : Module.rank R₁ M = Module.rank R₂ M := by
    rw [Module.rank_def, Module.rank_def]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun s ↦ ?_
      refine le_ciSup_of_le Cardinal.bddAbove_of_small ⟨s.1, (hli s.1).mp s.2⟩ le_rfl
    · refine ciSup_le fun s ↦ ?_
      refine le_ciSup_of_le Cardinal.bddAbove_of_small ⟨s.1, (hli s.1).mpr s.2⟩ le_rfl
  simp only [Module.finrank, hrank]

private lemma mem_of_comm_of_isMaximalSubfield {F Δ : Type} [Field F] [DivisionRing Δ]
    [Algebra F Δ] (K : Subalgebra F Δ) (hK : OMA.S_mo_50243.IsMaximalSubfield K)
    {z : Δ} (hz : ∀ y ∈ K, y * z = z * y) : z ∈ K := by
  let S := Algebra.adjoin F (insert z (K : Set Δ))
  have hS_comm : ∀ a b : S, a * b = b * a := by
    intro a b
    ext
    change (a : Δ) * (b : Δ) = (b : Δ) * (a : Δ)
    have hset : ∀ x ∈ insert z (K : Set Δ), ∀ y ∈ insert z (K : Set Δ), x * y = y * x := by
      rintro x (rfl | hx) y (rfl | hy)
      · rfl
      · exact (hz y hy).symm
      · exact hz x hx
      · exact congrArg Subtype.val (hK.1 ⟨x, hx⟩ ⟨y, hy⟩)
    have ha := a.2
    have hb := b.2
    refine Algebra.adjoin_induction (fun x hx ↦ ?_) (fun r ↦ ?_) (fun x y _ _ hx hy ↦ ?_)
      (fun x y _ _ hx hy ↦ ?_) ha
    · refine Algebra.adjoin_induction (fun y hy ↦ hset x hx y hy) (fun r ↦ ?_)
        (fun u v _ _ hu hv ↦ ?_) (fun u v _ _ hu hv ↦ ?_) hb
      · simp [Algebra.commutes]
      · rw [mul_add, add_mul, hu, hv]
      · rw [← mul_assoc, hu, mul_assoc, hv, ← mul_assoc]
    · simp [Algebra.commutes]
    · rw [add_mul, mul_add, hx, hy]
    · rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  have hKS : K ≤ S := fun x hx ↦ Algebra.subset_adjoin (Set.mem_insert_of_mem z hx)
  have hSK : S = K := hK.2 S hS_comm hKS
  rw [← hSK]
  exact Algebra.subset_adjoin (Set.mem_insert z (K : Set Δ))

private lemma finrank_division_of_isMaximalSubfield {F Δ : Type} [Field F] [DivisionRing Δ]
    [Algebra F Δ] [Module.Finite F Δ] (K : Subalgebra F Δ)
    (hK : OMA.S_mo_50243.IsMaximalSubfield K) :
    Module.finrank F Δ =
      Module.finrank F ↥(Subalgebra.center F Δ) * (Module.finrank K Δ) ^ 2 := by
  have hZ_inv : ∀ z : Δ, z ∈ Subalgebra.center F Δ → z ≠ 0 → z⁻¹ ∈ Subalgebra.center F Δ := by
    intro z hz hz0
    rw [Subalgebra.mem_center_iff] at hz ⊢
    intro a
    calc a * z⁻¹
        = z⁻¹ * (z * a) * z⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
      _ = z⁻¹ * (a * z) * z⁻¹ := by rw [hz a]
      _ = z⁻¹ * a := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
  let Zsf : Subfield Δ :=
    { (Subalgebra.center F Δ).toSubring with
      inv_mem' := fun {z} hz ↦ by
        by_cases hz0 : z = 0
        · subst hz0; rw [inv_zero]; exact (Subalgebra.center F Δ).zero_mem
        · exact hZ_inv z hz hz0 }
  letI : Field ↥Zsf :=
    { (inferInstance : DivisionRing ↥Zsf) with
      mul_comm := fun a b ↦ by
        ext
        change (a : Δ) * (b : Δ) = (b : Δ) * (a : Δ)
        exact ((Subalgebra.mem_center_iff (R := F)).mp a.2 b.1).symm }
  have hK_inv : ∀ x : Δ, x ∈ K → x ≠ 0 → x⁻¹ ∈ K := by
    intro x hx hx0
    refine mem_of_comm_of_isMaximalSubfield K hK fun y hy ↦ ?_
    have hxy : x * y = y * x := congrArg Subtype.val (hK.1 ⟨x, hx⟩ ⟨y, hy⟩)
    calc y * x⁻¹
        = x⁻¹ * (x * y) * x⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
      _ = x⁻¹ * (y * x) * x⁻¹ := by rw [hxy]
      _ = x⁻¹ * y := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
  let Ksf : Subfield Δ :=
    { K.toSubring with
      inv_mem' := fun {x} hx ↦ by
        by_cases hx0 : x = 0
        · subst hx0; rw [inv_zero]; exact K.zero_mem
        · exact hK_inv x hx hx0 }
  have hZK_set : (Zsf : Set Δ) ≤ (Ksf : Set Δ) := fun z hz ↦
    mem_of_comm_of_isMaximalSubfield K hK fun y _ ↦
      (Subalgebra.mem_center_iff (R := F)).mp hz y
  letI : Algebra F ↥Zsf :=
    RingHom.toAlgebra
      { toFun := fun r ↦ ⟨algebraMap F Δ r, Subalgebra.algebraMap_mem _ _⟩
        map_one' := by ext; simp
        map_mul' := fun a b ↦ by ext; simp
        map_zero' := by ext; simp
        map_add' := fun a b ↦ by ext; simp }
  letI : Algebra ↥Zsf Δ :=
    { smul := fun z d ↦ (z : Δ) * d
      algebraMap := Zsf.subtype
      commutes' := fun z d ↦ ((Subalgebra.mem_center_iff (R := F)).mp z.2 d).symm
      smul_def' := fun _ _ ↦ rfl }
  have : IsScalarTower F ↥Zsf Δ :=
    ⟨fun r z d ↦ by
      have h1 : ((r • z : ↥Zsf) : Δ) = algebraMap F Δ r * (z : Δ) := by
        rw [Algebra.smul_def]
        rfl
      change ((r • z : ↥Zsf) : Δ) * d = r • ((z : Δ) * d)
      rw [h1, Algebra.smul_def, mul_assoc]⟩
  have hZ_central : Algebra.IsCentral ↥Zsf Δ :=
    ⟨fun z hz ↦ by
      rw [Subalgebra.mem_center_iff] at hz
      have hzZ : z ∈ Zsf := (Subalgebra.mem_center_iff (R := F)).mpr hz
      exact Algebra.mem_bot.mpr ⟨⟨z, hzZ⟩, rfl⟩⟩
  have : Module.Finite ↥Zsf Δ := Module.Finite.of_restrictScalars_finite F ↥Zsf Δ
  let Kalg : Subalgebra ↥Zsf Δ :=
    { Ksf.toSubring with
      algebraMap_mem' := fun z ↦ hZK_set z.2 }
  have : IsSimpleRing Kalg := by
    have eK : ↥Ksf ≃+* ↥Kalg :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact IsSimpleRing.of_ringEquiv eK inferInstance
  have hcent : Subalgebra.centralizer ↥Zsf (Kalg : Set Δ) = Kalg := by
    ext x
    rw [Subalgebra.mem_centralizer_iff ↥Zsf]
    exact ⟨fun hx ↦ mem_of_comm_of_isMaximalSubfield K hK fun y hy ↦ hx y hy,
      fun hx y hy ↦ congrArg Subtype.val (hK.1 ⟨y, hy⟩ ⟨x, hx⟩)⟩
  have hdc := double_centralizer_finrank Kalg
  rw [hcent] at hdc
  letI : Algebra ↥Zsf ↥Ksf :=
    { smul := fun z k ↦ ⟨(z : Δ) * (k : Δ), Ksf.mul_mem (hZK_set z.2) k.2⟩
      algebraMap :=
        { toFun := fun z ↦ ⟨z.1, hZK_set z.2⟩
          map_one' := by ext; simp
          map_mul' := fun _ _ ↦ by ext; simp
          map_zero' := by ext; simp
          map_add' := fun _ _ ↦ by ext; simp }
      commutes' := fun z k ↦ by
        ext
        exact ((Subalgebra.mem_center_iff (R := F)).mp z.2 k.1).symm
      smul_def' := fun _ _ ↦ rfl }
  letI : IsScalarTower ↥Zsf ↥Ksf Δ :=
    ⟨fun z k d ↦ by
      change ((z : Δ) * (k : Δ)) * d = (z : Δ) * ((k : Δ) * d)
      rw [mul_assoc]⟩
  have hKalg_eq : Module.finrank ↥Zsf Kalg = Module.finrank ↥Zsf ↥Ksf := by
    let e : Kalg ≃ₗ[↥Zsf] ↥Ksf :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq
  rw [hKalg_eq] at hdc
  have htower : Module.finrank ↥Zsf ↥Ksf * Module.finrank ↥Ksf Δ = Module.finrank ↥Zsf Δ :=
    Module.finrank_mul_finrank ↥Zsf ↥Ksf Δ
  have : Module.Finite ↥Zsf ↥Ksf := by
    have : Module.Finite ↥Zsf Kalg :=
      Module.Finite.of_injective Kalg.toSubmodule.subtype Kalg.toSubmodule.subtype_injective
    let e : Kalg ≃ₗ[↥Zsf] ↥Ksf :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.equiv e
  have hpos : 0 < Module.finrank ↥Zsf ↥Ksf := Module.finrank_pos
  have hKsf_eq : Module.finrank ↥Ksf Δ = Module.finrank ↥Zsf ↥Ksf :=
    Nat.mul_left_cancel hpos (htower.trans hdc.symm)
  have hΔZ : Module.finrank ↥Zsf Δ = (Module.finrank ↥Ksf Δ) ^ 2 := by
    rw [← hdc, ← hKsf_eq, sq]
  have hK_eq : Module.finrank K Δ = Module.finrank ↥Ksf Δ := by
    let e : ↥K ≃+* ↥Ksf :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact finrank_eq_of_ringEquiv e fun _ _ ↦ rfl
  have hZ_eq : Module.finrank F ↥Zsf = Module.finrank F ↥(Subalgebra.center F Δ) := by
    let e : ↥Zsf ≃ₗ[F] ↥(Subalgebra.center F Δ) :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r x ↦ by
          ext
          change ((r • x : ↥Zsf) : Δ) = (r • (⟨x.1, x.2⟩ : ↥(Subalgebra.center F Δ)) : Δ)
          rw [Algebra.smul_def, Algebra.smul_def]
          rfl }
    exact e.finrank_eq
  rw [← Module.finrank_mul_finrank F ↥Zsf Δ, hZ_eq, hΔZ, hK_eq]

private lemma finrank_center_matrix_eq {F A Δ : Type*} [Field F] [Ring A] [Algebra F A]
    [DivisionRing Δ] [Algebra F Δ] [Nontrivial A] {n : ℕ}
    (e : A ≃ₐ[F] Matrix (Fin n) (Fin n) Δ) :
    Module.finrank F ↥(Subalgebra.center F Δ) = Module.finrank F ↥(Subalgebra.center F A) := by
  have hn_nt : Nontrivial (Matrix (Fin n) (Fin n) Δ) := Equiv.nontrivial e.symm.toEquiv
  have hne : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact not_subsingleton (Matrix (Fin n) (Fin n) Δ) inferInstance
  let f : Subalgebra.center F Δ ≃ₐ[F] Subalgebra.center F (Matrix (Fin n) (Fin n) Δ) :=
    { toFun := fun x ↦ ⟨Matrix.scalar (Fin n) (x : Δ), by
        rw [Matrix.subalgebraCenter_eq_scalarAlgHom_map, Subalgebra.mem_map]
        exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun M ↦ ⟨(M : Matrix (Fin n) (Fin n) Δ) (Classical.arbitrary (Fin n))
          (Classical.arbitrary (Fin n)), by
        have hM : (M : Matrix (Fin n) (Fin n) Δ) ∈
            (Subalgebra.center F Δ).map (Matrix.scalarAlgHom (Fin n) F) :=
          Matrix.subalgebraCenter_eq_scalarAlgHom_map (R := F) (A := Δ) (n := Fin n) ▸ M.2
        rw [Subalgebra.mem_map] at hM
        obtain ⟨x, hx, hMx⟩ := hM
        have : (M : Matrix (Fin n) (Fin n) Δ) (Classical.arbitrary (Fin n))
            (Classical.arbitrary (Fin n)) = x := by
          rw [← hMx]
          simp
        rwa [this]⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun M ↦ by
        ext i j
        have hM : (M : Matrix (Fin n) (Fin n) Δ) ∈
            (Subalgebra.center F Δ).map (Matrix.scalarAlgHom (Fin n) F) :=
          Matrix.subalgebraCenter_eq_scalarAlgHom_map (R := F) (A := Δ) (n := Fin n) ▸ M.2
        rw [Subalgebra.mem_map] at hM
        obtain ⟨x, _, hMx⟩ := hM
        change Matrix.scalar (Fin n)
          ((M : Matrix (Fin n) (Fin n) Δ) (Classical.arbitrary (Fin n))
            (Classical.arbitrary (Fin n))) i j = (M : Matrix (Fin n) (Fin n) Δ) i j
        rw [← hMx]
        simp [Matrix.scalar_apply]
      map_mul' := fun x y ↦ by ext; simp [Matrix.scalar_apply]
      map_add' := fun x y ↦ by ext; simp [Matrix.scalar_apply]
      commutes' := fun r ↦ by
        ext i j
        change Matrix.scalar (Fin n) (algebraMap F Δ r) i j =
          algebraMap F (Matrix (Fin n) (Fin n) Δ) r i j
        rw [Matrix.scalar_apply, Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply] }
  let g : Subalgebra.center F A ≃ₐ[F] Subalgebra.center F (Matrix (Fin n) (Fin n) Δ) :=
    { toFun := fun x ↦ ⟨e x.1, (MulEquivClass.apply_mem_center_iff e).mpr x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, (MulEquivClass.apply_mem_center_iff e.symm).mpr y.2⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp
      map_mul' := fun x y ↦ by ext; simp
      map_add' := fun x y ↦ by ext; simp
      commutes' := fun r ↦ by ext; simp }
  exact (f.trans g.symm).toLinearEquiv.finrank_eq

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_50243.main := by
  intro F A ΔA ΔB ΔC _ _ _ _ _ _ B _ n m k _ _ _ _ _ _ eA eB eC KA KB KC hKA hKB hKC
  let C := Subalgebra.centralizer F (B : Set A)
  have hBC_dim : Module.finrank F B * Module.finrank F C = Module.finrank F A :=
    double_centralizer_finrank B
  have hA_dim : Module.finrank F A = n ^ 2 * Module.finrank F ΔA := by
    rw [eA.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  have hB_dim : Module.finrank F B = m ^ 2 * Module.finrank F ΔB := by
    rw [eB.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  have hC_dim : Module.finrank F C = k ^ 2 * Module.finrank F ΔC := by
    rw [eC.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin, sq]
  have h1 : m ^ 2 * Module.finrank F ΔB * (k ^ 2 * Module.finrank F ΔC) =
      n ^ 2 * Module.finrank F ΔA := by
    rw [← hB_dim, ← hC_dim, ← hA_dim, hBC_dim]
  refine ⟨h1, ?_⟩
  have hC_nt : Nontrivial C := inferInstance
  have hk_ne : Nonempty (Fin k) := by
    have : Nontrivial (Matrix (Fin k) (Fin k) ΔC) := Equiv.nontrivial eC.symm.toEquiv
    by_contra h
    rw [not_nonempty_iff] at h
    exact not_subsingleton (Matrix (Fin k) (Fin k) ΔC) inferInstance
  have hC_simple : IsSimpleRing C := IsSimpleRing.of_ringEquiv eC.symm.toRingEquiv inferInstance
  have hCB_dim : Module.finrank F C * Module.finrank F (Subalgebra.centralizer F (C : Set A)) =
      Module.finrank F A :=
    double_centralizer_finrank C
  have hC_fin : Module.Finite F C := Module.Finite.of_injective C.toSubmodule.subtype Subtype.val_injective
  have hC_pos : 0 < Module.finrank F C := Module.finrank_pos
  have h_eq_dim : Module.finrank F (Subalgebra.centralizer F (C : Set A)) = Module.finrank F B := by
    have hmul : Module.finrank F C * Module.finrank F (Subalgebra.centralizer F (C : Set A)) =
        Module.finrank F C * Module.finrank F B := by
      rw [hCB_dim, ← hBC_dim, mul_comm]
    exact Nat.mul_left_cancel hC_pos hmul
  have h_le_CC : B ≤ Subalgebra.centralizer F (C : Set A) :=
    Subalgebra.le_centralizer_centralizer F
  have h_CC_eq : Subalgebra.centralizer F (C : Set A) = B := by
    have h_fin_CC : Module.Finite F (Subalgebra.centralizer F (C : Set A)) :=
      Module.Finite.of_injective (Subalgebra.centralizer F (C : Set A)).toSubmodule.subtype
        Subtype.val_injective
    have hsub : B.toSubmodule ≤ (Subalgebra.centralizer F (C : Set A)).toSubmodule := h_le_CC
    have heq_sub := Submodule.eq_of_le_of_finrank_eq hsub h_eq_dim.symm
    exact SetLike.coe_injective (congrArg SetLike.coe heq_sub).symm
  have hΔA_fin : Module.Finite F ΔA := by
    have : Module.Finite F (Matrix (Fin n) (Fin n) ΔA) := Module.Finite.equiv eA.toLinearEquiv
    have hn_ne : Nonempty (Fin n) := by
      have : Nontrivial (Matrix (Fin n) (Fin n) ΔA) := Equiv.nontrivial eA.symm.toEquiv
      by_contra h
      rw [not_nonempty_iff] at h
      exact not_subsingleton (Matrix (Fin n) (Fin n) ΔA) inferInstance
    let i₀ := Classical.arbitrary (Fin n)
    exact Module.Finite.of_surjective (Matrix.entryLinearMap F ΔA i₀ i₀)
      fun d ↦ ⟨fun _ _ ↦ d, rfl⟩
  have hΔB_fin : Module.Finite F ΔB := by
    have : Module.Finite F B := Module.Finite.of_injective B.toSubmodule.subtype Subtype.val_injective
    have : Module.Finite F (Matrix (Fin m) (Fin m) ΔB) := Module.Finite.equiv eB.toLinearEquiv
    have hm_ne : Nonempty (Fin m) := by
      have : Nontrivial (Matrix (Fin m) (Fin m) ΔB) := Equiv.nontrivial eB.symm.toEquiv
      by_contra h
      rw [not_nonempty_iff] at h
      exact not_subsingleton (Matrix (Fin m) (Fin m) ΔB) inferInstance
    let i₀ := Classical.arbitrary (Fin m)
    exact Module.Finite.of_surjective (Matrix.entryLinearMap F ΔB i₀ i₀)
      fun d ↦ ⟨fun _ _ ↦ d, rfl⟩
  have hΔC_fin : Module.Finite F ΔC := by
    have : Module.Finite F (Matrix (Fin k) (Fin k) ΔC) := Module.Finite.equiv eC.toLinearEquiv
    let i₀ := Classical.arbitrary (Fin k)
    exact Module.Finite.of_surjective (Matrix.entryLinearMap F ΔC i₀ i₀)
      fun d ↦ ⟨fun _ _ ↦ d, rfl⟩
  have hZA : Module.finrank F ↥(Subalgebra.center F ΔA) = 1 := by
    rw [finrank_center_matrix_eq eA, Algebra.IsCentral.center_eq_bot F A, Subalgebra.finrank_bot]
  have hZB_eq : Module.finrank F ↥(Subalgebra.center F ΔB) =
      Module.finrank F ↥(B ⊓ C) := by
    rw [finrank_center_matrix_eq eB]
    let e : Subalgebra.center F B ≃ₐ[F] ↥(B ⊓ C) :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, (Subalgebra.mem_centralizer_iff F).mpr fun b hb ↦ by
          have := Subalgebra.mem_center_iff.mp x.2 ⟨b, hb⟩
          exact congrArg Subtype.val this⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, Subalgebra.mem_center_iff.mpr fun b ↦ by
          ext
          exact (Subalgebra.mem_centralizer_iff F).mp x.2.2 b.1 b.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    exact e.toLinearEquiv.finrank_eq
  have hZC_eq : Module.finrank F ↥(Subalgebra.center F ΔC) =
      Module.finrank F ↥(B ⊓ C) := by
    rw [finrank_center_matrix_eq eC]
    let e : Subalgebra.center F C ≃ₐ[F] ↥(B ⊓ C) :=
      { toFun := fun x ↦ ⟨x.1.1, by
          rw [← h_CC_eq]
          exact (Subalgebra.mem_centralizer_iff F).mpr fun c hc ↦ by
            have := Subalgebra.mem_center_iff.mp x.2 ⟨c, hc⟩
            exact congrArg Subtype.val this, x.1.2⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, Subalgebra.mem_center_iff.mpr fun c ↦ by
          ext
          have hx : x.1 ∈ Subalgebra.centralizer F (C : Set A) := h_CC_eq.symm ▸ x.2.1
          simpa using (Subalgebra.mem_centralizer_iff F).mp hx c.1 c.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    exact e.toLinearEquiv.finrank_eq
  have hfΔA := finrank_division_of_isMaximalSubfield KA hKA
  have hfΔB := finrank_division_of_isMaximalSubfield KB hKB
  have hfΔC := finrank_division_of_isMaximalSubfield KC hKC
  rw [hZA, one_mul] at hfΔA
  rw [hZB_eq] at hfΔB
  rw [hZC_eq] at hfΔC
  rw [hfΔA, hfΔB, hfΔC] at h1
  have hsq_eq :
      (m * k * Module.finrank KB ΔB * Module.finrank KC ΔC * Module.finrank F ↥(B ⊓ C)) ^ 2 =
        (n * Module.finrank KA ΔA) ^ 2 := by
    linear_combination h1
  exact Nat.pow_left_injective (by norm_num) hsq_eq
