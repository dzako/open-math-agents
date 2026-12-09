import OMAStatements.S_mo_416063

open CategoryTheory CategoryTheory.Abelian
open DihedralGroup
open scoped LaurentPolynomial Polynomial

noncomputable section

namespace DihedralSelfExt

abbrev G := DihedralGroup 0

def parity : G →* Multiplicative (ZMod 2) where
  toFun
    | .r _ => Multiplicative.ofAdd 0
    | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j) <;> try rfl
    change Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd (1 + 1 : ZMod 2)
    decide

abbrev H := parity.ker

instance : H.FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_ker]
  exact Nat.card_pos.ne'

def rotations : Multiplicative ℤ ≃* H where
  toFun i := ⟨r i.toAdd, rfl⟩
  invFun i := match i.val with
    | .r k => Multiplicative.ofAdd k
    | .sr _ => 1
  left_inv i := rfl
  right_inv := by
    rintro ⟨i | i, hi⟩
    · rfl
    · change Multiplicative.ofAdd (1 : ZMod 2) = 1 at hi
      exact False.elim ((by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hi)
  map_mul' i j := by
    apply Subtype.ext
    exact (r_mul_r (n := 0) (show ZMod 0 from i.toAdd) (show ZMod 0 from j.toAdd)).symm

abbrev trivialRep (K : Type) [Group K] := Rep.trivial ℚ K ℚ

abbrev A := MonoidAlgebra ℚ H
abbrev B := MonoidAlgebra ℚ G

def laurentEquiv : A ≃+* ℚ[T;T⁻¹] :=
  (MonoidAlgebra.mapDomainRingEquiv ℚ rotations.symm).trans
    (AddMonoidAlgebra.toMultiplicative ℚ ℤ).symm

theorem cyclicNoetherian : IsNoetherianRing A := by
  haveI : IsNoetherianRing ℚ[T;T⁻¹] :=
    IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : ℚ[X])) _ inferInstance
  exact isNoetherianRing_of_ringEquiv _ laurentEquiv.symm

def inclusion : A →+* B := MonoidAlgebra.mapDomainRingHom ℚ H.subtype

theorem dihedralNoetherian : IsNoetherianRing B := by
  classical
  letI : Module A B := Module.compHom B inclusion
  letI : IsScalarTower A B B := ⟨fun a b c => mul_assoc (inclusion a) b c⟩
  letI : IsNoetherianRing A := cyclicNoetherian
  suffices Module.Finite A B by exact IsNoetherianRing.of_finite A B
  let s : B := MonoidAlgebra.single (sr 0) 1
  let P := Submodule.span A ({1, s} : Set B)
  refine Module.Finite.of_fg_top ⟨({1, s} : Finset B), ?_⟩
  rw [Finset.coe_insert, Finset.coe_singleton]
  change P = ⊤
  suffices h : ∀ b : B, b ∈ P by exact top_unique (fun b _ => h b)
  intro b
  induction b using MonoidAlgebra.induction_on with
  | add x y hx hy => exact P.add_mem hx hy
  | smul q b hb =>
    have hh := P.smul_mem (MonoidAlgebra.single (1 : H) q : A) hb
    change inclusion (MonoidAlgebra.single 1 q) * b ∈ P at hh
    have hs : inclusion (MonoidAlgebra.single (1 : H) q) * b = q • b := by
      ext g
      simp [inclusion]
    rwa [hs] at hh
  | of g =>
    cases g with
    | r i =>
      let h : H := ⟨r i, rfl⟩
      have hm : (1 : B) ∈ P := Submodule.subset_span (by simp)
      have hp := P.smul_mem (MonoidAlgebra.single h 1 : A) hm
      change inclusion (MonoidAlgebra.single h 1) * 1 ∈ P at hp
      simpa [inclusion, h, MonoidAlgebra.of] using hp
    | sr i =>
      let h : H := ⟨r (-i), rfl⟩
      have hm : s ∈ P := Submodule.subset_span (by simp)
      have hp := P.smul_mem (MonoidAlgebra.single h 1 : A) hm
      change inclusion (MonoidAlgebra.single h 1) * s ∈ P at hp
      simpa [inclusion, h, s, MonoidAlgebra.of, MonoidAlgebra.single_mul_single] using hp

def augmentation (K : Type) [Monoid K] : MonoidAlgebra ℚ K →+* ℚ :=
  MonoidAlgebra.liftNCRingHom (RingHom.id ℚ) (1 : K →* ℚ) (fun _ _ => Commute.all _ _)

@[simp] theorem augmentation_single (K : Type) [Monoid K] (g : K) (q : ℚ) :
    augmentation K (MonoidAlgebra.single g q) = q := by
  simp [augmentation]

abbrev trivialModule (K : Type) [Monoid K] : ModuleCat (MonoidAlgebra ℚ K) :=
  (ModuleCat.restrictScalars (augmentation K)).obj (ModuleCat.of ℚ ℚ)

abbrev L := ℚ[T;T⁻¹]
abbrev evalOne : L →+* ℚ := LaurentPolynomial.eval₂ (RingHom.id ℚ) (1 : ℚˣ)

theorem evalOne_eq_aug : evalOne.comp laurentEquiv.toRingHom = augmentation H := by
  have hs (g : Multiplicative ℤ) (q : ℚ) :
      (AddMonoidAlgebra.toMultiplicative ℚ ℤ).symm (MonoidAlgebra.single g q) =
        AddMonoidAlgebra.single g.toAdd q := by
    apply (AddMonoidAlgebra.toMultiplicative ℚ ℤ).injective
    rw [RingEquiv.apply_symm_apply, AddMonoidAlgebra.toMultiplicative_single]
    rfl
  apply MonoidAlgebra.ringHom_ext <;> intro a <;>
    simp [laurentEquiv, hs, LaurentPolynomial.single_eq_C_mul_T]

theorem laurent_dvd_sub_of_eval_zero (f : L) (hf : evalOne f = 0) :
    ∃ q : L, q * (LaurentPolynomial.T 1 - 1) = f := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  have hp0 : p.eval 1 = 0 := by
    have e := congrArg evalOne hp
    simpa [LaurentPolynomial.eval₂_toLaurent, Polynomial.eval₂_id,
      LaurentPolynomial.eval₂_T, hf] using e
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hp0
  refine ⟨q.toLaurent * LaurentPolynomial.T (-(n : ℤ)), ?_⟩
  calc
    _ = p.toLaurent * LaurentPolynomial.T (-(n : ℤ)) := by
      rw [hq, map_mul, map_sub, Polynomial.toLaurent_C, map_one]
      have hx : (Polynomial.X : ℚ[X]).toLaurent = LaurentPolynomial.T 1 := by
        simpa [LaurentPolynomial.algebraMap_eq_toLaurent] using
          (LaurentPolynomial.algebraMap_X_pow (R := ℚ) 1)
      rw [hx]
      ring
    _ = f := by rw [hp, LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]

abbrev regularA := ModuleCat.of A A

def delta : A :=
  laurentEquiv.symm (LaurentPolynomial.T 1 - 1)

def boundary : regularA ⟶ regularA :=
  ModuleCat.ofHom (LinearMap.mulRight A delta)

def augMap : regularA ⟶ trivialModule H :=
  ModuleCat.ofHom (X := regularA) (Y := trivialModule H)
    { toFun := augmentation H
      map_add' := map_add _
      map_smul' := fun a b => by
        change augmentation H (a * b) = augmentation H a * augmentation H b
        exact map_mul _ _ _ }

theorem aug_delta : augmentation H delta = 0 := by
  rw [← evalOne_eq_aug, RingHom.comp_apply]
  change evalOne (laurentEquiv (laurentEquiv.symm _)) = 0
  rw [laurentEquiv.apply_symm_apply]
  simp [LaurentPolynomial.eval₂_T]

abbrev cyclicResolution : ShortComplex (ModuleCat A) :=
  ShortComplex.mk boundary augMap (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change augmentation H (a * delta) = 0
    simp [aug_delta])

theorem cyclicResolution_shortExact : cyclicResolution.ShortExact := by
  refine
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr ?_
      mono_f := (ModuleCat.mono_iff_injective _).mpr ?_
      epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_ }
  · intro a
    change augmentation H a = 0 ↔ ∃ q : A, q * delta = a
    constructor
    · intro ha
      have he : evalOne (laurentEquiv a) = 0 := by
        change (evalOne.comp laurentEquiv.toRingHom) a = 0
        rwa [evalOne_eq_aug]
      obtain ⟨q, hq⟩ := laurent_dvd_sub_of_eval_zero _ he
      refine ⟨laurentEquiv.symm q, laurentEquiv.injective ?_⟩
      simpa only [map_mul, delta, RingEquiv.apply_symm_apply] using hq
    · rintro ⟨q, rfl⟩
      simp [aug_delta]
  · change Function.Injective (fun a : A => a * delta)
    intro a b hab
    apply laurentEquiv.injective
    have e := congrArg laurentEquiv hab
    simp only [map_mul, delta, RingEquiv.apply_symm_apply] at e
    refine mul_right_cancel₀ ?_ e
    intro he
    have hT : (LaurentPolynomial.T 1 : L) = 1 := sub_eq_zero.mp he
    have h := congrArg (fun p : L => p.coeff 1) hT
    change (AddMonoidAlgebra.single 1 1 : L).coeff 1 =
      (AddMonoidAlgebra.single 0 1 : L).coeff 1 at h
    change (Finsupp.single (1 : ℤ) (1 : ℚ)) 1 =
      (Finsupp.single (0 : ℤ) (1 : ℚ)) 1 at h
    norm_num [Finsupp.single_apply] at h
  · change Function.Surjective (augmentation H)
    intro q
    exact ⟨MonoidAlgebra.single 1 q, augmentation_single H 1 q⟩

open Rep

def trivialAsModuleIso (K : Type) [Group K] :
    (Rep.toModuleMonoidAlgebra.obj (trivialRep K)) ≅ trivialModule K := by
  let T := trivialRep K
  let e : (Rep.toModuleMonoidAlgebra.obj T : ModuleCat (MonoidAlgebra ℚ K)) ≃ₗ[MonoidAlgebra ℚ K]
      (trivialModule K) :=
    { toEquiv := T.ρ.asModuleEquiv.toEquiv
      map_add' := T.ρ.asModuleEquiv.map_add
      map_smul' := fun a q => by
        change T.ρ.asModuleEquiv (a • q) = augmentation K a * (T.ρ.asModuleEquiv q : ℚ)
        let x : T.ρ.asModule := q
        refine (Representation.asModuleEquiv_map_smul (ρ := T.ρ) a x).trans ?_
        change T.ρ.asAlgebraHom a (T.ρ.asModuleEquiv x) =
          augmentation K a * (T.ρ.asModuleEquiv x : ℚ)
        induction a using MonoidAlgebra.induction_on with
        | of g =>
          simp [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, T, trivialRep,
            Rep.trivial, Representation.trivial]
        | add a b ha hb => simp [map_add, LinearMap.add_apply, ha, hb, add_mul]
        | smul r a ha =>
          have hs : r • a = MonoidAlgebra.single 1 r * a := by
            ext g
            simp
          have hsaug : augmentation K (r • a) = r * augmentation K a := by
            rw [hs, map_mul, augmentation_single]
          simp only [map_smul, LinearMap.smul_apply, ha, hsaug]
          change r * (augmentation K a * (show ℚ from T.ρ.asModuleEquiv x)) =
            r * augmentation K a * (show ℚ from T.ρ.asModuleEquiv x)
          exact (mul_assoc _ _ _).symm }
  exact e.toModuleIso

def trivialFromModuleIso (K : Type) [Group K] :
    Rep.ofModuleMonoidAlgebra.obj (trivialModule K) ≅ trivialRep K :=
  (Rep.ofModuleMonoidAlgebra.mapIso (trivialAsModuleIso K)).symm ≪≫
    (Rep.unitIso (trivialRep K)).symm

abbrev coinduced := Rep.coind H.subtype (trivialRep H)

theorem coind_rot (f : coinduced) (i : ZMod 0) : f.val (r i) = f.val 1 := by
  simpa [H, trivialRep, Rep.trivial, Representation.trivial] using f.property (⟨r i, rfl⟩ : H) 1

theorem coind_ref (f : coinduced) (i : ZMod 0) : f.val (sr i) = f.val (sr 0) := by
  simpa [H, trivialRep, Rep.trivial, Representation.trivial] using
    f.property (⟨r (-i), rfl⟩ : H) (sr 0)

def constantCoinduced : trivialRep G ⟶ coinduced :=
  Rep.ofHom
    { toFun := fun q => ⟨fun _ => q, fun _ _ => rfl⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      isIntertwining' := fun _ => by ext1; rfl }

def averageCoinduced : coinduced ⟶ trivialRep G :=
  Rep.ofHom
    { toFun := fun f => (f.val 1 + f.val (sr 0)) / 2
      map_add' := fun f h => by
        change ((f.val 1 + h.val 1) + (f.val (sr 0) + h.val (sr 0))) / 2 =
          (f.val 1 + f.val (sr 0)) / 2 + (h.val 1 + h.val (sr 0)) / 2
        ring
      map_smul' := fun q f => by
        change ((q : ℚ) * f.val 1 + q * f.val (sr 0)) / 2 =
          q * ((f.val 1 + f.val (sr 0)) / 2)
        ring
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro f
        change (f.val (1 * g) + f.val (sr 0 * g)) / 2 = (f.val 1 + f.val (sr 0)) / 2
        rw [one_mul]
        cases g with
        | r i => rw [sr_mul_r, zero_add, coind_rot, coind_ref]
        | sr i => rw [sr_mul_sr, sub_zero, coind_rot, coind_ref, add_comm] }

def coindRetract : Retract (trivialRep G) coinduced where
  i := constantCoinduced
  r := averageCoinduced
  retract := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro q
    change ((q : ℚ) + q) / 2 = q
    ring

theorem dihedralDim : HasProjectiveDimensionLT (trivialModule G) 2 := by
  classical
  let F : ModuleCat A ⥤ Rep ℚ G :=
    Rep.ofModuleMonoidAlgebra ⋙ Rep.coindFunctor ℚ H.subtype
  letI : (Rep.coindFunctor ℚ H.subtype).PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (Rep.coindResAdjunction ℚ H)
  let T := Rep.toModuleMonoidAlgebra (k := ℚ) (G := G)
  haveI : T.Additive := Functor.additive_of_preserves_binary_products T
  haveI : Mono cyclicResolution.f := cyclicResolution_shortExact.mono_f
  haveI : Epi cyclicResolution.g := cyclicResolution_shortExact.epi_g
  have hPT : Projective ((F ⋙ T).obj regularA) :=
    (F ⋙ T).projective_obj_of_projective inferInstance
  have hdT : HasProjectiveDimensionLT ((F ⋙ T).obj (trivialModule H)) 2 :=
    (cyclicResolution_shortExact.map (F ⋙ T)).hasProjectiveDimensionLT_X₃ 1
      (show HasProjectiveDimensionLT ((F ⋙ T).obj regularA) 1 by infer_instance)
      (show HasProjectiveDimensionLT ((F ⋙ T).obj regularA) 2 by infer_instance)
  let U := Rep.coindFunctor ℚ H.subtype ⋙ T
  haveI : HasProjectiveDimensionLT (U.obj (Rep.ofModuleMonoidAlgebra.obj (trivialModule H))) 2 := hdT
  haveI : HasProjectiveDimensionLT (T.obj coinduced) 2 :=
    hasProjectiveDimensionLT_of_iso (U.mapIso (trivialFromModuleIso H)) 2
  let r : Retract (T.obj (trivialRep G)) (T.obj coinduced) :=
    { i := T.map coindRetract.i
      r := T.map coindRetract.r
      retract := by rw [← T.map_comp, coindRetract.retract, T.map_id] }
  haveI := r.hasProjectiveDimensionLT 2
  exact hasProjectiveDimensionLT_of_iso (trivialAsModuleIso G) 2

theorem cyclicExtOne : ¬ Subsingleton (Ext (trivialModule H) (trivialModule H) 1) := by
  intro h
  obtain ⟨e, he⟩ :=
    Ext.contravariant_sequence_exact₁ cyclicResolution_shortExact (trivialModule H)
      (Ext.mk₀ augMap) (by decide : 1 + 0 = 1) (by exact h.elim _ _)
  let g : regularA ⟶ trivialModule H := Ext.homEquiv₀ e
  have hf : boundary ≫ g = augMap := by
    change Ext.comp (Ext.mk₀ boundary) e (zero_add 0) = Ext.mk₀ augMap at he
    rw [← Ext.mk₀_homEquiv₀_apply e, Ext.mk₀_comp_mk₀] at he
    exact (Ext.mk₀_bijective _ _).injective he
  have h1 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hf) (1 : A)
  change (show ℚ from g.hom (1 * delta)) = augmentation H 1 at h1
  rw [one_mul] at h1
  have hz := g.hom.map_smul delta (1 : A)
  change (show ℚ from g (delta * 1)) =
    augmentation H delta * (show ℚ from g 1) at hz
  rw [mul_one, aug_delta, zero_mul] at hz
  rw [hz, map_one] at h1
  exact zero_ne_one h1

abbrev regularB := ModuleCat.of B B

def dihedralAugMap : regularB ⟶ trivialModule G :=
  ModuleCat.ofHom (X := regularB) (Y := trivialModule G)
    { toFun := augmentation G
      map_add' := map_add _
      map_smul' := fun a b => by
        change augmentation G (a * b) = augmentation G a * augmentation G b
        exact map_mul _ _ _ }

abbrev I := dihedralAugMap.hom.ker

def kernelInclusion : ModuleCat.of B I ⟶ regularB := ModuleCat.ofHom I.subtype

abbrev dihedralResolution : ShortComplex (ModuleCat B) :=
  ShortComplex.mk kernelInclusion dihedralAugMap <| by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun a => a.property

theorem dihedralResolution_shortExact : dihedralResolution.ShortExact := by
  refine
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr ?_
      mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective _).mpr ?_ }
  · intro a
    change dihedralAugMap.hom a = 0 ↔ ∃ q : I, q.val = a
    exact ⟨fun h => ⟨⟨a, h⟩, rfl⟩, by rintro ⟨q, rfl⟩; exact q.property⟩
  · intro q
    exact ⟨MonoidAlgebra.single 1 q, augmentation_single G 1 q⟩

abbrev monomial := MonoidAlgebra.of ℚ G

theorem monomial_aug (g : G) : augmentation G (monomial g) = 1 := by
  simp [MonoidAlgebra.of_apply]

def displacement (g : G) : I :=
  ⟨monomial g - 1, by
    change augmentation G (monomial g - 1) = 0
    simp⟩

theorem displacement_mul (g h : G) :
    displacement (g * h) = monomial g • displacement h + displacement g := by
  apply Subtype.ext
  change monomial (g * h) - 1 = monomial g * (monomial h - 1) + (monomial g - 1)
  rw [map_mul, mul_sub, mul_one]
  abel

def subtractAug (b : B) : I :=
  ⟨b - MonoidAlgebra.single 1 (augmentation G b), by
    change augmentation G (b - MonoidAlgebra.single 1 (augmentation G b)) = 0
    simp⟩

theorem subtractAug_monomial (g : G) : subtractAug (monomial g) = displacement g := by
  apply Subtype.ext
  change monomial g - MonoidAlgebra.single 1 (augmentation G (monomial g)) = monomial g - 1
  rw [monomial_aug, MonoidAlgebra.one_def]

theorem subtractAug_add (a b : B) : subtractAug (a + b) = subtractAug a + subtractAug b := by
  apply Subtype.ext
  change a + b - MonoidAlgebra.single 1 (augmentation G (a + b)) =
    (a - MonoidAlgebra.single 1 (augmentation G a)) + (b - MonoidAlgebra.single 1 (augmentation G b))
  rw [map_add, MonoidAlgebra.single_add]
  abel

theorem subtractAug_smul (q : ℚ) (b : B) :
    subtractAug (q • b) = (MonoidAlgebra.single (1 : G) q : B) • subtractAug b := by
  have halg : (algebraMap ℚ B q) = MonoidAlgebra.single 1 q := rfl
  have hsm (a : B) : q • a = MonoidAlgebra.single (1 : G) q * a := by
    rw [Algebra.smul_def, halg]
  apply Subtype.ext
  change q • b - MonoidAlgebra.single 1 (augmentation G (q • b)) =
    MonoidAlgebra.single 1 q * (b - MonoidAlgebra.single 1 (augmentation G b))
  rw [hsm b, map_mul, augmentation_single, mul_sub, MonoidAlgebra.single_mul_single, one_mul]

theorem dihedralKernel_hom_zero (f : ModuleCat.of B I ⟶ trivialModule G) : f = 0 := by
  have hm (g h : G) :
      f (displacement (g * h)) = f (displacement h) + f (displacement g) := by
    rw [displacement_mul, map_add, map_smul]
    congr 1
    change augmentation G (monomial g) * (show ℚ from f (displacement h)) = _
    rw [monomial_aug, one_mul]
  have hs (i : ZMod 0) : f (displacement (sr i)) = 0 := by
    have h := hm (sr i) (sr i)
    rw [sr_mul_self] at h
    have h0 : displacement (1 : G) = 0 := by
      apply Subtype.ext
      change monomial 1 - 1 = 0
      rw [map_one, sub_self]
    rw [h0, map_zero] at h
    change (0 : ℚ) = (show ℚ from f (displacement (sr i))) +
      (show ℚ from f (displacement (sr i))) at h
    change (show ℚ from f (displacement (sr i))) = 0
    linarith only [h]
  have hdisp (g : G) : f (displacement g) = 0 := by
    cases g with
    | sr i => exact hs i
    | r i =>
      have he : sr (0 : ZMod 0) * sr i = r i := by simp
      rw [← he, hm, hs, hs, add_zero]
  have hall (b : B) : f (subtractAug b) = 0 := by
    induction b using MonoidAlgebra.induction_on with
    | of g => rw [subtractAug_monomial]; exact hdisp g
    | add a b ha hb => rw [subtractAug_add, map_add, ha, hb, add_zero]
    | smul q b hb => rw [subtractAug_smul, map_smul, hb, smul_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have h : subtractAug a.val = a := by
    apply Subtype.ext
    have ha : augmentation G a.val = 0 := a.property
    change a.val - MonoidAlgebra.single 1 (augmentation G a.val) = a.val
    simp [ha]
  change f a = 0
  simpa only [h] using hall a.val

theorem dihedralExtOne : Subsingleton (Ext (trivialModule G) (trivialModule G) 1) := by
  suffices ∀ e : Ext (trivialModule G) (trivialModule G) 1, e = 0 from
    ⟨fun a b => (this a).trans (this b).symm⟩
  intro e
  haveI : Projective dihedralResolution.X₂ :=
    show Projective regularB by infer_instance
  obtain ⟨v, hv⟩ := Ext.contravariant_sequence_exact₃ dihedralResolution_shortExact
    (trivialModule G) e ((Ext.subsingleton_of_projective _ _ 0).elim _ _) (show 1 + 0 = 1 by decide)
  have he : Ext.homEquiv₀ v = 0 := dihedralKernel_hom_zero _
  rw [← Ext.mk₀_homEquiv₀_apply v, he, Ext.mk₀_zero, Ext.comp_zero] at hv
  exact hv.symm

end DihedralSelfExt

namespace DihedralSelfExt

abbrev LiftedGroup.{v} := ULift.{v} G
abbrev LiftedField.{u} := ULift.{u} ℚ

def liftedParity.{v} : LiftedGroup.{v} →* Multiplicative (ZMod 2) :=
  parity.comp (MulEquiv.ulift : LiftedGroup.{v} ≃* G).toMonoidHom

abbrev LiftedSubgroup.{v} := liftedParity.{v}.ker

instance liftedSubgroup_index.{v} : LiftedSubgroup.{v}.FiniteIndex := by
  rw [Subgroup.finiteIndex_iff, Subgroup.index_ker]
  exact Nat.card_pos.ne'

def liftedSubgroupEquiv.{v} : LiftedSubgroup.{v} ≃* H where
  toFun x := ⟨x.val.down, x.property⟩
  invFun x := ⟨ULift.up x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

abbrev LiftedA.{u, v} := MonoidAlgebra LiftedField.{u} LiftedSubgroup.{v}
abbrev LiftedB.{u, v} := MonoidAlgebra LiftedField.{u} LiftedGroup.{v}

def groupAlgebraEquiv.{u, v} {K : Type} [Monoid K] {L : Type v} [Monoid L] (e : L ≃* K) :
    MonoidAlgebra LiftedField.{u} L ≃+* MonoidAlgebra ℚ K :=
  (MonoidAlgebra.mapDomainRingEquiv LiftedField.{u} e).trans
    (MonoidAlgebra.mapRingEquiv K ULift.ringEquiv)

@[simp] theorem groupAlgebraEquiv_single.{u, v} {K : Type} [Monoid K] {L : Type v} [Monoid L]
    (e : L ≃* K) (g : L) (q : LiftedField.{u}) :
    groupAlgebraEquiv e (MonoidAlgebra.single g q) = MonoidAlgebra.single (e g) q.down := by
  simp [groupAlgebraEquiv] <;> rfl

abbrev liftedAEquiv.{u, v} : LiftedA.{u, v} ≃+* A :=
  groupAlgebraEquiv liftedSubgroupEquiv

abbrev liftedBEquiv.{u, v} : LiftedB.{u, v} ≃+* B :=
  groupAlgebraEquiv MulEquiv.ulift

abbrev liftedInclusion.{u, v} : LiftedA.{u, v} →+* LiftedB.{u, v} :=
  MonoidAlgebra.mapDomainRingHom LiftedField.{u} LiftedSubgroup.{v}.subtype

theorem inclusion_commutes.{u, v} :
    (liftedBEquiv.{u, v}.toRingHom.comp liftedInclusion) =
      inclusion.comp liftedAEquiv.{u, v}.toRingHom := by
  apply MonoidAlgebra.ringHom_ext <;> intro x
  · simp [inclusion]
  · simp [inclusion, liftedSubgroupEquiv, MulEquiv.ulift] <;> rfl

abbrev liftModule.{s, t} {R : Type} [Ring R] {S : Type s} [Ring S] (e : S ≃+* R) :
    ModuleCat.{0} R ⥤ ModuleCat.{max s t} S :=
  ModuleCat.uliftFunctor.{max s t, 0} R ⋙ ModuleCat.restrictScalars e.toRingHom

theorem liftModule_ext_subsingleton.{s, t} {R : Type} [Ring R] {S : Type s} [Ring S]
    (e : S ≃+* R) (M : ModuleCat.{0} R) (i : ℕ) :
    Subsingleton (Ext ((liftModule.{s, t} e).obj M) ((liftModule.{s, t} e).obj M) i) ↔
      Subsingleton (Ext M M i) := by
  let F := liftModule.{s, t} e
  have h : Function.Bijective (F.mapExtAddHom M M i) :=
    Functor.mapExt_bijective_of_preservesProjectiveObjects F M M i
  exact ⟨fun _ => h.injective.subsingleton, fun _ => h.surjective.subsingleton⟩

abbrev liftedModule.{u, v, w} : ModuleCat.{max u v w} LiftedB.{u, v} :=
  (liftModule.{max u v, w} liftedBEquiv).obj (trivialModule G)

abbrev liftedCyclicModule.{u, v, w} : ModuleCat.{max u v w} LiftedA.{u, v} :=
  (liftModule.{max u v, w} liftedAEquiv).obj (trivialModule H)

theorem liftedModule_finite.{u, v, w} :
    Module.Finite LiftedB.{u, v} liftedModule.{u, v, w} := by
  let e : liftedModule.{u, v, w} := ULift.up (1 : ℚ)
  refine Module.Finite.of_fg_top ⟨{e}, ?_⟩
  rw [Finset.coe_singleton]
  apply top_unique
  intro q _
  have h1 : e ∈ Submodule.span LiftedB.{u, v} {e} :=
    Submodule.subset_span (Set.mem_singleton e)
  let q₀ : ℚ := (show ULift.{max u v w} ℚ from q).down
  let a := liftedBEquiv.{u, v}.symm (MonoidAlgebra.single (1 : G) q₀)
  have ha := Submodule.smul_mem _ a h1
  have he : a • e = q := by
    apply ULift.ext
    change augmentation G (liftedBEquiv a) * (1 : ℚ) = q₀
    rw [RingEquiv.apply_symm_apply, augmentation_single, mul_one]
  rwa [he] at ha

def liftedRestrictionIso.{u, v, w} :
    (ModuleCat.restrictScalars liftedInclusion.{u, v}).obj liftedModule.{u, v, w} ≅
      liftedCyclicModule.{u, v, w} := by
  let X := (ModuleCat.restrictScalars liftedInclusion.{u, v}).obj liftedModule.{u, v, w}
  let Y := liftedCyclicModule.{u, v, w}
  let e : X ≃ₗ[LiftedA.{u, v}] Y :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        apply ULift.ext
        let q := (show ULift.{max u v w} ℚ from x).down
        change augmentation G (liftedBEquiv (liftedInclusion a)) * q =
          augmentation H (liftedAEquiv a) * q
        have h₁ := DFunLike.congr_fun inclusion_commutes.{u, v} a
        change liftedBEquiv (liftedInclusion a) = inclusion (liftedAEquiv a) at h₁
        rw [h₁]
        have h₂ : (augmentation G).comp inclusion = augmentation H := by
          apply MonoidAlgebra.ringHom_ext <;> intro g <;> simp [inclusion]
        exact congrArg (fun y => y * q) (DFunLike.congr_fun h₂ _) }
  exact e.toModuleIso

theorem selfExt_of_iso {C : Type*} [Category* C] [Abelian C] [HasExt C] {X Y : C}
    (e : X ≅ Y) (n : ℕ) (h : Subsingleton (Ext X X n)) : Subsingleton (Ext Y Y n) := by
  suffices ∀ x : Ext Y Y n, x = 0 from ⟨fun a b => (this a).trans (this b).symm⟩
  intro x
  let y := (Ext.mk₀ e.hom).comp x (zero_add n)
  have hy : y.comp (Ext.mk₀ e.inv) (add_zero n) = 0 := h.elim _ _
  have hy0 : y = 0 := by
    calc
      y = (y.comp (Ext.mk₀ e.inv) (add_zero n)).comp (Ext.mk₀ e.hom) (add_zero n) := by
        rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.comp_mk₀_id]
      _ = 0 := by rw [hy, Ext.zero_comp]
  calc
    x = (Ext.mk₀ e.inv).comp y (zero_add n) := by
      dsimp only [y]
      rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.mk₀_id_comp]
    _ = 0 := by rw [hy0, Ext.comp_zero]

theorem allDihedralExt (i : ℕ) (hi : 1 ≤ i) :
    Subsingleton (Ext (trivialModule G) (trivialModule G) i) := by
  have : HasProjectiveDimensionLT (trivialModule G) 2 := dihedralDim
  by_cases he : i = 1
  · subst i
    exact dihedralExtOne
  · exact HasProjectiveDimensionLT.subsingleton (trivialModule G) 2 i (by omega) (trivialModule G)

theorem universeCounterexample.{u, v, w} : ¬ (type_of% @OMA.S_mo_416063.main.{u, v, w}) := by
  intro h
  have : IsNoetherianRing B := dihedralNoetherian
  have : IsNoetherianRing LiftedB.{u, v} :=
    isNoetherianRing_of_ringEquiv B liftedBEquiv.{u, v}.symm
  have : Module.Finite LiftedB.{u, v} liftedModule.{u, v, w} := liftedModule_finite
  have hv (i : ℕ) (hi : 1 ≤ i) : Subsingleton (Ext liftedModule.{u, v, w} liftedModule.{u, v, w} i) :=
    (liftModule_ext_subsingleton.{max u v, w} liftedBEquiv (trivialModule G) i).mpr (allDihedralExt i hi)
  have he := h LiftedField.{u} LiftedGroup.{v} LiftedSubgroup.{v} liftedModule.{u, v, w} hv 1 (by decide)
  have hh := selfExt_of_iso liftedRestrictionIso.{u, v, w} 1 he
  exact cyclicExtOne
    ((liftModule_ext_subsingleton.{max u v, w} liftedAEquiv (trivialModule H) 1).mp hh)

end DihedralSelfExt

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416063.main) :=
  DihedralSelfExt.universeCounterexample
