import OMAStatements.S_mo_167899
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Rat.Defs
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Basis.VectorSpace

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.RegularSequence

namespace OMA.MO167899Regular

open CategoryTheory Abelian Limits RingTheory.Sequence ModuleCat
open scoped Pointwise

universe u v

variable {R : Type u} [CommRing R] [Small.{v} R]

/-- Low Ext groups vanish along a regular sequence that kills the first argument. -/
theorem ext_subsingleton_below_regular (N M : ModuleCat.{v} R) (rs : List R)
    (hr : IsRegular M rs) (ha : ∀ r ∈ rs, r ∈ Module.annihilator R N) :
    ∀ i < rs.length, Subsingleton (Ext N M i) := by
  induction rs generalizing M with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨reg, htail⟩ := (isRegular_cons_iff M r rs).mp hr
    have ha0 := ha r List.mem_cons_self
    have ha' : ∀ x ∈ rs, x ∈ Module.annihilator R N := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    intro i hi
    cases i with
    | zero =>
      let : Subsingleton (N →ₗ[R] M) := by
        constructor
        intro f g
        ext x
        apply reg
        change r • f x = r • g x
        have hkill : r • x = 0 := (Module.mem_annihilator.mp ha0) x
        rw [← map_smul, ← map_smul, hkill, map_zero, map_zero]
      exact (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton
    | succ i =>
      have hlow := ih (ModuleCat.of R (QuotSMulTop r M)) htail ha' i (by simpa using hi)
      let g := AddCommGrpCat.ofHom ((Ext.mk₀ (M.smulShortComplex r).f).postcomp N (add_zero (i + 1)))
      have hg : g = 0 := by
        change AddCommGrpCat.ofHom ((Ext.mk₀ (r • 𝟙 M)).postcomp N (add_zero (i + 1))) = 0
        exact Ext.postcomp_smul_id_eq_zero_of_mem_annihilator ha0 (i + 1)
      have hzero := AddCommGrpCat.isZero_of_iff_subsingleton.mpr hlow
      have mono_g : Mono g := by
        apply (Ext.covariant_sequence_exact₁' N reg.smulShortComplex_shortExact i (i + 1) rfl).mono_g
        exact hzero.eq_zero_of_src _
      exact AddCommGrpCat.subsingleton_of_isZero (IsZero.of_mono_eq_zero _ hg)

/-- Successive scalar quotients by the given list of elements. -/
def regularQuotient (M : ModuleCat.{v} R) : List R → ModuleCat.{v} R
  | [] => M
  | r :: rs => regularQuotient (ModuleCat.of R (QuotSMulTop r M)) rs

/-- Vanishing in the top regular-sequence degree forces all maps to the final quotient to vanish. -/
theorem hom_regularQuotient_subsingleton (N M : ModuleCat.{v} R) (rs : List R)
    (hr : IsRegular M rs) (ha : ∀ r ∈ rs, r ∈ Module.annihilator R N)
    (h : Subsingleton (Ext N M rs.length)) : Subsingleton (N ⟶ regularQuotient M rs) := by
  induction rs generalizing M with
  | nil => exact Ext.addEquiv₀.subsingleton_congr.mp h
  | cons r rs ih =>
    obtain ⟨reg, htail⟩ := (isRegular_cons_iff M r rs).mp hr
    have hlow := ext_subsingleton_below_regular N M (r :: rs) hr ha rs.length (by simp)
    apply ih (ModuleCat.of R (QuotSMulTop r M)) htail (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    have e := Ext.covariant_sequence_exact₃' N reg.smulShortComplex_shortExact rs.length (rs.length + 1) rfl
    exact AddCommGrpCat.subsingleton_of_isZero (e.isZero_of_both_zeros
      ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr hlow).eq_zero_of_src _)
      ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr h).eq_zero_of_tgt _))

omit [Small.{v} R] in
private theorem annihilator_le_regularQuotient (M : ModuleCat.{v} R) (rs : List R) :
    Module.annihilator R M ≤ Module.annihilator R (regularQuotient M rs) := by
  induction rs generalizing M with
  | nil => exact le_rfl
  | cons r rs ih =>
    let Q := r • (⊤ : Submodule R M)
    exact (Q.mkQ.annihilator_le_of_surjective Q.mkQ_surjective).trans
      (ih (ModuleCat.of R (QuotSMulTop r M)))

omit [Small.{v} R] in
private theorem mem_annihilator_regularQuotient (M : ModuleCat.{v} R) (rs : List R) :
    ∀ r ∈ rs, r ∈ Module.annihilator R (regularQuotient M rs) := by
  induction rs generalizing M with
  | nil => simp
  | cons r rs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with h | hx
    · subst x
      let Q := r • (⊤ : Submodule R M)
      have hk : r ∈ Module.annihilator R (QuotSMulTop r M) := by
        apply Module.mem_annihilator.mpr
        intro y
        obtain ⟨z, hz⟩ := Q.mkQ_surjective y
        rw [← hz, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨z, Submodule.mem_top, rfl⟩
      exact annihilator_le_regularQuotient (ModuleCat.of R (QuotSMulTop r M)) rs hk
    · exact ih (ModuleCat.of R (QuotSMulTop r M)) x hx

omit [Small.{v} R] in
private theorem regularQuotient_nontrivial (M : ModuleCat.{v} R) (rs : List R)
    (hr : IsRegular M rs) : Nontrivial (regularQuotient M rs) := by
  induction rs generalizing M with
  | nil => exact hr.nontrivial
  | cons r rs ih => exact ih _ ((isRegular_cons_iff M r rs).mp hr).2

/-- A regular sequence gives a lower bound on injective dimension, without Noetherianity. -/
theorem not_hasInjectiveDimensionLT_of_regular (M : ModuleCat.{v} R) (rs : List R)
    (hr : IsRegular M rs) : ¬ HasInjectiveDimensionLT M rs.length := by
  intro h
  let N := regularQuotient M rs
  let : Nontrivial N := regularQuotient_nontrivial M rs hr
  have hs : Subsingleton (N ⟶ N) := hom_regularQuotient_subsingleton N M rs hr
    (mem_annihilator_regularQuotient M rs) (HasInjectiveDimensionLT.subsingleton M _ _ le_rfl N)
  have hz : IsZero N := (IsZero.iff_id_eq_zero N).mpr (hs.elim (𝟙 N) 0)
  exact not_subsingleton N (ModuleCat.isZero_iff_subsingleton.mp hz)


/-- Having regular sequences of unbounded length forces infinite injective dimension. -/
theorem injectiveDimension_eq_top_of_unbounded_regular (M : ModuleCat.{v} R)
    (h : ∀ n : ℕ, ∃ rs : List R, rs.length = n ∧ IsRegular M rs) :
    injectiveDimension M = ⊤ := by
  by_contra hfin
  obtain ⟨n, hn⟩ := (injectiveDimension_ne_top_iff M).mp hfin
  obtain ⟨rs, hlen, hreg⟩ := h (n + 1)
  exact not_hasInjectiveDimensionLT_of_regular M rs hreg (hlen.symm ▸ hn)

end OMA.MO167899Regular

open scoped TensorProduct Pointwise
open CategoryTheory CategoryTheory.Abelian RingTheory.Sequence OMA.S_mo_167899

private abbrev P := MvPolynomial ℕ ℚ
private abbrev A := FractionRing P
private abbrev R := A ⊗[ℚ] A
private abbrev D := MvPolynomial (ℕ ⊕ ℕ) ℚ
private abbrev K := FractionRing D

private noncomputable def z (i : ℕ) : R :=
  algebraMap P A (MvPolynomial.X i) ⊗ₜ[ℚ] 1 - 1 ⊗ₜ[ℚ] algebraMap P A (MvPolynomial.X i)

private noncomputable def I (k : ℕ) : Ideal R :=
  Ideal.span (z '' {i : ℕ | i < k})

private lemma injectiveDimension_field_self_lt_top :
    CategoryTheory.injectiveDimension (ModuleCat.of A A) < ⊤ := by
  have : Module.Injective A A := by
    constructor
    intro X Y _ _ _ _ f hf g
    obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    exact ⟨g.comp r, fun x => congrArg g (LinearMap.congr_fun hr x)⟩
  have : CategoryTheory.Injective (ModuleCat.of A A) := Module.injective_object_of_injective_module A A
  exact lt_of_lt_of_le (injectiveDimension_lt_iff.mpr
    (inferInstance : HasInjectiveDimensionLT (ModuleCat.of A A) 1)) le_top

private lemma envAction_self_apply (r x : R) : envAction ℚ A A r x = r * x := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add r₁ r₂ hr₁ hr₂ =>
    simp [map_add, add_mul, hr₁, hr₂]
  | tmul a₁ a₂ =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      simp [map_add, mul_add, hx₁, hx₂]
    | tmul b₁ b₂ =>
      change (a₁ * b₁) ⊗ₜ[ℚ] (a₂ * b₂) = (a₁ ⊗ₜ[ℚ] a₂) * (b₁ ⊗ₜ[ℚ] b₂)
      rw [Algebra.TensorProduct.tmul_mul_tmul]

private lemma injectiveDimension_tensorEnvModule_self :
    CategoryTheory.injectiveDimension (tensorEnvModule ℚ A A) =
      CategoryTheory.injectiveDimension (ModuleCat.of R R) := by
  let e : (tensorEnvModule ℚ A A : Type) ≃ₗ[R] (ModuleCat.of R R : Type) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => envAction_self_apply r x }
  exact ModuleCat.injectiveDimension_eq_of_linearEquiv e

private def σ (k i : ℕ) : ℕ ⊕ ℕ :=
  if i < k then Sum.inl i else Sum.inr i

private lemma σ_injective (k : ℕ) : Function.Injective (σ k) := by
  intro i j hij
  dsimp only [σ] at hij
  split_ifs at hij <;> simp_all

private noncomputable def liftRename (f : ℕ → ℕ ⊕ ℕ) (hf : Function.Injective f) : A →ₐ[ℚ] K :=
  IsFractionRing.liftAlgHom (R := ℚ) (A := P) (K := A) (L := K)
    (g := (IsScalarTower.toAlgHom ℚ D K).comp (MvPolynomial.rename f))
    ((IsFractionRing.injective D K).comp (MvPolynomial.rename_injective f hf))

private lemma liftRename_algebraMap (f : ℕ → ℕ ⊕ ℕ) (hf : Function.Injective f) (p : P) :
    liftRename f hf (algebraMap P A p) = algebraMap D K (MvPolynomial.rename f p) :=
  IsFractionRing.lift_algebraMap
    (g := ((IsScalarTower.toAlgHom ℚ D K).comp (MvPolynomial.rename f)).toRingHom)
    ((IsFractionRing.injective D K).comp (MvPolynomial.rename_injective f hf)) p

private noncomputable abbrev α := liftRename Sum.inl Sum.inl_injective
private noncomputable abbrev β (k : ℕ) := liftRename (σ k) (σ_injective k)

private noncomputable def Φ (k : ℕ) : R →ₐ[ℚ] K :=
  Algebra.TensorProduct.lift α (β k) (fun _ _ => Commute.all _ _)

private noncomputable def ψ : D →ₐ[ℚ] R :=
  MvPolynomial.aeval
    (Sum.elim
      (fun i => algebraMap P A (MvPolynomial.X i) ⊗ₜ[ℚ] 1)
      (fun i => 1 ⊗ₜ[ℚ] algebraMap P A (MvPolynomial.X i)))

private def τ (k : ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.elim Sum.inl (σ k)

private noncomputable def ρ (k : ℕ) : D →ₐ[ℚ] D :=
  MvPolynomial.rename (τ k)

private lemma ψ_rename_inl (p : P) :
    ψ (MvPolynomial.rename Sum.inl p) = algebraMap P A p ⊗ₜ[ℚ] 1 := by
  have h : ψ.comp (MvPolynomial.rename Sum.inl) =
      Algebra.TensorProduct.includeLeft.comp (IsScalarTower.toAlgHom ℚ P A) := by
    ext i
    simp [ψ]
  exact AlgHom.congr_fun h p

private lemma ψ_rename_inr (q : P) :
    ψ (MvPolynomial.rename Sum.inr q) = 1 ⊗ₜ[ℚ] algebraMap P A q := by
  have h : ψ.comp (MvPolynomial.rename Sum.inr) =
      Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom ℚ P A) := by
    ext i
    simp [ψ]
  exact AlgHom.congr_fun h q

private lemma Φ_comp_ψ (k : ℕ) :
    (Φ k).comp ψ = (IsScalarTower.toAlgHom ℚ D K).comp (ρ k) := by
  apply MvPolynomial.algHom_ext
  rintro (i | i)
  · simp [Φ, ψ, liftRename_algebraMap, ρ, τ]
  · simp [Φ, ψ, liftRename_algebraMap, ρ, τ]

private lemma exists_common_denom (u : R) :
    ∃ s t : P, s ≠ 0 ∧ t ≠ 0 ∧ ∃ F : D,
      (algebraMap P A s ⊗ₜ[ℚ] algebraMap P A t) * u = ψ F := by
  induction u using TensorProduct.induction_on with
  | zero =>
    exact ⟨1, 1, one_ne_zero, one_ne_zero, 0, by simp⟩
  | tmul a b =>
    obtain ⟨p, s, hs, ha⟩ := IsFractionRing.div_surjective (A := P) a
    obtain ⟨q, t, ht, hb⟩ := IsFractionRing.div_surjective (A := P) b
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero ht
    have has : algebraMap P A s * a = algebraMap P A p := by
      have hne : algebraMap P A s ≠ 0 :=
        (map_ne_zero_iff (algebraMap P A) (IsFractionRing.injective P A)).mpr hs0
      rw [← ha, mul_div_cancel₀ _ hne]
    have hbt : algebraMap P A t * b = algebraMap P A q := by
      have hne : algebraMap P A t ≠ 0 :=
        (map_ne_zero_iff (algebraMap P A) (IsFractionRing.injective P A)).mpr ht0
      rw [← hb, mul_div_cancel₀ _ hne]
    refine ⟨s, t, hs0, ht0, MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q, ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, has, hbt, map_mul, ψ_rename_inl, ψ_rename_inr,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add u₁ u₂ h₁ h₂ =>
    obtain ⟨s₁, t₁, hs₁, ht₁, F₁, hF₁⟩ := h₁
    obtain ⟨s₂, t₂, hs₂, ht₂, F₂, hF₂⟩ := h₂
    refine ⟨s₁ * s₂, t₁ * t₂, mul_ne_zero hs₁ hs₂, mul_ne_zero ht₁ ht₂,
      (MvPolynomial.rename Sum.inl s₂ * MvPolynomial.rename Sum.inr t₂) * F₁ +
      (MvPolynomial.rename Sum.inl s₁ * MvPolynomial.rename Sum.inr t₁) * F₂, ?_⟩
    have hprod : (algebraMap P A (s₁ * s₂) ⊗ₜ[ℚ] algebraMap P A (t₁ * t₂)) =
        (algebraMap P A s₁ ⊗ₜ[ℚ] algebraMap P A t₁) *
        (algebraMap P A s₂ ⊗ₜ[ℚ] algebraMap P A t₂) := by
      rw [map_mul, map_mul, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hprod, mul_add]
    conv_rhs =>
      simp only [map_add, map_mul, ψ_rename_inl, ψ_rename_inr, ← hF₁, ← hF₂,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    ring

private noncomputable def J (k : ℕ) : Ideal D :=
  Ideal.span {f : D | ∃ i < k, MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i) = f}

private lemma sub_rename_mem_J (k : ℕ) (F : D) : F - ρ k F ∈ J k := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    simp [ρ]
  | add F₁ F₂ h₁ h₂ =>
    have heq : (F₁ + F₂) - ρ k (F₁ + F₂) = (F₁ - ρ k F₁) + (F₂ - ρ k F₂) := by
      rw [map_add]
      ring
    rw [heq]
    exact (J k).add_mem h₁ h₂
  | mul_X F x hF =>
    have hx : (MvPolynomial.X x : D) - MvPolynomial.X (τ k x) ∈ J k := by
      cases x with
      | inl i => simp [τ]
      | inr i =>
        dsimp only [τ, Sum.elim_inr, σ]
        split_ifs with hi
        · have hmem : (MvPolynomial.X (Sum.inl i) : D) - MvPolynomial.X (Sum.inr i) ∈ J k :=
            Ideal.subset_span ⟨i, hi, rfl⟩
          have hneg : (MvPolynomial.X (Sum.inr i) : D) - MvPolynomial.X (Sum.inl i) =
              -((MvPolynomial.X (Sum.inl i) : D) - MvPolynomial.X (Sum.inr i)) := by ring
          rw [hneg]
          exact (J k).neg_mem hmem
        · simp
    have hρX : ρ k (MvPolynomial.X x) = MvPolynomial.X (τ k x) := by
      simp [ρ]
    have heq : F * MvPolynomial.X x - ρ k (F * MvPolynomial.X x) =
        MvPolynomial.X x * (F - ρ k F) + ρ k F * (MvPolynomial.X x - MvPolynomial.X (τ k x)) := by
      rw [map_mul, hρX]
      ring
    rw [heq]
    exact (J k).add_mem ((J k).mul_mem_left _ hF) ((J k).mul_mem_left _ hx)

private lemma ψ_mem_I_of_mem_J (k : ℕ) {F : D} (hF : F ∈ J k) : ψ F ∈ I k := by
  have hle : J k ≤ (I k).comap ψ.toRingHom := by
    rw [J, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    change ψ (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) ∈ I k
    have heq : ψ (MvPolynomial.X (Sum.inl i) - MvPolynomial.X (Sum.inr i)) = z i := by
      simp [ψ, z]
    rw [heq]
    exact Ideal.subset_span ⟨i, hi, rfl⟩
  exact hle hF

private lemma mem_I_iff_Φ_eq_zero (k : ℕ) (u : R) : u ∈ I k ↔ Φ k u = 0 := by
  constructor
  · intro hu
    have hle : I k ≤ RingHom.ker (Φ k).toRingHom := by
      rw [I, Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hik : i < k := hi
      change Φ k (z i) = 0
      simp [Φ, z, liftRename_algebraMap, σ, hik]
    exact hle hu
  · intro hu
    obtain ⟨s, t, hs, ht, F, hF⟩ := exists_common_denom u
    have hρ0 : ρ k F = 0 := by
      apply IsFractionRing.injective D K
      have h1 : (IsScalarTower.toAlgHom ℚ D K) (ρ k F) = Φ k (ψ F) :=
        (AlgHom.congr_fun (Φ_comp_ψ k) F).symm
      rw [map_zero]
      change (IsScalarTower.toAlgHom ℚ D K) (ρ k F) = 0
      rw [h1, ← hF, map_mul, hu, mul_zero]
    have hFJ : F ∈ J k := by
      have := sub_rename_mem_J k F
      rwa [hρ0, sub_zero] at this
    have hψI : ψ F ∈ I k := ψ_mem_I_of_mem_J k hFJ
    rw [← hF] at hψI
    have hsA : algebraMap P A s ≠ 0 :=
      (map_ne_zero_iff (algebraMap P A) (IsFractionRing.injective P A)).mpr hs
    have htA : algebraMap P A t ≠ 0 :=
      (map_ne_zero_iff (algebraMap P A) (IsFractionRing.injective P A)).mpr ht
    have hinv : ((algebraMap P A s)⁻¹ ⊗ₜ[ℚ] (algebraMap P A t)⁻¹) *
        ((algebraMap P A s ⊗ₜ[ℚ] algebraMap P A t) * u) = u := by
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hsA,
        inv_mul_cancel₀ htA]
      change (1 : R) * u = u
      rw [one_mul]
    rw [← hinv]
    exact (I k).mul_mem_left _ hψI

private lemma nontrivial_quot_I (k : ℕ) : Nontrivial (R ⧸ I k) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  intro htop
  have h1 : (1 : R) ∈ I k := by
    rw [htop]
    trivial
  have h0 : Φ k 1 = 0 := (mem_I_iff_Φ_eq_zero k 1).mp h1
  rw [map_one] at h0
  exact one_ne_zero h0

private lemma Φ_z_ne_zero (k : ℕ) : Φ k (z k) ≠ 0 := by
  have heq : Φ k (z k) =
      algebraMap D K (MvPolynomial.X (Sum.inl k) - MvPolynomial.X (Sum.inr k)) := by
    simp [Φ, z, liftRename_algebraMap, σ]
  rw [heq]
  intro h0
  have hD : (MvPolynomial.X (Sum.inl k) : D) - MvPolynomial.X (Sum.inr k) = 0 := by
    apply IsFractionRing.injective D K
    simpa using h0
  have heval := congrArg (MvPolynomial.eval (Sum.elim (fun _ : ℕ => (1 : ℚ)) (fun _ : ℕ => 0))) hD
  simp at heval

private noncomputable def mulZ (k : ℕ) : (R ⧸ I k) →ₗ[R] (R ⧸ I k) :=
  z k • LinearMap.id

private lemma mulZ_injective (k : ℕ) : Function.Injective (mulZ k) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using Submodule.Quotient.induction_on with | _ u =>
  have hmem : z k * u ∈ I k := by
    change Ideal.Quotient.mk (I k) (z k * u) = 0 at hq
    rwa [Ideal.Quotient.eq_zero_iff_mem] at hq
  have hΦ : Φ k (z k) * Φ k u = 0 := by
    rw [← map_mul]
    exact (mem_I_iff_Φ_eq_zero k (z k * u)).mp hmem
  have hu0 : Φ k u = 0 := (mul_eq_zero.mp hΦ).resolve_left (Φ_z_ne_zero k)
  change Ideal.Quotient.mk (I k) u = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact (mem_I_iff_Φ_eq_zero k u).mpr hu0

private lemma regular_diagonal (n : ℕ) : IsRegular R ((List.range n).map z) := by
  have hI (i : ℕ) (hi : i ≤ n) : Ideal.ofList (((List.range n).map z).take i) = I i := by
    rw [← List.map_take, List.take_range, min_eq_left hi]
    change Ideal.span {p | p ∈ (List.range i).map z} = Ideal.span (z '' {j | j < i})
    apply congrArg Ideal.span
    apply Set.ext
    intro p
    change p ∈ (List.range i).map z ↔ p ∈ z '' {j | j < i}
    simp only [List.mem_map, List.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  have htop (i : ℕ) : I i • (⊤ : Submodule R R) = I i := by
    change (I i * ⊤ : Ideal R) = I i
    exact Ideal.mul_top _
  refine ⟨⟨fun i hi => ?_⟩, ?_⟩
  · have hin : i ≤ n := Nat.le_of_lt (by simpa using hi)
    rw [hI i hin, htop]
    simp only [List.getElem_map, List.getElem_range]
    change Function.Injective (mulZ i)
    exact mulZ_injective i
  · have hn := hI n le_rfl
    rw [← List.map_take, List.take_range, min_self] at hn
    rw [hn, htop]
    intro h
    let : Nontrivial (R ⧸ I n) := nontrivial_quot_I n
    exact not_subsingleton (R ⧸ I n) (Submodule.Quotient.subsingleton_iff.mpr h.symm)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167899.main) := by
  intro hmain
  have hdim : injectiveDimension (ModuleCat.of R R) = ⊤ :=
    OMA.MO167899Regular.injectiveDimension_eq_top_of_unbounded_regular _
      (fun n => ⟨(List.range n).map z, by simp, regular_diagonal n⟩)
  simpa [injectiveDimension_tensorEnvModule_self, hdim] using
    hmain ℚ A A injectiveDimension_field_self_lt_top
