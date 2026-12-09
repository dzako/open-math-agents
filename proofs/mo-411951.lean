import OMAStatements.S_mo_411951
import Mathlib

/-!
# Disproof of `OMA.S_mo_411951.main`

We disprove `OMA.S_mo_411951.main` using the integrally closed domain
`A = ℚ[X] + Y · ℚ(X)[Y]` inside `(RatFunc ℚ)[Y]`, with `A₀ = ℤ[X] ⊆ A` and
`I₀ = (X) ⊆ A₀`.

* Every prime ideal `P` of `A` containing `X` strictly contains the nonzero prime ideal
  `𝔭₀ = Y · ℚ(X)[Y]`, so `height (I₀ A) ≥ 2`.
* In any finitely generated `ℤ`-subalgebra `S` with `A₀ ≤ S ≤ A`, `S` is Noetherian
  by Hilbert's Basis Theorem and `I₀ S = (X)` is a proper principal ideal, so by Krull's
  principal ideal theorem `height (I₀ S) ≤ 1`, a contradiction.
-/

namespace OMA.P_mo_411951

open Polynomial

private abbrev K : Type := RatFunc ℚ

private noncomputable def ι : Polynomial ℚ →+* K :=
  algebraMap (Polynomial ℚ) K

private lemma ι_inj : Function.Injective ι :=
  IsFractionRing.injective (Polynomial ℚ) K

private lemma mul_coeff_zero (p q : Polynomial K) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [coeff_zero_eq_eval_zero]

private noncomputable def A : Subring (Polynomial K) where
  carrier := { p | p.coeff 0 ∈ Set.range ι }
  zero_mem' := ⟨0, by simp [ι]⟩
  one_mem' := ⟨1, by simp [ι]⟩
  add_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [map_add, ha, hb, coeff_add]
  neg_mem' := by
    rintro p ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    rw [map_neg, ha, coeff_neg]
  mul_mem' := by
    rintro p q ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, ?_⟩
    rw [mul_coeff_zero, ← ha, ← hb, map_mul]

private lemma X_mul_mem (p : Polynomial K) : Polynomial.X * p ∈ A := by
  refine ⟨0, ?_⟩
  simp [ι]

private lemma isIntegrallyClosed_A : IsIntegrallyClosed A := by
  let F := FractionRing (Polynomial K)
  let : Algebra A F := RingHom.toAlgebra ((algebraMap (Polynomial K) F).comp A.subtype)
  have hfrac : IsFractionRing A F := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      apply isUnit_iff_ne_zero.mpr
      change algebraMap (Polynomial K) F x.1 ≠ 0
      intro h0
      have hx0 : x.1 = 0 := IsFractionRing.injective (Polynomial K) F (h0.trans (map_zero _).symm)
      exact (mem_nonZeroDivisors_iff_ne_zero.mp hx) (Subtype.ext hx0)
    · intro z
      obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial K)) z
      have hden0 : den.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den.2
      let aNum : A := ⟨Polynomial.X * num, X_mul_mem num⟩
      let aDen : A := ⟨Polynomial.X * den.1, X_mul_mem den.1⟩
      have haDen_mem : aDen ∈ nonZeroDivisors A := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        intro h0
        have hmul0 : Polynomial.X * den.1 = 0 := congrArg Subtype.val h0
        rcases mul_eq_zero.mp hmul0 with hX | hden
        · exact Polynomial.X_ne_zero hX
        · exact hden0 hden
      refine ⟨⟨aNum, ⟨aDen, haDen_mem⟩⟩, ?_⟩
      change z * algebraMap (Polynomial K) F (Polynomial.X * den.1) =
        algebraMap (Polynomial K) F (Polynomial.X * num)
      rw [map_mul, map_mul]
      calc
        z * (algebraMap (Polynomial K) F Polynomial.X * algebraMap (Polynomial K) F den.1)
            = (z * algebraMap (Polynomial K) F den.1) * algebraMap (Polynomial K) F Polynomial.X := by ring
        _ = algebraMap (Polynomial K) F num * algebraMap (Polynomial K) F Polynomial.X := by rw [hnd]
        _ = algebraMap (Polynomial K) F Polynomial.X * algebraMap (Polynomial K) F num := by ring
    · intro x y hxy
      have hval : x.1 = y.1 := IsFractionRing.injective (Polynomial K) F hxy
      exact ⟨1, by simp [Subtype.ext hval]⟩
  let : IsFractionRing A F := hfrac
  rw [isIntegrallyClosed_iff F]
  intro z hz
  have hz_poly : IsIntegral (Polynomial K) z := by
    rcases hz with ⟨P, hPmonic, hPeval⟩
    refine ⟨P.map A.subtype, hPmonic.map A.subtype, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hPeval
  obtain ⟨p, rfl⟩ := (isIntegrallyClosed_iff F).mp inferInstance hz_poly
  rcases hz with ⟨P, hPmonic, hPeval⟩
  have hP0 : Polynomial.eval₂ A.subtype p P = 0 := by
    apply IsFractionRing.injective (Polynomial K) F
    have hcomp : ((algebraMap (Polynomial K) F).comp A.subtype) = algebraMap A F := rfl
    rw [Polynomial.hom_eval₂ P A.subtype (algebraMap (Polynomial K) F) p, hcomp]
    simpa [map_zero] using hPeval
  let R₀ : Subring K := ι.range
  let eR : Polynomial ℚ ≃+* R₀ := RingEquiv.ofBijective ι.rangeRestrict ⟨by
    intro a b hab
    exact ι_inj (congrArg Subtype.val hab), ι.rangeRestrict_surjective⟩
  let ev0 : A →+* R₀ :=
    { toFun := fun a => ⟨a.1.coeff 0, a.2⟩
      map_zero' := Subtype.ext (by simp)
      map_one' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (mul_coeff_zero a.1 b.1) }
  have hp_int_R0 : IsIntegral R₀ (p.coeff 0) := by
    refine ⟨P.map ev0, hPmonic.map ev0, ?_⟩
    have hev := congrArg (Polynomial.eval (0 : K)) hP0
    have hcoeff0 : ∀ q : Polynomial K, q.eval 0 = q.coeff 0 := fun q =>
      (coeff_zero_eq_eval_zero q).symm
    have hev_lhs :
        (Polynomial.eval₂ A.subtype p P).eval 0 =
          Polynomial.eval₂ (R₀.subtype) (p.coeff 0) (P.map ev0) := by
      have hring : (Polynomial.evalRingHom (0 : K)).comp A.subtype = R₀.subtype.comp ev0 := by
        ext a
        exact hcoeff0 a.1
      change (Polynomial.evalRingHom (0 : K)) (Polynomial.eval₂ A.subtype p P) = _
      rw [Polynomial.hom_eval₂ P A.subtype (Polynomial.evalRingHom (0 : K)) p, hring,
        ← Polynomial.eval₂_map]
      change eval₂ R₀.subtype (p.eval 0) (map ev0 P) = _
      rw [hcoeff0]
    change Polynomial.eval₂ (R₀.subtype) (p.coeff 0) (P.map ev0) = 0
    rw [← hev_lhs, hev, Polynomial.eval_zero]
  have hp_int_poly : IsIntegral (Polynomial ℚ) (p.coeff 0) := by
    rcases hp_int_R0 with ⟨Q, hQmonic, hQeval⟩
    refine ⟨Q.map eR.symm.toRingHom, hQmonic.map eR.symm.toRingHom, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : ι.comp eR.symm.toRingHom = R₀.subtype := by
      ext r
      change ι (eR.symm r) = r.1
      have hr : eR (eR.symm r) = r := eR.apply_symm_apply r
      exact congrArg Subtype.val hr
    change Polynomial.eval₂ (ι.comp eR.symm.toRingHom) (p.coeff 0) Q = 0
    rw [hcomp]
    exact hQeval
  obtain ⟨c₀, hc₀⟩ := (isIntegrallyClosed_iff K).mp inferInstance hp_int_poly
  refine ⟨⟨p, ⟨c₀, hc₀⟩⟩, rfl⟩

private noncomputable def xK : K := ι Polynomial.X

private lemma xK_ne_zero : xK ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero (ι_inj (h.trans (map_zero ι).symm))

private noncomputable def xA : A :=
  ⟨Polynomial.C xK, ⟨Polynomial.X, by simp [ι, xK]⟩⟩

private noncomputable def A₀ : Subalgebra ℤ A :=
  Algebra.adjoin ℤ ({xA} : Set A)

private lemma A₀_fg : A₀.FG := ⟨{xA}, by simp [A₀]⟩

private noncomputable def xA₀ : A₀ :=
  ⟨xA, Algebra.subset_adjoin (Set.mem_singleton xA)⟩

private noncomputable def I₀ : Ideal A₀ :=
  Ideal.span ({xA₀} : Set A₀)

private lemma I₀_fg : I₀.FG := ⟨{xA₀}, by simp [I₀]⟩

private noncomputable def evK : A →+* K where
  toFun a := a.1.coeff 0
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp
  map_mul' a b := mul_coeff_zero a.1 b.1

private noncomputable def p₀ : Ideal A := RingHom.ker evK

private lemma p₀_isPrime : p₀.IsPrime := RingHom.ker_isPrime evK

private lemma bot_lt_p₀ : (⊥ : Ideal A) < p₀ := by
  rw [lt_iff_le_and_ne]
  refine ⟨bot_le, ?_⟩
  intro h
  let yA : A := ⟨Polynomial.X, ⟨0, by simp [ι]⟩⟩
  have hy_mem : yA ∈ p₀ := by
    change (Polynomial.X : Polynomial K).coeff 0 = 0
    simp
  have hy_ne : yA ≠ 0 := by
    intro h0
    exact Polynomial.X_ne_zero (congrArg Subtype.val h0)
  rw [← h] at hy_mem
  exact hy_ne hy_mem

private lemma one_le_p₀_height : ((1 : ℕ) : ℕ∞) ≤ p₀.height := by
  let : p₀.IsPrime := p₀_isPrime
  by_contra hlt
  rw [not_le] at hlt
  have h0 : p₀.height ≤ ((0 : ℕ) : ℕ∞) := by
    cases hval : p₀.height with
    | top => simp [hval] at hlt
    | coe n =>
      simp [hval] at hlt
      have hn : n ≤ 0 := by omega
      exact_mod_cast hn
  have hbot_prime : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
  have hbot_lt := (Ideal.height_le_iff.mp h0) ⊥ hbot_prime bot_lt_p₀
  exact not_lt_of_ge (zero_le : 0 ≤ (⊥ : Ideal A).height) hbot_lt

private lemma two_le_height_of_prime (P : Ideal A) (hP : P.IsPrime)
    (hxP : xA ∈ P) : ((2 : ℕ) : ℕ∞) ≤ P.height := by
  have hp₀_lt_P : p₀ < P := by
    rw [lt_iff_le_and_ne]
    refine ⟨?_, ?_⟩
    · intro g hg
      have hg0 : g.1.coeff 0 = 0 := hg
      have hmem : Polynomial.C xK⁻¹ * g.1 ∈ A := by
        refine ⟨0, ?_⟩
        simp [ι, hg0]
      let hA : A := ⟨Polynomial.C xK⁻¹ * g.1, hmem⟩
      have hmul : xA * hA = g := by
        apply Subtype.ext
        change Polynomial.C xK * (Polynomial.C xK⁻¹ * g.1) = g.1
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ xK_ne_zero, map_one, one_mul]
      rw [← hmul]
      exact P.mul_mem_right hA hxP
    · intro heq
      have hx_p₀ : xA ∈ p₀ := heq ▸ hxP
      change (Polynomial.C xK).coeff 0 = 0 at hx_p₀
      simp at hx_p₀
      exact xK_ne_zero hx_p₀
  let : P.IsPrime := hP
  by_contra hlt
  rw [not_le] at hlt
  have h1 : P.height ≤ ((1 : ℕ) : ℕ∞) := by
    cases hval : P.height with
    | top => simp [hval] at hlt
    | coe n =>
      simp [hval] at hlt
      have hn : n ≤ 1 := by omega
      exact_mod_cast hn
  have hp₀_lt := (Ideal.height_le_iff.mp h1) p₀ p₀_isPrime hp₀_lt_P
  exact not_lt_of_ge one_le_p₀_height hp₀_lt

private lemma two_le_height_span_xA :
    ((2 : ℕ) : ℕ∞) ≤ (Ideal.span ({xA} : Set A)).height := by
  dsimp [Ideal.height]
  refine le_iInf fun P => le_iInf fun hP => ?_
  have hP_prime : P.IsPrime := hP.1.1
  have hP_le : Ideal.span ({xA} : Set A) ≤ P := hP.1.2
  have hxP : xA ∈ P := hP_le (Ideal.subset_span (Set.mem_singleton xA))
  have hP_self : P ∈ P.minimalPrimes := ⟨⟨hP_prime, le_rfl⟩, fun Q hQ _ => hQ.2⟩
  refine le_trans (two_le_height_of_prime P hP_prime hxP) ?_
  dsimp [Ideal.height]
  exact iInf₂_le P hP_self

private lemma disproof_aux : ¬ (type_of% @OMA.S_mo_411951.main) := by
  intro hmain
  have hI_map : I₀.map A₀.val.toRingHom = Ideal.span ({xA} : Set A) := by
    dsimp [I₀]
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hne_topA : I₀.map A₀.val.toRingHom ≠ ⊤ := by
    rw [hI_map, Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨b, hb⟩
    have hb0 := (congrArg (fun p : Polynomial K => p.coeff 0) (congrArg Subtype.val hb)).symm
    change (Polynomial.C xK * b.1).coeff 0 = (1 : Polynomial K).coeff 0 at hb0
    rw [coeff_C_mul, coeff_one_zero] at hb0
    rcases b.2 with ⟨q, hq⟩
    have h1 : ι (Polynomial.X * q) = ι 1 := by
      rw [map_mul, map_one, hq]
      exact hb0
    have hX1 : Polynomial.X * q = 1 := ι_inj h1
    have hev := congrArg (Polynomial.eval (0 : ℚ)) hX1
    simp at hev
  have hheightA : 2 ≤ (I₀.map A₀.val.toRingHom).height := by
    rw [hI_map]
    exact two_le_height_span_xA
  let : IsIntegrallyClosed A := isIntegrallyClosed_A
  obtain ⟨S, hle, hSFG, hheightS⟩ :=
    hmain A A₀ A₀_fg I₀ I₀_fg hne_topA hheightA
  let I_S : Ideal S := I₀.map (Subalgebra.inclusion hle).toRingHom
  have hI_S_eq : I_S = Ideal.span ({⟨xA, hle xA₀.2⟩} : Set S) := by
    dsimp [I_S, I₀]
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have hI_S_ne_top : I_S ≠ ⊤ := by
    intro htop
    have hmap_comp : I_S.map S.val.toRingHom = I₀.map A₀.val.toRingHom := by
      dsimp [I_S]
      rw [Ideal.map_map]
      rfl
    rw [htop, Ideal.map_top] at hmap_comp
    exact hne_topA hmap_comp.symm
  have : Algebra.FiniteType ℤ S := (Subalgebra.fg_iff_finiteType S).mp hSFG
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  have hle1 : I_S.height ≤ 1 := by
    have hfin := Ideal.height_le_spanFinrank I_S hI_S_ne_top
    have hrank : I_S.spanFinrank ≤ 1 := by
      rw [hI_S_eq]
      calc
        (Ideal.span ({⟨xA, hle xA₀.2⟩} : Set S)).spanFinrank
            ≤ ({⟨xA, hle xA₀.2⟩} : Set S).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton _)
        _ = 1 := Set.ncard_singleton _
    exact le_trans hfin (by exact_mod_cast hrank)
  exact not_lt_of_ge hle1 (lt_of_lt_of_le (by decide) hheightS)

end OMA.P_mo_411951

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411951.main) := OMA.P_mo_411951.disproof_aux
