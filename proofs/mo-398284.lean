import OMAStatements.S_mo_398284

open scoped Matrix

namespace OMA_mo_398284

open OMA.S_mo_398284

/-! ### Section 1: Explicit definite quaternion algebra `B = (-7, -13)_ℚ` -/

/-- The rational quaternion algebra `(-7, -13)_ℚ`, with `i² = -7`, `j² = -13`, `ij = k = -ji`. -/
private abbrev B := QuaternionAlgebra ℚ (-7 : ℚ) 0 (-13 : ℚ)

private def bOne : B := ⟨1, 0, 0, 0⟩
private def bI : B := ⟨0, 1, 0, 0⟩
private def bJ : B := ⟨0, 0, 1, 0⟩
private def bK : B := ⟨0, 0, 0, 1⟩

private def nrd (x : B) : ℚ :=
  x.re ^ 2 + 7 * x.imI ^ 2 + 13 * x.imJ ^ 2 + 91 * x.imK ^ 2

private def trd (x : B) : ℚ := 2 * x.re

private lemma nrd_mul (x y : B) : nrd (x * y) = nrd x * nrd y := by
  unfold nrd
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

private lemma nrd_eq_zero_iff (x : B) : nrd x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold nrd at h
    have hre : x.re = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have hi : x.imI = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have hj : x.imJ = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have hk : x.imK = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    ext <;> simp [hre, hi, hj, hk]
  · rintro rfl
    simp [nrd]

private lemma nrd_pos_of_ne_zero {x : B} (hx : x ≠ 0) : 0 < nrd x := by
  have hge : 0 ≤ nrd x := by
    unfold nrd
    positivity
  exact lt_of_le_of_ne hge (Ne.symm (mt (nrd_eq_zero_iff x).mp hx))

private lemma exists_inv_of_ne_zero {x : B} (hx : x ≠ 0) : ∃ y : B, x * y = 1 ∧ y * x = 1 := by
  have hn : nrd x ≠ 0 := mt (nrd_eq_zero_iff x).mp hx
  let y : B := ⟨x.re / nrd x, -x.imI / nrd x, -x.imJ / nrd x, -x.imK / nrd x⟩
  refine ⟨y, ?_, ?_⟩
  · ext <;> simp only [y, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_one,
      QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one] <;>
    · unfold nrd at hn ⊢; field_simp [hn]; ring
  · ext <;> simp only [y, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_one,
      QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one] <;>
    · unfold nrd at hn ⊢; field_simp [hn]; ring

private lemma isSimpleRing_B : IsSimpleRing B := by
  have : Nontrivial B := ⟨⟨1, 0, by intro h; have := congrArg QuaternionAlgebra.re h; norm_num at this⟩⟩
  have : Nontrivial (TwoSidedIdeal B) := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
  refine IsSimpleRing.mk ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    rw [eq_top_iff]
    have hex : ∃ x ∈ I, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hI
      ext x
      simp only [TwoSidedIdeal.mem_bot]
      exact ⟨fun hx => hall x hx, fun hx => hx ▸ I.zero_mem⟩
    obtain ⟨x, hxI, hx0⟩ := hex
    obtain ⟨y, hxy, _⟩ := exists_inv_of_ne_zero hx0
    have h1 : (1 : B) ∈ I := hxy ▸ I.mul_mem_right x y hxI
    intro z _
    have hz : z * (1 : B) = z := mul_one z
    exact hz ▸ I.mul_mem_left z 1 h1

private lemma central_B : ∀ a : B, (∀ x : B, Commute a x) → ∃ q : ℚ, a = algebraMap ℚ B q := by
  intro a ha
  have hi := ha bI
  have hj := ha bJ
  have h1 := congrArg QuaternionAlgebra.imK hi
  have h2 := congrArg QuaternionAlgebra.imJ hi
  have h3 := congrArg QuaternionAlgebra.imK hj
  simp only [bI, bJ, QuaternionAlgebra.imK_mul, QuaternionAlgebra.imJ_mul] at h1 h2 h3
  have haJ : a.imJ = 0 := by linarith
  have haK : a.imK = 0 := by linarith
  have haI : a.imI = 0 := by linarith
  refine ⟨a.re, ?_⟩
  ext <;> simp [haI, haJ, haK]

private noncomputable def basisQ : Module.Basis (Fin 4) ℚ B :=
  Module.Basis.ofEquivFun {
    toFun := fun x => ![x.re, x.imI, x.imJ, x.imK]
    invFun := fun v => ⟨v 0, v 1, v 2, v 3⟩
    left_inv := fun x => by ext <;> rfl
    right_inv := fun v => by ext i; fin_cases i <;> rfl
    map_add' := fun x y => by ext i; fin_cases i <;> rfl
    map_smul' := fun r x => by ext i; fin_cases i <;> rfl
  }

private lemma finrank_B : Module.finrank ℚ B = 2 ^ 2 := by
  have h := Module.finrank_eq_card_basis basisQ
  simpa using h

private lemma finiteDimensional_B : FiniteDimensional ℚ B :=
  Module.Finite.of_basis basisQ

private lemma algebraMap_B_eq (q : ℚ) : algebraMap ℚ B q = ⟨q, 0, 0, 0⟩ := rfl

private lemma quad_eq (x : B) :
    x * x - algebraMap ℚ B (trd x) * x + algebraMap ℚ B (nrd x) = 0 := by
  rw [algebraMap_B_eq, algebraMap_B_eq]
  ext <;> simp only [trd, nrd, QuaternionAlgebra.re_add, QuaternionAlgebra.re_sub,
    QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_sub,
    QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_sub,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_sub,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
    QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero] <;> ring

/-! ### Section 2: Integrality implies `trd x ∈ ℤ` and `nrd x ∈ ℤ` -/

private lemma rat_isInt_of_integral {q : ℚ} (hq : IsIntegral ℤ q) : ∃ z : ℤ, q = z := by
  have h := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ) (x := q)).mp hq
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hz.symm⟩

private lemma trd_nrd_isInt_of_integral {x : B} (hx : IsIntegral ℤ x) :
    (∃ t : ℤ, trd x = t) ∧ (∃ n : ℤ, nrd x = n) := by
  by_cases hrat : ∃ q : ℚ, x = algebraMap ℚ B q
  · obtain ⟨q, rfl⟩ := hrat
    have hq_int : IsIntegral ℤ q := by
      obtain ⟨p, hp_monic, hp_eval⟩ := hx
      refine ⟨p, hp_monic, ?_⟩
      have hinj : Function.Injective (algebraMap ℚ B) := by
        intro a b hab
        have := congrArg QuaternionAlgebra.re hab
        simpa using this
      apply hinj
      rw [map_zero, ← hp_eval]
      have hcomm : (algebraMap ℚ B).comp (algebraMap ℤ ℚ) = algebraMap ℤ B := rfl
      rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow]
      rfl
    obtain ⟨z, rfl⟩ := rat_isInt_of_integral hq_int
    refine ⟨⟨2 * z, ?_⟩, ⟨z ^ 2, ?_⟩⟩
    · simp [trd]
    · simp [nrd]
  · -- x ∉ ℚ, so X^2 - trd x * X + nrd x is the minimal polynomial of x over ℚ
    let P : Polynomial ℚ :=
      Polynomial.X ^ 2 - Polynomial.C (trd x) * Polynomial.X + Polynomial.C (nrd x)
    have hP_monic : P.Monic := by
      dsimp only [P]
      have hdeg1 : (Polynomial.C (trd x) * Polynomial.X).natDegree < (Polynomial.X ^ 2 : Polynomial ℚ).natDegree := by
        calc (Polynomial.C (trd x) * Polynomial.X).natDegree
            ≤ (Polynomial.C (trd x)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + 1 := by simp
          _ < 2 := by omega
          _ = (Polynomial.X ^ 2 : Polynomial ℚ).natDegree := by simp
      have hsub : (Polynomial.X ^ 2 - Polynomial.C (trd x) * Polynomial.X : Polynomial ℚ).Monic :=
        (Polynomial.monic_X_pow 2).sub_of_left (Polynomial.degree_lt_degree hdeg1)
      have hdeg2 : (Polynomial.C (nrd x) : Polynomial ℚ).degree <
          (Polynomial.X ^ 2 - Polynomial.C (trd x) * Polynomial.X : Polynomial ℚ).degree := by
        have h2 : (Polynomial.X ^ 2 - Polynomial.C (trd x) * Polynomial.X : Polynomial ℚ).natDegree = 2 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg1]; simp
        exact lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_eq_natDegree hsub.ne_zero, h2]; decide)
      exact hsub.add_of_left hdeg2
    have hP_eval : Polynomial.aeval x P = 0 := by
      dsimp only [P]
      simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      rw [pow_two]
      exact quad_eq x
    have hP_irr : Irreducible P := by
      -- Degree 2 polynomial over ℚ with no root in ℚ (since x ∉ ℚ and P(q) = nrd(x - q) > 0)
      have hdegP : P.natDegree = 2 := by
        dsimp only [P]
        have hdeg1 : (Polynomial.C (trd x) * Polynomial.X).natDegree < 2 := by
          calc (Polynomial.C (trd x) * Polynomial.X).natDegree
              ≤ (Polynomial.C (trd x)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
            _ ≤ 0 + 1 := by simp
            _ < 2 := by omega
        have hdegX2 : (Polynomial.X ^ 2 : Polynomial ℚ).natDegree = 2 := by simp
        have h1 : (Polynomial.X ^ 2 - Polynomial.C (trd x) * Polynomial.X : Polynomial ℚ).natDegree = 2 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hdegX2]
        have h2 : (Polynomial.C (nrd x) : Polynomial ℚ).natDegree < 2 := by simp
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
      have hnoroot : ∀ q : ℚ, P.eval q ≠ 0 := by
        intro q hq0
        have hval : P.eval q = nrd (x - algebraMap ℚ B q) := by
          rw [algebraMap_B_eq]
          dsimp only [P, trd, nrd]
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
            QuaternionAlgebra.re_sub, QuaternionAlgebra.imI_sub,
            QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub]
          ring
        rw [hval, nrd_eq_zero_iff, sub_eq_zero] at hq0
        exact hrat ⟨q, hq0⟩
      rw [irreducible_iff]
      refine ⟨fun hu => by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab => ?_⟩
      have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hP_monic.ne_zero hab
      have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hP_monic.ne_zero hab
      have hd : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdegP]
      by_cases ha : a.natDegree = 0
      · left; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl)
      · by_cases hb : b.natDegree = 0
        · right; exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl)
        · exfalso
          have ha1 : a.natDegree = 1 := by omega
          have hr : ∃ q : ℚ, a.eval q = 0 := by
            set a1 : ℚ := a.coeff 1
            set a0 : ℚ := a.coeff 0
            have ha_eq : a = Polynomial.C a1 * Polynomial.X + Polynomial.C a0 := by
              ext n
              match n with
              | 0 => simp [a0]
              | 1 => simp [a1]
              | n + 2 =>
                have hgt : a.natDegree < n + 2 := by omega
                simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
            have hc1 : a1 ≠ 0 := by
              change a.coeff 1 ≠ 0
              rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
            refine ⟨-a0 / a1, ?_⟩
            rw [ha_eq]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            field_simp [hc1]; ring
          obtain ⟨q, hq⟩ := hr
          have hPq : P.eval q = 0 := by rw [hab, Polynomial.eval_mul, hq, zero_mul]
          exact hnoroot q hPq
    have hPZ : ∃ PZ : Polynomial ℤ, PZ.map (algebraMap ℤ ℚ) = P := by
      obtain ⟨pZ, hpZ_monic, hpZ_eval⟩ := hx
      have hmin : minpoly ℚ x = P :=
        (minpoly.eq_of_irreducible_of_monic hP_irr hP_eval hP_monic).symm
      have hP_dvd : P ∣ pZ.map (algebraMap ℤ ℚ) := by
        rw [← hmin]
        exact minpoly.dvd ℚ x (by rw [Polynomial.aeval_map_algebraMap]; exact hpZ_eval)
      have : Fact (Irreducible P) := ⟨hP_irr⟩
      let r : AdjoinRoot P := AdjoinRoot.root P
      have hrP : Polynomial.aeval r P = 0 := by
        dsimp only [r]; rw [Polynomial.aeval_def]; exact AdjoinRoot.eval₂_root P
      have hr_int : IsIntegral ℤ r := by
        refine ⟨pZ, hpZ_monic, ?_⟩
        obtain ⟨Q, hQ⟩ := hP_dvd
        have h1 : Polynomial.aeval r (pZ.map (algebraMap ℤ ℚ)) = 0 := by
          rw [hQ, map_mul, hrP, zero_mul]
        rw [Polynomial.aeval_def, Polynomial.eval₂_map] at h1
        have hcomp : (algebraMap ℚ (AdjoinRoot P)).comp (algebraMap ℤ ℚ) =
            algebraMap ℤ (AdjoinRoot P) := RingHom.ext_int _ _
        rwa [hcomp] at h1
      have hmin_r : minpoly ℚ r = P :=
        (minpoly.eq_of_irreducible_of_monic hP_irr hrP hP_monic).symm
      have hminZ := minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) hr_int
      exact ⟨minpoly ℤ r, by rw [← hminZ, hmin_r]⟩
    obtain ⟨PZ, hPZ⟩ := hPZ
    have ht : PZ.coeff 1 = -trd x := by
      have h1 := congrArg (fun f : Polynomial ℚ => f.coeff 1) hPZ
      simp only [Polynomial.coeff_map, eq_intCast] at h1
      have hP1 : P.coeff 1 = -trd x := by
        dsimp only [P]
        simp [Polynomial.coeff_X_pow]
      linarith
    have hn : PZ.coeff 0 = nrd x := by
      have h0 := congrArg (fun f : Polynomial ℚ => f.coeff 0) hPZ
      simp only [Polynomial.coeff_map, eq_intCast] at h0
      have hP0 : P.coeff 0 = nrd x := by
        dsimp only [P]
        simp [Polynomial.coeff_X_pow]
      linarith
    exact ⟨⟨-(PZ.coeff 1), by push_cast; linarith⟩, ⟨PZ.coeff 0, by linarith⟩⟩

/-! ### Section 3: Explicit maximal order `O` of reduced discriminant `13` -/

private def e0 : B := ⟨1, 0, 0, 0⟩
private def e1 : B := ⟨1 / 2, 1 / 2, 0, 0⟩
private def e2 : B := ⟨0, 0, 1 / 2, 1 / 2⟩
private def e3 : B := ⟨0, 1 / 7, 0, 1 / 7⟩

private def mkO (c0 c1 c2 c3 : ℤ) : B :=
  (c0 : ℚ) • e0 + (c1 : ℚ) • e1 + (c2 : ℚ) • e2 + (c3 : ℚ) • e3

private lemma mkO_coords (c0 c1 c2 c3 : ℤ) :
    mkO c0 c1 c2 c3 =
      ⟨(c0 : ℚ) + (c1 : ℚ) / 2, (c1 : ℚ) / 2 + (c3 : ℚ) / 7,
       (c2 : ℚ) / 2, (c2 : ℚ) / 2 + (c3 : ℚ) / 7⟩ := by
  ext <;> simp [mkO, e0, e1, e2, e3] <;> ring

private lemma mkO_inj {c0 c1 c2 c3 d0 d1 d2 d3 : ℤ}
    (h : mkO c0 c1 c2 c3 = mkO d0 d1 d2 d3) :
    c0 = d0 ∧ c1 = d1 ∧ c2 = d2 ∧ c3 = d3 := by
  rw [mkO_coords, mkO_coords] at h
  have hre := congrArg QuaternionAlgebra.re h
  have hi := congrArg QuaternionAlgebra.imI h
  have hj := congrArg QuaternionAlgebra.imJ h
  have hk := congrArg QuaternionAlgebra.imK h
  dsimp only at hre hi hj hk
  have hc2 : (c2 : ℚ) = (d2 : ℚ) := by linarith
  have hc3 : (c3 : ℚ) = (d3 : ℚ) := by linarith
  have hc1 : (c1 : ℚ) = (d1 : ℚ) := by linarith
  have hc0 : (c0 : ℚ) = (d0 : ℚ) := by linarith
  exact ⟨by exact_mod_cast hc0, by exact_mod_cast hc1, by exact_mod_cast hc2, by exact_mod_cast hc3⟩

private lemma mkO_add (c0 c1 c2 c3 d0 d1 d2 d3 : ℤ) :
    mkO c0 c1 c2 c3 + mkO d0 d1 d2 d3 = mkO (c0 + d0) (c1 + d1) (c2 + d2) (c3 + d3) := by
  rw [mkO_coords, mkO_coords, mkO_coords]
  ext <;> simp <;> ring

private lemma mkO_neg (c0 c1 c2 c3 : ℤ) :
    -mkO c0 c1 c2 c3 = mkO (-c0) (-c1) (-c2) (-c3) := by
  rw [mkO_coords, mkO_coords]
  ext <;> simp <;> ring

private lemma mkO_mul (c0 c1 c2 c3 d0 d1 d2 d3 : ℤ) :
    mkO c0 c1 c2 c3 * mkO d0 d1 d2 d3 =
      mkO (c0 * d0 - 2 * c1 * d1 + 2 * c1 * d2 - 2 * c2 * d1 - 26 * c2 * d2 - 8 * c2 * d3 - c3 * d1 - 5 * c3 * d2 - 2 * c3 * d3)
          (c0 * d1 + c1 * d0 + c1 * d1 - 4 * c1 * d2 - c1 * d3 + 4 * c2 * d1 + 3 * c2 * d3 + c3 * d1 - 3 * c3 * d2)
          (c0 * d2 - 3 * c1 * d2 - c1 * d3 + c2 * d0 + 4 * c2 * d1 + c2 * d3 + c3 * d1 - c3 * d2)
          (c0 * d3 + 14 * c1 * d2 + 4 * c1 * d3 - 14 * c2 * d1 - 4 * c2 * d3 + c3 * d0 - 3 * c3 * d1 + 4 * c3 * d2) := by
  rw [mkO_coords, mkO_coords, mkO_coords]
  ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> push_cast <;> ring

private def Ocarrier : Set B := {x | ∃ c0 c1 c2 c3 : ℤ, x = mkO c0 c1 c2 c3}

private def maxOrder : Subalgebra ℤ B where
  carrier := Ocarrier
  mul_mem' := by
    rintro _ _ ⟨c0, c1, c2, c3, rfl⟩ ⟨d0, d1, d2, d3, rfl⟩
    exact ⟨_, _, _, _, mkO_mul c0 c1 c2 c3 d0 d1 d2 d3⟩
  one_mem' := ⟨1, 0, 0, 0, by rw [mkO_coords]; ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨c0, c1, c2, c3, rfl⟩ ⟨d0, d1, d2, d3, rfl⟩
    exact ⟨_, _, _, _, mkO_add c0 c1 c2 c3 d0 d1 d2 d3⟩
  zero_mem' := ⟨0, 0, 0, 0, by rw [mkO_coords]; ext <;> simp⟩
  algebraMap_mem' := fun z => ⟨z, 0, 0, 0, by
    rw [mkO_coords]
    ext <;> simp [algebraMap_int_eq]⟩

private lemma maxOrder_full : IsFullOrder maxOrder := by
  constructor
  · -- Module.Finite ℤ maxOrder: generated by 4 elements e0, e1, e2, e3
    let g0 : maxOrder := ⟨e0, ⟨1, 0, 0, 0, by simp [mkO]⟩⟩
    let g1 : maxOrder := ⟨e1, ⟨0, 1, 0, 0, by simp [mkO]⟩⟩
    let g2 : maxOrder := ⟨e2, ⟨0, 0, 1, 0, by simp [mkO]⟩⟩
    let g3 : maxOrder := ⟨e3, ⟨0, 0, 0, 1, by simp [mkO]⟩⟩
    refine Module.Finite.of_surjective
      ({ toFun := fun v : Fin 4 → ℤ =>
          v 0 • g0 + v 1 • g1 + v 2 • g2 + v 3 • g3
         map_add' := fun u v => by
           simp only [Pi.add_apply, add_smul]
           abel
         map_smul' := fun r v => by
           simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_add, mul_smul] } :
        (Fin 4 → ℤ) →ₗ[ℤ] maxOrder) ?_
    rintro ⟨x, c0, c1, c2, c3, rfl⟩
    refine ⟨![c0, c1, c2, c3], ?_⟩
    apply Subtype.ext
    change c0 • e0 + c1 • e1 + c2 • e2 + c3 • e3 = mkO c0 c1 c2 c3
    simp only [mkO, Int.cast_smul_eq_zsmul]
  · -- Submodule.span ℚ (maxOrder : Set B) = ⊤
    rw [eq_top_iff]
    intro x _
    have he0 : e0 ∈ Submodule.span ℚ (maxOrder : Set B) :=
      Submodule.subset_span ⟨1, 0, 0, 0, by simp [mkO]⟩
    have he1 : e1 ∈ Submodule.span ℚ (maxOrder : Set B) :=
      Submodule.subset_span ⟨0, 1, 0, 0, by simp [mkO]⟩
    have he2 : e2 ∈ Submodule.span ℚ (maxOrder : Set B) :=
      Submodule.subset_span ⟨0, 0, 1, 0, by simp [mkO]⟩
    have he3 : e3 ∈ Submodule.span ℚ (maxOrder : Set B) :=
      Submodule.subset_span ⟨0, 0, 0, 1, by simp [mkO]⟩
    have hx_eq : x = (x.re - x.imI + x.imK - x.imJ) • e0 +
        (2 * x.imI - 2 * x.imK + 2 * x.imJ) • e1 +
        (2 * x.imJ) • e2 + (7 * x.imK - 7 * x.imJ) • e3 := by
      ext <;> simp [e0, e1, e2, e3] <;> ring
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
      (Submodule.smul_mem _ _ he2)) (Submodule.smul_mem _ _ he3)

private lemma nrd_mkO (c0 c1 c2 c3 : ℤ) :
    nrd (mkO c0 c1 c2 c3) =
      ((c0 ^ 2 + c0 * c1 + 2 * c1 ^ 2 + c1 * c3 + 26 * c2 ^ 2 + 13 * c2 * c3 + 2 * c3 ^ 2 : ℤ) : ℚ) := by
  rw [mkO_coords]
  unfold nrd
  push_cast
  ring

private lemma quad_sum_sq (c0 c1 c2 c3 : ℤ) :
    28 * (c0 ^ 2 + c0 * c1 + 2 * c1 ^ 2 + c1 * c3 + 26 * c2 ^ 2 + 13 * c2 * c3 + 2 * c3 ^ 2) =
      7 * (2 * c0 + c1) ^ 2 + (7 * c1 + 2 * c3) ^ 2 + 13 * (2 * c3 + 7 * c2) ^ 2 + 91 * c2 ^ 2 := by
  ring

private lemma dvd13_of_seven_sq_add_sq {X Y : ℤ} (h : 13 ∣ 7 * X ^ 2 + Y ^ 2) :
    13 ∣ X ∧ 13 ∣ Y := by
  have hmod : ∀ a b : ZMod 13, (7 : ZMod 13) * a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have hZ : (7 : ZMod 13) * (X : ZMod 13) ^ 2 + (Y : ZMod 13) ^ 2 = 0 := by
    have h0 : ((7 * X ^ 2 + Y ^ 2 : ℤ) : ZMod 13) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 13).mpr h
    simpa using h0
  obtain ⟨hX, hY⟩ := hmod (X : ZMod 13) (Y : ZMod 13) hZ
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd X 13).mp hX,
    (ZMod.intCast_zmod_eq_zero_iff_dvd Y 13).mp hY⟩

private lemma maxOrder_isMax : IsMaxOrder maxOrder := by
  refine ⟨maxOrder_full, fun O' hO'_full hle => ?_⟩
  apply le_antisymm _ hle
  intro x hxO'
  have : Module.Finite ℤ O' := hO'_full.1
  have hint_all : ∀ y : B, y ∈ O' → (∃ t : ℤ, trd y = t) ∧ (∃ n : ℤ, nrd y = n) := by
    intro y hy
    have hy_int : IsIntegral ℤ (⟨y, hy⟩ : O') := Algebra.IsIntegral.isIntegral _
    have hyB : IsIntegral ℤ y := by
      obtain ⟨p, hp_monic, hp_eval⟩ := hy_int
      refine ⟨p, hp_monic, ?_⟩
      have hval := congrArg Subtype.val hp_eval
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hval
    exact trd_nrd_isInt_of_integral hyB
  -- Get integer traces t_s = trd (x * e_s)
  have he0' : e0 ∈ O' := hle ⟨1, 0, 0, 0, by simp [mkO]⟩
  have he1' : e1 ∈ O' := hle ⟨0, 1, 0, 0, by simp [mkO]⟩
  have he2' : e2 ∈ O' := hle ⟨0, 0, 1, 0, by simp [mkO]⟩
  have he3' : e3 ∈ O' := hle ⟨0, 0, 0, 1, by simp [mkO]⟩
  obtain ⟨t0, ht0⟩ := (hint_all (x * e0) (O'.mul_mem hxO' he0')).1
  obtain ⟨t1, ht1⟩ := (hint_all (x * e1) (O'.mul_mem hxO' he1')).1
  obtain ⟨t2, ht2⟩ := (hint_all (x * e2) (O'.mul_mem hxO' he2')).1
  obtain ⟨t3, ht3⟩ := (hint_all (x * e3) (O'.mul_mem hxO' he3')).1
  obtain ⟨nx, hnx⟩ := (hint_all x hxO').2
  -- Compute 13 * x in terms of e0, e1, e2, e3 using 13 * G⁻¹
  let c0 : ℤ := 5 * t0 + 3 * t1 + t2 - 4 * t3
  let c1 : ℤ := 3 * t0 - 6 * t1 - 2 * t2 + 8 * t3
  let c2 : ℤ := t0 - 2 * t1 - 2 * t2 + 7 * t3
  let c3 : ℤ := -4 * t0 + 8 * t1 + 7 * t2 - 28 * t3
  have h13x : (13 : ℚ) • x = mkO c0 c1 c2 c3 := by
    have ht0' : (t0 : ℚ) = 2 * x.re := by
      rw [← ht0]; simp [trd, e0]
    have ht1' : (t1 : ℚ) = x.re - 7 * x.imI := by
      rw [← ht1]; simp [trd, e1]; ring
    have ht2' : (t2 : ℚ) = -13 * x.imJ - 91 * x.imK := by
      rw [← ht2]; simp [trd, e2]; ring
    have ht3' : (t3 : ℚ) = -2 * x.imI - 26 * x.imK := by
      rw [← ht3]; simp [trd, e3]; ring
    rw [mkO_coords]
    ext <;> simp only [c0, c1, c2, c3, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul] <;>
      push_cast <;> rw [ht0', ht1', ht2', ht3'] <;> ring
  have hQ169 : 169 ∣ c0 ^ 2 + c0 * c1 + 2 * c1 ^ 2 + c1 * c3 + 26 * c2 ^ 2 + 13 * c2 * c3 + 2 * c3 ^ 2 := by
    have hn13 : nrd ((13 : ℚ) • x) = 169 * nrd x := by
      unfold nrd
      simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]
      ring
    rw [h13x, nrd_mkO, hnx] at hn13
    have hZ : (c0 ^ 2 + c0 * c1 + 2 * c1 ^ 2 + c1 * c3 + 26 * c2 ^ 2 + 13 * c2 * c3 + 2 * c3 ^ 2 : ℤ) =
        169 * nx := by exact_mod_cast hn13
    exact ⟨nx, hZ⟩
  have h28 : 169 ∣ 7 * (2 * c0 + c1) ^ 2 + (7 * c1 + 2 * c3) ^ 2 +
      13 * (2 * c3 + 7 * c2) ^ 2 + 91 * c2 ^ 2 := by
    rw [← quad_sum_sq]
    exact dvd_mul_of_dvd_right hQ169 28
  have hmod13_1 : 13 ∣ 7 * (2 * c0 + c1) ^ 2 + (7 * c1 + 2 * c3) ^ 2 := by
    obtain ⟨k, hk⟩ := h28
    exact ⟨13 * k - (2 * c3 + 7 * c2) ^ 2 - 7 * c2 ^ 2, by linarith⟩
  obtain ⟨hdX, hdY⟩ := dvd13_of_seven_sq_add_sq hmod13_1
  obtain ⟨u, hu⟩ := hdX
  obtain ⟨v, hv⟩ := hdY
  have hmod13_2 : 13 ∣ 7 * c2 ^ 2 + (2 * c3 + 7 * c2) ^ 2 := by
    obtain ⟨k, hk⟩ := h28
    rw [hu, hv] at hk
    exact ⟨k - 7 * u ^ 2 - v ^ 2, by linarith⟩
  obtain ⟨hdC2, hdW⟩ := dvd13_of_seven_sq_add_sq hmod13_2
  obtain ⟨q2, hq2⟩ := hdC2
  have hdC3 : 13 ∣ c3 := by
    obtain ⟨w, hw⟩ := hdW
    have h2c3 : 13 ∣ 2 * c3 := ⟨w - 7 * q2, by linarith⟩
    omega
  obtain ⟨q3, hq3⟩ := hdC3
  have hdC1 : 13 ∣ c1 := by
    have h7c1 : 13 ∣ 7 * c1 := ⟨v - 2 * q3, by linarith⟩
    omega
  obtain ⟨q1, hq1⟩ := hdC1
  have hdC0 : 13 ∣ c0 := by
    have h2c0 : 13 ∣ 2 * c0 := ⟨u - q1, by linarith⟩
    omega
  obtain ⟨q0, hq0⟩ := hdC0
  refine ⟨q0, q1, q2, q3, ?_⟩
  have hx13 : (13 : ℚ) • x = (13 : ℚ) • mkO q0 q1 q2 q3 := by
    rw [h13x, hq0, hq1, hq2, hq3, mkO_coords, mkO_coords]
    ext <;> simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul] <;> push_cast <;> ring
  have h13ne : (13 : ℚ) ≠ 0 := by norm_num
  exact smul_right_injective B h13ne hx13

/-! ### Section 4: Every unit of `maxOrder` is `±1` -/

private lemma maxOrder_unit_eq_pm_one (u : maxOrderˣ) :
    (u : maxOrder) = 1 ∨ (u : maxOrder) = -1 := by
  obtain ⟨c0, c1, c2, c3, hu⟩ := (u : maxOrder).2
  obtain ⟨d0, d1, d2, d3, hinv⟩ := ((u⁻¹ : maxOrderˣ) : maxOrder).2
  have hprod : ((u : maxOrder) : B) * (((u⁻¹ : maxOrderˣ) : maxOrder) : B) = 1 := by
    have h1 : (u : maxOrder) * ((u⁻¹ : maxOrderˣ) : maxOrder) = 1 := u.mul_inv
    exact congrArg Subtype.val h1
  have hnorm1 : nrd (mkO c0 c1 c2 c3) * nrd (mkO d0 d1 d2 d3) = 1 := by
    rw [← nrd_mul, ← hu, ← hinv, hprod]
    simp [nrd]
  rw [nrd_mkO, nrd_mkO] at hnorm1
  set Q1 : ℤ := c0 ^ 2 + c0 * c1 + 2 * c1 ^ 2 + c1 * c3 + 26 * c2 ^ 2 + 13 * c2 * c3 + 2 * c3 ^ 2
  set Q2 : ℤ := d0 ^ 2 + d0 * d1 + 2 * d1 ^ 2 + d1 * d3 + 26 * d2 ^ 2 + 13 * d2 * d3 + 2 * d3 ^ 2
  have hQprod : Q1 * Q2 = 1 := by exact_mod_cast hnorm1
  have hQ1_nonneg : 0 ≤ Q1 := by
    have h := quad_sum_sq c0 c1 c2 c3
    nlinarith [sq_nonneg (2 * c0 + c1), sq_nonneg (7 * c1 + 2 * c3),
      sq_nonneg (2 * c3 + 7 * c2), sq_nonneg c2]
  have hQ1_eq : Q1 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hQprod with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · omega
  have h28 : 7 * (2 * c0 + c1) ^ 2 + (7 * c1 + 2 * c3) ^ 2 +
      13 * (2 * c3 + 7 * c2) ^ 2 + 91 * c2 ^ 2 = 28 := by
    have hq := quad_sum_sq c0 c1 c2 c3
    linarith
  have hc2 : c2 = 0 := by nlinarith [sq_nonneg (2 * c0 + c1), sq_nonneg (7 * c1 + 2 * c3), sq_nonneg (2 * c3 + 7 * c2)]
  subst hc2
  have hc3 : c3 = 0 := by nlinarith [sq_nonneg (2 * c0 + c1), sq_nonneg (7 * c1 + 2 * c3)]
  subst hc3
  have hc1 : c1 = 0 := by nlinarith [sq_nonneg (2 * c0 + c1)]
  subst hc1
  have hc0 : c0 = 1 ∨ c0 = -1 := by
    have hsq : c0 ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  rcases hc0 with rfl | rfl
  · left
    apply Subtype.ext
    rw [hu, mkO_coords]
    ext <;> simp
  · right
    apply Subtype.ext
    rw [hu, mkO_coords]
    ext <;> simp

/-! ### Section 5: Infinitely many split primes and explicit `SplitReduction` -/

private lemma exists_split_prime (N : ℕ) :
    ∃ (p : ℕ), p.Prime ∧ N < p ∧ 14 < p ∧ ∃ s : ZMod p, s ^ 2 = -7 := by
  let K : ℕ := 2 * 13 * (N + 14).factorial
  let M : ℕ := 7 * K ^ 2 + 1
  have hM1 : 1 < M := by
    have hKpos : 0 < K := by positivity [Nat.factorial_pos (N + 14)]
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    dsimp only [M]
    omega
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hM1)
  have hp_gt : N + 14 < p := by
    by_contra hle
    push Not at hle
    have hp_dvd_K : p ∣ K := dvd_mul_of_dvd_right (Nat.dvd_factorial hp_prime.pos hle) (2 * 13)
    have hp_dvd_term : p ∣ 7 * K ^ 2 := dvd_mul_of_dvd_right (dvd_pow hp_dvd_K (by norm_num)) 7
    have hp_dvd_one : p ∣ 1 := (Nat.dvd_add_right hp_dvd_term).mp hp_dvd
    exact hp_prime.not_dvd_one hp_dvd_one
  refine ⟨p, hp_prime, by omega, by omega, (7 * K : ZMod p), ?_⟩
  have hM0 : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hp_dvd
  have h1 : (7 : ZMod p) * (K : ZMod p) ^ 2 + 1 = 0 := by
    change ((7 * K ^ 2 + 1 : ℕ) : ZMod p) = 0 at hM0
    push_cast at hM0
    exact hM0
  linear_combination 7 * h1

private def quatToMat {p : ℕ} (s a0 a1 a2 a3 : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  ![![a0 + a1 * s, -13 * (a2 + a3 * s)],
    ![a2 - a3 * s, a0 - a1 * s]]

private lemma quatToMat_mul {p : ℕ} {s : ZMod p} (hs : s ^ 2 = -7)
    (a0 a1 a2 a3 b0 b1 b2 b3 : ZMod p) :
    quatToMat s
        (a0 * b0 - 7 * a1 * b1 - 13 * a2 * b2 - 91 * a3 * b3)
        (a0 * b1 + a1 * b0 + 13 * a2 * b3 - 13 * a3 * b2)
        (a0 * b2 - 7 * a1 * b3 + a2 * b0 + 7 * a3 * b1)
        (a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0) =
      quatToMat s a0 a1 a2 a3 * quatToMat s b0 b1 b2 b3 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [quatToMat]
  · linear_combination (-a1 * b1 - 13 * a3 * b3) * hs
  · linear_combination (13 * a1 * b3 - 13 * a3 * b1) * hs
  · linear_combination (-a1 * b3 + a3 * b1) * hs
  · linear_combination (-a1 * b1 - 13 * a3 * b3) * hs

private noncomputable def splitMat {p : ℕ} (s : ZMod p) (c0 c1 c2 c3 : ℤ) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  let i2 : ZMod p := (2 : ZMod p)⁻¹
  let i7 : ZMod p := (7 : ZMod p)⁻¹
  quatToMat s
    ((c0 : ZMod p) + (c1 : ZMod p) * i2)
    ((c1 : ZMod p) * i2 + (c3 : ZMod p) * i7)
    ((c2 : ZMod p) * i2)
    ((c2 : ZMod p) * i2 + (c3 : ZMod p) * i7)

private lemma splitMat_one {p : ℕ} (s : ZMod p) : splitMat s 1 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitMat, quatToMat]

private lemma splitMat_add {p : ℕ} (s : ZMod p) (c0 c1 c2 c3 d0 d1 d2 d3 : ℤ) :
    splitMat s (c0 + d0) (c1 + d1) (c2 + d2) (c3 + d3) =
      splitMat s c0 c1 c2 c3 + splitMat s d0 d1 d2 d3 := by
  ext i j
  rw [Matrix.add_apply]
  fin_cases i <;> fin_cases j <;> simp [splitMat, quatToMat] <;> ring

private lemma zmod_ne_zero_of_lt {p k : ℕ} (hk0 : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h
  have := Nat.le_of_dvd hk0 hd
  omega

private lemma splitMat_mul {p : ℕ} [Fact p.Prime] (hp : 14 < p) {s : ZMod p} (hs : s ^ 2 = -7)
    (c0 c1 c2 c3 d0 d1 d2 d3 : ℤ) :
    splitMat s
        (c0 * d0 - 2 * c1 * d1 + 2 * c1 * d2 - 2 * c2 * d1 - 26 * c2 * d2 - 8 * c2 * d3 - c3 * d1 - 5 * c3 * d2 - 2 * c3 * d3)
        (c0 * d1 + c1 * d0 + c1 * d1 - 4 * c1 * d2 - c1 * d3 + 4 * c2 * d1 + 3 * c2 * d3 + c3 * d1 - 3 * c3 * d2)
        (c0 * d2 - 3 * c1 * d2 - c1 * d3 + c2 * d0 + 4 * c2 * d1 + c2 * d3 + c3 * d1 - c3 * d2)
        (c0 * d3 + 14 * c1 * d2 + 4 * c1 * d3 - 14 * c2 * d1 - 4 * c2 * d3 + c3 * d0 - 3 * c3 * d1 + 4 * c3 * d2) =
      splitMat s c0 c1 c2 c3 * splitMat s d0 d1 d2 d3 := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 2) (by omega) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 7) (by omega) (by omega)
  unfold splitMat
  rw [← quatToMat_mul hs]
  have heq : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : ZMod p),
      a0 = b0 → a1 = b1 → a2 = b2 → a3 = b3 →
      quatToMat s a0 a1 a2 a3 = quatToMat s b0 b1 b2 b3 := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
  apply heq <;> · push_cast; field_simp [h2, h7]; ring

private lemma splitMat_eq_zero_iff {p : ℕ} [Fact p.Prime] (hp : 14 < p) {s : ZMod p}
    (hs : s ^ 2 = -7) (c0 c1 c2 c3 : ℤ) :
    splitMat s c0 c1 c2 c3 = 0 ↔
      (p : ℤ) ∣ c0 ∧ (p : ℤ) ∣ c1 ∧ (p : ℤ) ∣ c2 ∧ (p : ℤ) ∣ c3 := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 2) (by omega) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 7) (by omega) (by omega)
  have h13 : (13 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 13) (by omega) (by omega)
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hs
    exact h7 (by linear_combination hs)
  constructor
  · intro h
    have h00 := congrArg (fun M => M 0 0) h
    have h01 := congrArg (fun M => M 0 1) h
    have h10 := congrArg (fun M => M 1 0) h
    have h11 := congrArg (fun M => M 1 1) h
    simp only [splitMat, quatToMat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.zero_apply] at h00 h01 h10 h11
    set a0 : ZMod p := (c0 : ZMod p) + (c1 : ZMod p) * (2 : ZMod p)⁻¹
    set a1 : ZMod p := (c1 : ZMod p) * (2 : ZMod p)⁻¹ + (c3 : ZMod p) * (7 : ZMod p)⁻¹
    set a2 : ZMod p := (c2 : ZMod p) * (2 : ZMod p)⁻¹
    set a3 : ZMod p := (c2 : ZMod p) * (2 : ZMod p)⁻¹ + (c3 : ZMod p) * (7 : ZMod p)⁻¹
    have ha0 : a0 = 0 := by
      have : (2 : ZMod p) * a0 = 0 := by linear_combination h00 + h11
      exact (mul_eq_zero.mp this).resolve_left h2
    have ha1 : a1 = 0 := by
      have : (2 : ZMod p) * s * a1 = 0 := by linear_combination h00 - h11
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hs0)
    have hsum23 : a2 + a3 * s = 0 := by
      have : (13 : ZMod p) * (a2 + a3 * s) = 0 := by linear_combination -h01
      exact (mul_eq_zero.mp this).resolve_left h13
    have ha2 : a2 = 0 := by
      have : (2 : ZMod p) * a2 = 0 := by linear_combination hsum23 + h10
      exact (mul_eq_zero.mp this).resolve_left h2
    have ha3 : a3 = 0 := by
      have : (2 : ZMod p) * s * a3 = 0 := by linear_combination hsum23 - h10
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hs0)
    have hc2 : (c2 : ZMod p) = 0 := by
      have : (c2 : ZMod p) = 2 * a2 := by dsimp only [a2]; field_simp [h2]
      rw [this, ha2, mul_zero]
    have hc3 : (c3 : ZMod p) = 0 := by
      have : (c3 : ZMod p) = 7 * (a3 - a2) := by dsimp only [a2, a3]; field_simp [h7]; ring
      rw [this, ha3, ha2, sub_self, mul_zero]
    have hc1 : (c1 : ZMod p) = 0 := by
      have : (c1 : ZMod p) = 2 * (a1 - (c3 : ZMod p) * (7 : ZMod p)⁻¹) := by
        dsimp only [a1]; field_simp [h2]; ring
      rw [this, ha1, hc3]; ring
    have hc0 : (c0 : ZMod p) = 0 := by
      have : (c0 : ZMod p) = a0 - (c1 : ZMod p) * (2 : ZMod p)⁻¹ := by dsimp only [a0]; ring
      rw [this, ha0, hc1]; ring
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd c0 p).mp hc0,
      (ZMod.intCast_zmod_eq_zero_iff_dvd c1 p).mp hc1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd c2 p).mp hc2,
      (ZMod.intCast_zmod_eq_zero_iff_dvd c3 p).mp hc3⟩
  · rintro ⟨h0, h1, h2d, h3⟩
    have hc0 : (c0 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c0 p).mpr h0
    have hc1 : (c1 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c1 p).mpr h1
    have hc2 : (c2 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c2 p).mpr h2d
    have hc3 : (c3 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c3 p).mpr h3
    ext i j
    fin_cases i <;> fin_cases j <;> simp [splitMat, quatToMat, hc0, hc1, hc2, hc3]

private lemma splitMat_surjective {p : ℕ} [Fact p.Prime] (hp : 14 < p) {s : ZMod p}
    (hs : s ^ 2 = -7) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∃ c0 c1 c2 c3 : ℤ, splitMat s c0 c1 c2 c3 = M := by
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 2) (by omega) (by omega)
  have h7 : (7 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 7) (by omega) (by omega)
  have h13 : (13 : ZMod p) ≠ 0 := by simpa using zmod_ne_zero_of_lt (p := p) (k := 13) (by omega) (by omega)
  have h26 : (26 : ZMod p) ≠ 0 := by
    rw [show (26 : ZMod p) = 2 * 13 by norm_num]
    exact mul_ne_zero h2 h13
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hs
    exact h7 (by linear_combination hs)
  let a0 : ZMod p := (M 0 0 + M 1 1) * (2 : ZMod p)⁻¹
  let a1 : ZMod p := (M 0 0 - M 1 1) * (2 : ZMod p)⁻¹ * s⁻¹
  let a2 : ZMod p := (M 1 0 - M 0 1 * (13 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹
  let a3 : ZMod p := (-M 1 0 - M 0 1 * (13 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹ * s⁻¹
  let z2 : ZMod p := 2 * a2
  let z3 : ZMod p := 7 * (a3 - a2)
  let z1 : ZMod p := 2 * (a1 - (a3 - a2))
  let z0 : ZMod p := a0 - (a1 - (a3 - a2))
  refine ⟨(z0.val : ℤ), (z1.val : ℤ), (z2.val : ℤ), (z3.val : ℤ), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMat, quatToMat] <;>
    · dsimp only [z0, z1, z2, z3, a0, a1, a2, a3]
      field_simp [h2, h7, h13, h26, hs0]
      ring

private noncomputable def coordsO (x : maxOrder) : ℤ × ℤ × ℤ × ℤ :=
  let h := x.2
  let c0 := Classical.choose h
  let h1 := Classical.choose_spec h
  let c1 := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let c2 := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let c3 := Classical.choose h3
  (c0, c1, c2, c3)

private lemma mkO_coordsO (x : maxOrder) :
    mkO (coordsO x).1 (coordsO x).2.1 (coordsO x).2.2.1 (coordsO x).2.2.2 = x.1 := by
  dsimp only [coordsO]
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec x.2)))).symm

private lemma coordsO_eq_of_mkO {x : maxOrder} {c0 c1 c2 c3 : ℤ} (h : x.1 = mkO c0 c1 c2 c3) :
    coordsO x = (c0, c1, c2, c3) := by
  have heq : mkO (coordsO x).1 (coordsO x).2.1 (coordsO x).2.2.1 (coordsO x).2.2.2 =
      mkO c0 c1 c2 c3 := (mkO_coordsO x).trans h
  obtain ⟨h0, h1, h2, h3⟩ := mkO_inj heq
  exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

private noncomputable def splitHom {p : ℕ} [Fact p.Prime] (hp : 14 < p) {s : ZMod p}
    (hs : s ^ 2 = -7) : maxOrder →+* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun x := splitMat s (coordsO x).1 (coordsO x).2.1 (coordsO x).2.2.1 (coordsO x).2.2.2
  map_one' := by
    have h1 : coordsO (1 : maxOrder) = (1, 0, 0, 0) :=
      coordsO_eq_of_mkO (by rw [mkO_coords]; ext <;> simp)
    rw [h1]
    exact splitMat_one s
  map_mul' x y := by
    obtain ⟨c0, c1, c2, c3, hx⟩ := x.2
    obtain ⟨d0, d1, d2, d3, hy⟩ := y.2
    have hcx : coordsO x = (c0, c1, c2, c3) := coordsO_eq_of_mkO hx
    have hcy : coordsO y = (d0, d1, d2, d3) := coordsO_eq_of_mkO hy
    have hcxy : coordsO (x * y) =
        (c0 * d0 - 2 * c1 * d1 + 2 * c1 * d2 - 2 * c2 * d1 - 26 * c2 * d2 - 8 * c2 * d3 - c3 * d1 - 5 * c3 * d2 - 2 * c3 * d3,
         c0 * d1 + c1 * d0 + c1 * d1 - 4 * c1 * d2 - c1 * d3 + 4 * c2 * d1 + 3 * c2 * d3 + c3 * d1 - 3 * c3 * d2,
         c0 * d2 - 3 * c1 * d2 - c1 * d3 + c2 * d0 + 4 * c2 * d1 + c2 * d3 + c3 * d1 - c3 * d2,
         c0 * d3 + 14 * c1 * d2 + 4 * c1 * d3 - 14 * c2 * d1 - 4 * c2 * d3 + c3 * d0 - 3 * c3 * d1 + 4 * c3 * d2) := by
      refine coordsO_eq_of_mkO ?_
      show x.1 * y.1 = _
      rw [hx, hy, mkO_mul]
    rw [hcx, hcy, hcxy]
    exact splitMat_mul hp hs c0 c1 c2 c3 d0 d1 d2 d3
  map_zero' := by
    have h0 : coordsO (0 : maxOrder) = (0, 0, 0, 0) :=
      coordsO_eq_of_mkO (by rw [mkO_coords]; ext <;> simp)
    rw [h0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [splitMat, quatToMat]
  map_add' x y := by
    obtain ⟨c0, c1, c2, c3, hx⟩ := x.2
    obtain ⟨d0, d1, d2, d3, hy⟩ := y.2
    have hcx : coordsO x = (c0, c1, c2, c3) := coordsO_eq_of_mkO hx
    have hcy : coordsO y = (d0, d1, d2, d3) := coordsO_eq_of_mkO hy
    have hca : coordsO (x + y) = (c0 + d0, c1 + d1, c2 + d2, c3 + d3) := by
      refine coordsO_eq_of_mkO ?_
      show x.1 + y.1 = _
      rw [hx, hy, mkO_add]
    rw [hcx, hcy, hca]
    exact splitMat_add s c0 c1 c2 c3 d0 d1 d2 d3

private lemma splitHom_isSplitReduction {p : ℕ} [Fact p.Prime] (hp : 14 < p) {s : ZMod p}
    (hs : s ^ 2 = -7) : SplitReduction maxOrder p 2 (splitHom hp hs) := by
  constructor
  · intro M
    obtain ⟨c0, c1, c2, c3, hM⟩ := splitMat_surjective hp hs M
    let x : maxOrder := ⟨mkO c0 c1 c2 c3, ⟨c0, c1, c2, c3, rfl⟩⟩
    refine ⟨x, ?_⟩
    have hcx : coordsO x = (c0, c1, c2, c3) := coordsO_eq_of_mkO rfl
    change splitMat s (coordsO x).1 (coordsO x).2.1 (coordsO x).2.2.1 (coordsO x).2.2.2 = M
    rw [hcx, hM]
  · intro x
    obtain ⟨c0, c1, c2, c3, hx⟩ := x.2
    have hcx : coordsO x = (c0, c1, c2, c3) := coordsO_eq_of_mkO hx
    change splitMat s (coordsO x).1 (coordsO x).2.1 (coordsO x).2.2.1 (coordsO x).2.2.2 = 0 ↔ _
    rw [hcx, splitMat_eq_zero_iff hp hs]
    constructor
    · rintro ⟨⟨q0, rfl⟩, ⟨q1, rfl⟩, ⟨q2, rfl⟩, ⟨q3, rfl⟩⟩
      let y : maxOrder := ⟨mkO q0 q1 q2 q3, ⟨q0, q1, q2, q3, rfl⟩⟩
      refine ⟨y, ?_⟩
      apply Subtype.ext
      show x.1 = ((p : maxOrder) : B) * y.1
      rw [hx]
      have hpB : ((p : maxOrder) : B) = (p : B) := map_natCast maxOrder.val p
      rw [hpB]
      dsimp only [y]
      rw [mkO_coords, mkO_coords]
      ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
        QuaternionAlgebra.re_natCast, QuaternionAlgebra.imI_natCast,
        QuaternionAlgebra.imJ_natCast, QuaternionAlgebra.imK_natCast] <;>
        push_cast <;> ring
    · rintro ⟨y, hxy⟩
      obtain ⟨q0, q1, q2, q3, hy⟩ := y.2
      have hval : x.1 = mkO ((p : ℤ) * q0) ((p : ℤ) * q1) ((p : ℤ) * q2) ((p : ℤ) * q3) := by
        have h1 : x.1 = ((p : maxOrder) : B) * y.1 := congrArg Subtype.val hxy
        have hpB : ((p : maxOrder) : B) = (p : B) := map_natCast maxOrder.val p
        rw [h1, hpB, hy, mkO_coords, mkO_coords]
        ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
          QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
          QuaternionAlgebra.re_natCast, QuaternionAlgebra.imI_natCast,
          QuaternionAlgebra.imJ_natCast, QuaternionAlgebra.imK_natCast] <;>
          push_cast <;> ring
      rw [hx] at hval
      obtain ⟨h0, h1, h2, h3⟩ := mkO_inj hval
      exact ⟨⟨q0, h0⟩, ⟨q1, h1⟩, ⟨q2, h2⟩, ⟨q3, h3⟩⟩

/-! ### Section 6: Disproof of `OMA.S_mo_398284.main` -/

private lemma disproof_main : ¬ (type_of% @OMA.S_mo_398284.main) := by
  intro hmain
  have : FiniteDimensional ℚ B := finiteDimensional_B
  have : IsSimpleRing B := isSimpleRing_B
  obtain ⟨N, hN⟩ := hmain 2 le_rfl B central_B finrank_B maxOrder maxOrder_isMax
  obtain ⟨p, hp_prime, hp_gtN, hp14, s, hs⟩ := exists_split_prime N
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨u, i, j, hji, hne⟩ := hN p hp_prime hp_gtN (splitHom hp14 hs)
    (splitHom_isSplitReduction hp14 hs)
  have hij_ne : i ≠ j := ne_of_gt hji
  rcases maxOrder_unit_eq_pm_one u with hu1 | hum1
  · rw [hu1, map_one, Matrix.one_apply_ne hij_ne] at hne
    exact hne rfl
  · rw [hum1, map_neg, map_one, Matrix.neg_apply, Matrix.one_apply_ne hij_ne, neg_zero] at hne
    exact hne rfl

end OMA_mo_398284

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398284.main) :=
  OMA_mo_398284.disproof_main

