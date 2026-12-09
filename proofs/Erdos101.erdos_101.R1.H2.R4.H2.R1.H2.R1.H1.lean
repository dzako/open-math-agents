import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1

/-! A resultant bound for the real zeros of a real irreducible bivariate polynomial
that becomes reducible over `ℂ`. -/

-- Credit: @flash631

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

namespace BezoutReal

private noncomputable abbrev iRC : MvPolynomial (Fin 2) ℝ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ)

private noncomputable abbrev conjP : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (starRingEnd ℂ)

private noncomputable def reP (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).re

private noncomputable def imP (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℝ :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).im

private lemma coeff_reP (P : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    (reP P).coeff m = (P.coeff m).re := by
  simp only [reP, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact (h hm).elim
  · have hsum : ∑ b ∈ P.support, (if b = m then (P.coeff b).re else 0) = 0 :=
      Finset.sum_eq_zero fun b hb => by
        have hbm : b ≠ m := fun h => hm (h ▸ hb)
        simp [hbm]
    rw [hsum]
    have h0 : P.coeff m = 0 := not_not.mp (MvPolynomial.mem_support_iff.not.mp hm)
    simp [h0]

private lemma coeff_imP (P : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    (imP P).coeff m = (P.coeff m).im := by
  simp only [imP, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact (h hm).elim
  · have hsum : ∑ b ∈ P.support, (if b = m then (P.coeff b).im else 0) = 0 :=
      Finset.sum_eq_zero fun b hb => by
        have hbm : b ≠ m := fun h => hm (h ▸ hb)
        simp [hbm]
    rw [hsum]
    have h0 : P.coeff m = 0 := not_not.mp (MvPolynomial.mem_support_iff.not.mp hm)
    simp [h0]

private lemma totalDegree_reP_le (P : MvPolynomial (Fin 2) ℂ) :
    (reP P).totalDegree ≤ P.totalDegree := by
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  by_cases h0 : (P.coeff m).re = 0
  · simp [h0]
  · rw [MvPolynomial.totalDegree_monomial m h0]
    exact MvPolynomial.le_totalDegree hm

private lemma totalDegree_imP_le (P : MvPolynomial (Fin 2) ℂ) :
    (imP P).totalDegree ≤ P.totalDegree := by
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  by_cases h0 : (P.coeff m).im = 0
  · simp [h0]
  · rw [MvPolynomial.totalDegree_monomial m h0]
    exact MvPolynomial.le_totalDegree hm

private lemma conjP_C (z : ℂ) : conjP (C z) = C (starRingEnd ℂ z) :=
  MvPolynomial.map_C _ _

private lemma conjP_conjP (P : MvPolynomial (Fin 2) ℂ) : conjP (conjP P) = P := by
  ext m
  simp [conjP, MvPolynomial.coeff_map]

private lemma conjP_iRC (P : MvPolynomial (Fin 2) ℝ) : conjP (iRC P) = iRC P := by
  ext m
  rw [conjP, iRC, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  change starRingEnd ℂ ((P.coeff m : ℝ) : ℂ) = ((P.coeff m : ℝ) : ℂ)
  apply Complex.ext <;> simp

private lemma eq_iRC_reP_add_I_mul_imP (P : MvPolynomial (Fin 2) ℂ) :
    P = iRC (reP P) + C Complex.I * iRC (imP P) := by
  ext m
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, iRC, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, coeff_reP, coeff_imP]
  change P.coeff m = ((P.coeff m).re : ℂ) + Complex.I * ((P.coeff m).im : ℂ)
  apply Complex.ext <;> simp

private lemma conjP_eq_iRC_reP_sub_I_mul_imP (P : MvPolynomial (Fin 2) ℂ) :
    conjP P = iRC (reP P) - C Complex.I * iRC (imP P) := by
  ext m
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, conjP, iRC, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, MvPolynomial.coeff_map, coeff_reP, coeff_imP]
  change starRingEnd ℂ (P.coeff m) = ((P.coeff m).re : ℂ) - Complex.I * ((P.coeff m).im : ℂ)
  apply Complex.ext <;> simp

private lemma mul_conjP (P : MvPolynomial (Fin 2) ℂ) :
    P * conjP P = iRC (reP P ^ 2 + imP P ^ 2) := by
  conv_lhs =>
    congr
    · rw [eq_iRC_reP_add_I_mul_imP P]
    · rw [conjP_eq_iRC_reP_sub_I_mul_imP P]
  have hI2 : (C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  simp only [map_add, map_pow]
  linear_combination -(iRC (imP P) ^ 2) * hI2

private lemma reP_iRC (R : MvPolynomial (Fin 2) ℝ) : reP (iRC R) = R := by
  ext m
  rw [coeff_reP, iRC, MvPolynomial.coeff_map]
  change ((R.coeff m : ℝ) : ℂ).re = R.coeff m
  exact Complex.ofReal_re _

private lemma reP_iRC_mul (R : MvPolynomial (Fin 2) ℝ) (Q : MvPolynomial (Fin 2) ℂ) :
    reP (iRC R * Q) = R * reP Q := by
  ext m
  rw [coeff_reP, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [iRC, MvPolynomial.coeff_map, coeff_reP]
  change (((R.coeff x.1 : ℝ) : ℂ) * Q.coeff x.2).re = R.coeff x.1 * (Q.coeff x.2).re
  exact Complex.re_ofReal_mul _ _

private lemma dvd_of_iRC_dvd {R G : MvPolynomial (Fin 2) ℝ} (h : iRC R ∣ iRC G) : R ∣ G := by
  rcases h with ⟨Q, hQ⟩
  refine ⟨reP Q, ?_⟩
  rw [← reP_iRC G, hQ, reP_iRC_mul]

private lemma totalDegree_iRC (P : MvPolynomial (Fin 2) ℝ) :
    (iRC P).totalDegree = P.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective P (algebraMap ℝ ℂ).injective]

private lemma totalDegree_conjP (P : MvPolynomial (Fin 2) ℂ) :
    (conjP P).totalDegree = P.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective P (starRingEnd ℂ).injective]

private lemma isUnit_of_iRC_isUnit {D : MvPolynomial (Fin 2) ℝ} (h : IsUnit (iRC D)) :
    IsUnit D := by
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at h ⊢
  rcases h with ⟨c, hc, hDc⟩
  refine ⟨D.coeff 0, ?_, ?_⟩
  · rw [isUnit_iff_ne_zero] at hc ⊢
    intro h0
    apply hc
    have h1 : (iRC D).coeff 0 = c := by rw [hDc, MvPolynomial.coeff_C]; simp
    rw [← h1, iRC, MvPolynomial.coeff_map, h0, map_zero]
  · ext m
    have h1 : (iRC D).coeff m = (C c : MvPolynomial (Fin 2) ℂ).coeff m := by rw [hDc]
    by_cases hm : m = 0
    · subst hm; simp [MvPolynomial.coeff_C]
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)] at h1 ⊢
      rw [iRC, MvPolynomial.coeff_map] at h1
      exact (algebraMap ℝ ℂ).injective (by simpa using h1)

private lemma conjP_irreducible {F : MvPolynomial (Fin 2) ℂ} (hF : Irreducible F) :
    Irreducible (conjP F) := by
  refine ⟨fun hu => hF.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map conjP
    rwa [conjP_conjP] at this
  · have h1 : F = conjP a * conjP b := by
      have := congrArg conjP hab
      rwa [conjP_conjP, map_mul] at this
    rcases hF.isUnit_or_isUnit h1 with ha | hb
    · left; simpa [conjP_conjP] using ha.map conjP
    · right; simpa [conjP_conjP] using hb.map conjP

private lemma real_decomposition {G : MvPolynomial (Fin 2) ℝ}
    (hGir : Irreducible G) (hCred : ¬ Irreducible (iRC G)) :
    ∃ (A B : MvPolynomial (Fin 2) ℝ) (c : ℝ) (m : ℕ),
      c ≠ 0 ∧ G = (A ^ 2 + B ^ 2) * C c ∧
      2 * m = G.totalDegree ∧ A.totalDegree ≤ m ∧ B.totalDegree ≤ m ∧
      A ≠ 0 ∧ B ≠ 0 ∧ (∀ D : MvPolynomial (Fin 2) ℝ, D ∣ A → D ∣ B → IsUnit D) := by
  have hiG0 : iRC G ≠ 0 := fun h =>
    hGir.ne_zero (MvPolynomial.map_injective (algebraMap ℝ ℂ)
      (algebraMap ℝ ℂ).injective (by simpa using h))
  have hiG_nu : ¬ IsUnit (iRC G) := fun hu => hGir.not_isUnit (isUnit_of_iRC_isUnit hu)
  obtain ⟨F, hFir, hFdvd⟩ := WfDvdMonoid.exists_irreducible_factor hiG_nu hiG0
  have hnot_assoc : ¬ Associated F (conjP F) := by
    rintro ⟨u, hu⟩
    rcases (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp u.isUnit with ⟨c, _hc, huc⟩
    have hFconj : conjP F = C c * F := by rw [← hu, huc, mul_comm]
    have hcc : starRingEnd ℂ c * c = 1 := by
      have h1 := congrArg conjP hFconj
      rw [conjP_conjP, map_mul, conjP_C, hFconj, ← mul_assoc, ← map_mul] at h1
      have h2 : C (starRingEnd ℂ c * c - 1) * F = 0 := by
        rw [map_sub, map_one, sub_mul, one_mul, sub_eq_zero]
        exact h1.symm
      have h3 : (C (starRingEnd ℂ c * c - 1) : MvPolynomial (Fin 2) ℂ) = 0 :=
        (mul_eq_zero.mp h2).resolve_right hFir.ne_zero
      rw [MvPolynomial.C_eq_zero, sub_eq_zero] at h3
      exact h3
    let w : ℂ := if c = -1 then Complex.I else c + 1
    have hw0 : w ≠ 0 := by
      dsimp only [w]
      split_ifs with hcm
      · exact Complex.I_ne_zero
      · intro h0; apply hcm; linear_combination h0
    have hws : starRingEnd ℂ w * c = w := by
      dsimp only [w]
      split_ifs with hcm
      · rw [hcm]; apply Complex.ext <;> simp
      · rw [map_add, map_one, add_mul, one_mul, hcc, add_comm]
    let F₁ : MvPolynomial (Fin 2) ℂ := C w * F
    have hF₁_conj : conjP F₁ = F₁ := by
      dsimp only [F₁]
      rw [map_mul, conjP_C, hFconj, ← mul_assoc, ← map_mul, hws]
    have hF₁_real : iRC (reP F₁) = F₁ := by
      ext m
      have hm : starRingEnd ℂ (F₁.coeff m) = F₁.coeff m := by
        have := congrArg (MvPolynomial.coeff m) hF₁_conj
        simpa [conjP, MvPolynomial.coeff_map] using this
      have him : (F₁.coeff m).im = 0 := by
        have h2 := congrArg Complex.im hm
        simp only [Complex.conj_im] at h2
        linarith
      rw [iRC, MvPolynomial.coeff_map, coeff_reP]
      change ((F₁.coeff m).re : ℂ) = F₁.coeff m
      apply Complex.ext <;> simp [him]
    have hF₁_dvd : F₁ ∣ iRC G := by
      rcases hFdvd with ⟨H, hH⟩
      refine ⟨C w⁻¹ * H, ?_⟩
      rw [hH]
      calc F * H = C (w * w⁻¹) * (F * H) := by rw [mul_inv_cancel₀ hw0, map_one, one_mul]
        _ = (C w * F) * (C w⁻¹ * H) := by rw [map_mul]; ring
    have hR_dvd : reP F₁ ∣ G := dvd_of_iRC_dvd (by rwa [hF₁_real])
    rcases hR_dvd with ⟨Q, hG⟩
    rcases hGir.isUnit_or_isUnit hG with hRu | hQu
    · apply hFir.not_isUnit
      have hF₁_u : IsUnit F₁ := hF₁_real ▸ hRu.map iRC
      have hFeq : F = C w⁻¹ * F₁ := by
        dsimp only [F₁]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hw0, map_one, one_mul]
      rw [hFeq]
      exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hw0)).map C).mul hF₁_u
    · rcases hQu with ⟨uQ, huQ⟩
      have hCu : IsUnit (C w * iRC (uQ : MvPolynomial (Fin 2) ℝ)) :=
        ((isUnit_iff_ne_zero.mpr hw0).map C).mul (uQ.isUnit.map iRC)
      rcases hCu with ⟨u', hu'⟩
      have hassoc : Associated F (iRC G) := by
        refine ⟨u', ?_⟩
        rw [hu', hG, map_mul, hF₁_real, ← huQ]
        dsimp only [F₁]
        ring
      exact hCred (hassoc.irreducible hFir)
  have hFconj_ir : Irreducible (conjP F) := conjP_irreducible hFir
  have hFconj_prime : Prime (conjP F) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFconj_ir
  have hprod_dvd : F * conjP F ∣ iRC G := by
    rcases hFdvd with ⟨H, hH⟩
    have hFconj_dvd : conjP F ∣ F * H := by
      rw [← hH]
      refine ⟨conjP H, ?_⟩
      have := congrArg conjP hH
      rwa [conjP_iRC, map_mul] at this
    rcases hFconj_prime.dvd_or_dvd hFconj_dvd with hdF | hdH
    · exfalso
      exact hnot_assoc ((hFconj_ir.dvd_irreducible_iff_associated hFir).mp hdF).symm
    · rcases hdH with ⟨K, hK⟩
      refine ⟨K, ?_⟩
      rw [hH, hK, mul_assoc]
  let A : MvPolynomial (Fin 2) ℝ := reP F
  let B : MvPolynomial (Fin 2) ℝ := imP F
  have hsum_dvd : A ^ 2 + B ^ 2 ∣ G := dvd_of_iRC_dvd (by rwa [← mul_conjP F])
  rcases hsum_dvd with ⟨Q, hG⟩
  have hsum_nu : ¬ IsUnit (A ^ 2 + B ^ 2) := by
    intro hu
    have hFc_u : IsUnit (F * conjP F) := by
      rw [mul_conjP F]
      exact hu.map iRC
    exact hFir.not_isUnit (isUnit_of_mul_isUnit_left hFc_u)
  have hQu : IsUnit Q := (hGir.isUnit_or_isUnit hG).resolve_left hsum_nu
  rcases (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hQu with ⟨c, hc_u, hQc⟩
  have hc0 : c ≠ 0 := isUnit_iff_ne_zero.mp hc_u
  have hG_eq : G = (A ^ 2 + B ^ 2) * C c := by rw [hG, hQc]
  have hiG_eq : iRC G = F * conjP F * C (algebraMap ℝ ℂ c) := by
    rw [hG_eq, map_mul, MvPolynomial.map_C, ← mul_conjP F]
  have hFc_ne : F * conjP F ≠ 0 := mul_ne_zero hFir.ne_zero hFconj_ir.ne_zero
  have hCc_ne : (C (algebraMap ℝ ℂ c) : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]
    exact fun h => hc0 ((algebraMap ℝ ℂ).injective (by simpa using h))
  have h2m : 2 * F.totalDegree = G.totalDegree := by
    rw [← totalDegree_iRC G, hiG_eq,
      MvPolynomial.totalDegree_mul_of_isDomain hFc_ne hCc_ne,
      MvPolynomial.totalDegree_mul_of_isDomain hFir.ne_zero hFconj_ir.ne_zero,
      totalDegree_conjP F, MvPolynomial.totalDegree_C]
    omega
  have hA0 : A ≠ 0 := by
    intro h0
    apply hnot_assoc
    refine ⟨-1, ?_⟩
    conv_lhs =>
      arg 1
      rw [eq_iRC_reP_add_I_mul_imP F]
    conv_rhs => rw [conjP_eq_iRC_reP_sub_I_mul_imP F]
    change (iRC A + C Complex.I * iRC B) *
      (↑(-1 : (MvPolynomial (Fin 2) ℂ)ˣ) : MvPolynomial (Fin 2) ℂ) =
        iRC A - C Complex.I * iRC B
    simp [h0]
  have hB0 : B ≠ 0 := by
    intro h0
    apply hnot_assoc
    refine Associated.of_eq ?_
    conv_lhs => rw [eq_iRC_reP_add_I_mul_imP F]
    conv_rhs => rw [conjP_eq_iRC_reP_sub_I_mul_imP F]
    change iRC A + C Complex.I * iRC B = iRC A - C Complex.I * iRC B
    simp [h0]
  have hAB_cop : ∀ D : MvPolynomial (Fin 2) ℝ, D ∣ A → D ∣ B → IsUnit D := by
    intro D hDA hDB
    have hDF : iRC D ∣ F := by
      rw [eq_iRC_reP_add_I_mul_imP F]
      exact dvd_add (map_dvd iRC hDA) (dvd_mul_of_dvd_right (map_dvd iRC hDB) _)
    rcases hDF with ⟨K, hFK⟩
    rcases hFir.isUnit_or_isUnit hFK with hDu | hKu
    · exact isUnit_of_iRC_isUnit hDu
    · exfalso
      apply hnot_assoc
      rcases hKu with ⟨u, rfl⟩
      rcases (u.isUnit.map conjP) with ⟨v, hv⟩
      refine ⟨u⁻¹ * v, ?_⟩
      have hconjF : conjP F = iRC D * (v : MvPolynomial (Fin 2) ℂ) := by
        rw [hFK, map_mul, conjP_iRC, ← hv]
      conv_lhs =>
        arg 1
        rw [hFK]
      rw [hconjF, Units.val_mul]
      calc iRC D * (u : MvPolynomial (Fin 2) ℂ) * ((↑u⁻¹ : MvPolynomial (Fin 2) ℂ) * ↑v)
          = iRC D * ((u : MvPolynomial (Fin 2) ℂ) * ↑u⁻¹) * ↑v := by ring
        _ = iRC D * ↑v := by rw [Units.mul_inv, mul_one]
  exact ⟨A, B, c, F.totalDegree, hc0, hG_eq, h2m, totalDegree_reP_le F, totalDegree_imP_le F,
    hA0, hB0, hAB_cop⟩

private lemma monomial_fin2 (d : Fin 2 →₀ ℕ) (r : ℝ) :
    MvPolynomial.monomial d r = C r * X (0 : Fin 2) ^ d 0 * X (1 : Fin 2) ^ d 1 := by
  rw [MvPolynomial.monomial_eq,
    d.prod_fintype (fun n e => (X n : MvPolynomial (Fin 2) ℝ) ^ e) (fun _ => pow_zero _),
    Fin.prod_univ_two, mul_assoc]

private lemma finsupp_sum_fin2 (d : Fin 2 →₀ ℕ) :
    d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [d.sum_fintype (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]

private noncomputable def shearHom (t : ℝ) :
    MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![X (0 : Fin 2), X (1 : Fin 2) - C t * X (0 : Fin 2)]

private noncomputable def shearEquiv (t : ℝ) :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  AlgEquiv.ofAlgHom (shearHom t) (shearHom (-t))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [shearHom, map_mul])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [shearHom, map_sub, map_mul])

private lemma shearEquiv_C (t r : ℝ) : shearEquiv t (C r) = C r :=
  (shearEquiv t).commutes r

private lemma shearEquiv_X_zero (t : ℝ) : shearEquiv t (X (0 : Fin 2)) = X (0 : Fin 2) := by
  change shearHom t (X 0) = X 0
  simp [shearHom]

private lemma shearEquiv_X_one (t : ℝ) :
    shearEquiv t (X (1 : Fin 2)) = X (1 : Fin 2) - C t * X (0 : Fin 2) := by
  change shearHom t (X 1) = X 1 - C t * X 0
  simp [shearHom]

private lemma eval_shearEquiv (t x y : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.eval ![x, y + t * x] (shearEquiv t P) = MvPolynomial.eval ![x, y] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shearEquiv_C]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    fin_cases i
    · simp [shearEquiv_X_zero]
    · simp [shearEquiv_X_one]

private lemma eval_vec2 (P : MvPolynomial (Fin 2) ℝ) (p : ℝ²) :
    MvPolynomial.eval ![p 0, p 1] P = MvPolynomial.eval (fun i => p i) P := by
  have h : (![p 0, p 1] : Fin 2 → ℝ) = fun i => p i := by
    funext i
    fin_cases i <;> rfl
  rw [h]

private lemma totalDegree_shearEquiv_le (t : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    (shearEquiv t P).totalDegree ≤ P.totalDegree := by
  have hlin : (X (1 : Fin 2) - C t * X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_X]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd => ?_
  rw [monomial_fin2, map_mul, map_mul, map_pow, map_pow, shearEquiv_C, shearEquiv_X_zero,
    shearEquiv_X_one]
  have h1 :
      (C (P.coeff d) * X (0 : Fin 2) ^ d 0 *
        (X (1 : Fin 2) - C t * X (0 : Fin 2)) ^ d 1).totalDegree ≤ d 0 + d 1 := by
    have ha := MvPolynomial.totalDegree_mul (C (P.coeff d) * X (0 : Fin 2) ^ d 0)
      ((X (1 : Fin 2) - C t * X (0 : Fin 2)) ^ d 1)
    have hb := MvPolynomial.totalDegree_mul (C (P.coeff d)) (X (0 : Fin 2) ^ d 0)
    have hc := MvPolynomial.totalDegree_pow (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) (d 0)
    have hd1 := MvPolynomial.totalDegree_pow (X (1 : Fin 2) - C t * X (0 : Fin 2)) (d 1)
    have hX0deg : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree = 1 :=
      MvPolynomial.totalDegree_X 0
    have hCdeg : (C (P.coeff d) : MvPolynomial (Fin 2) ℝ).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have hd1' : d 1 * (X (1 : Fin 2) - C t * X (0 : Fin 2)).totalDegree ≤ d 1 := by
      simpa using Nat.mul_le_mul_left (d 1) hlin
    rw [hX0deg, Nat.mul_one] at hc
    omega
  refine h1.trans ?_
  rw [← finsupp_sum_fin2 d]
  exact MvPolynomial.le_totalDegree hd

private noncomputable def mvToPoly2 :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (MvPolynomial.finSuccEquiv ℝ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)))

private lemma mvToPoly2_C (r : ℝ) : mvToPoly2 (C r) = Polynomial.C (Polynomial.C r) :=
  mvToPoly2.commutes r

private lemma mvToPoly2_X_zero : mvToPoly2 (X (0 : Fin 2)) = Polynomial.X := by
  change (Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom)
    (MvPolynomial.finSuccEquiv ℝ 1 (X 0)) = Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

private lemma mvToPoly2_X_one :
    mvToPoly2 (X (1 : Fin 2)) = Polynomial.C Polynomial.X := by
  change (Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom)
    (MvPolynomial.finSuccEquiv ℝ 1 (X (Fin.succ (0 : Fin 1)))) = Polynomial.C Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  exact MvPolynomial.eval₂_X _ _ _

private lemma mvToPoly2_monomial (d : Fin 2 →₀ ℕ) (r : ℝ) :
    mvToPoly2 (MvPolynomial.monomial d r) =
      Polynomial.monomial (d 0) (Polynomial.monomial (d 1) r) := by
  rw [monomial_fin2, map_mul, map_mul, map_pow, map_pow, mvToPoly2_C, mvToPoly2_X_zero,
    mvToPoly2_X_one, ← Polynomial.C_pow, mul_right_comm, ← Polynomial.C_mul,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]

private lemma eval_mvToPoly2 (x y : ℝ) (P : MvPolynomial (Fin 2) ℝ) :
    ((mvToPoly2 P).map (Polynomial.evalRingHom y)).eval x = MvPolynomial.eval ![x, y] P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvToPoly2_C]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih, map_mul]
    congr 1
    fin_cases i
    · simp [mvToPoly2_X_zero]
    · simp [mvToPoly2_X_one]

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma natDegree_mvToPoly2_le (P : MvPolynomial (Fin 2) ℝ) :
    (mvToPoly2 P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [mvToPoly2_monomial]
  refine (Polynomial.natDegree_monomial_le _).trans ?_
  have hle : d 0 ≤ d.sum (fun _ e => e) := by rw [finsupp_sum_fin2]; omega
  exact hle.trans (MvPolynomial.le_totalDegree hd)

private lemma natDegree_coeff_mvToPoly2_le (P : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    ((mvToPoly2 P).coeff k).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum, coeff_finset_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [mvToPoly2_monomial, Polynomial.coeff_monomial]
  split_ifs
  · refine (Polynomial.natDegree_monomial_le _).trans ?_
    have hle : d 1 ≤ d.sum (fun _ e => e) := by rw [finsupp_sum_fin2]; omega
    exact hle.trans (MvPolynomial.le_totalDegree hd)
  · simp

private lemma natDegree_det_le {n m : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (hM : ∀ i j, (M i j).natDegree ≤ m) :
    M.det.natDegree ≤ n * m := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le Finset.univ (fun i : Fin n => M (σ i) i)).trans ?_
  calc ∑ i : Fin n, (M (σ i) i).natDegree
      ≤ ∑ _i : Fin n, m := Finset.sum_le_sum fun i _ => hM (σ i) i
    _ = n * m := by simp

private lemma card_le_natDegree_of_eval_zero {U : Finset ℝ²} {ycoord : ℝ² → ℝ}
    (hy : Set.InjOn ycoord (U : Set ℝ²)) {r : Polynomial ℝ} (hr0 : r ≠ 0)
    (hroot : ∀ p ∈ U, r.eval (ycoord p) = 0) :
    U.card ≤ r.natDegree := by
  calc U.card
      = (U.image ycoord).card := (Finset.card_image_of_injOn hy).symm
    _ ≤ r.roots.toFinset.card := by
        refine Finset.card_le_card fun y hyU => ?_
        rcases Finset.mem_image.mp hyU with ⟨p, hpU, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr0).mpr (hroot p hpU))
    _ ≤ r.roots.card := Multiset.toFinset_card_le _
    _ ≤ r.natDegree := Polynomial.card_roots' r

private lemma resultant_ne_zero_of_no_common_factor (f g : Polynomial (Polynomial ℝ))
    (hf0 : f ≠ 0)
    (hcop : ∀ D : Polynomial (Polynomial ℝ), D ∣ f → D ∣ g → IsUnit D) :
    f.resultant g ≠ 0 := by
  let R := Polynomial ℝ
  let K := FractionRing R
  have hι : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let fK : Polynomial K := f.map (algebraMap R K)
  let gK : Polynomial K := g.map (algebraMap R K)
  have hfK0 : fK ≠ 0 := (Polynomial.map_ne_zero_iff hι).mpr hf0
  have hdegf : fK.natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective hι f
  have hdegg : gK.natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective hι g
  have hcopK : IsCoprime fK gK := by
    let d : Polynomial K := EuclideanDomain.gcd fK gK
    have hd0 : d ≠ 0 := by
      intro h0
      exact hfK0 ((EuclideanDomain.gcd_eq_zero_iff (a := fK) (b := gK)).mp h0).1
    let n : Polynomial R := IsLocalization.integerNormalization (nonZeroDivisors R) d
    let q₀ : Polynomial R := n.primPart
    have hq₀_prim : q₀.IsPrimitive := n.isPrimitive_primPart
    have hq₀_dvd_d : q₀.map (algebraMap R K) ∣ d := by
      obtain ⟨c, hcM, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) d
      have hc0 : (c : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hcM
      have hιc0 : algebraMap R K c ≠ 0 := fun h => hc0 (hι (by simpa using h))
      rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hc
      have hn_eq : n.map (algebraMap R K) =
          Polynomial.C (algebraMap R K n.content) * q₀.map (algebraMap R K) := by
        conv_lhs => rw [n.eq_C_content_mul_primPart]
        rw [Polynomial.map_mul, Polynomial.map_C]
      refine ⟨Polynomial.C ((algebraMap R K c)⁻¹ * algebraMap R K n.content), ?_⟩
      have h1 : Polynomial.C (algebraMap R K c) * d =
          Polynomial.C (algebraMap R K n.content) * q₀.map (algebraMap R K) := by
        rw [← hc, hn_eq]
      have h2 := congrArg (fun p => Polynomial.C (algebraMap R K c)⁻¹ * p) h1
      rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hιc0, map_one, one_mul,
        ← mul_assoc, ← Polynomial.C_mul, mul_comm (Polynomial.C _)] at h2
      exact h2
    have hq₀_f : q₀ ∣ f :=
      hq₀_prim.dvd_of_fraction_map_dvd_fraction_map
        (hq₀_dvd_d.trans (EuclideanDomain.gcd_dvd_left fK gK))
    have hq₀_g : q₀ ∣ g :=
      hq₀_prim.dvd_of_fraction_map_dvd_fraction_map
        (hq₀_dvd_d.trans (EuclideanDomain.gcd_dvd_right fK gK))
    have hq₀_unit : IsUnit q₀ := hcop q₀ hq₀_f hq₀_g
    have hd_unit : IsUnit d :=
      Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hd0 hq₀_unit
    rcases hd_unit with ⟨u, hu⟩
    refine ⟨EuclideanDomain.gcdA fK gK * (↑u⁻¹ : Polynomial K),
      EuclideanDomain.gcdB fK gK * (↑u⁻¹ : Polynomial K), ?_⟩
    have hab : d = fK * EuclideanDomain.gcdA fK gK + gK * EuclideanDomain.gcdB fK gK :=
      EuclideanDomain.gcd_eq_gcd_ab fK gK
    calc (EuclideanDomain.gcdA fK gK * ↑u⁻¹) * fK + (EuclideanDomain.gcdB fK gK * ↑u⁻¹) * gK
        = (fK * EuclideanDomain.gcdA fK gK + gK * EuclideanDomain.gcdB fK gK) * ↑u⁻¹ := by ring
      _ = d * ↑u⁻¹ := by rw [← hab]
      _ = (u : Polynomial K) * ↑u⁻¹ := by rw [hu]
      _ = 1 := Units.mul_inv u
  have hresK : fK.resultant gK ≠ 0 := Polynomial.resultant_ne_zero fK gK hcopK
  intro hres0
  apply hresK
  have hmap := Polynomial.resultant_map_map f g f.natDegree g.natDegree (algebraMap R K)
  rw [hres0, map_zero] at hmap
  rw [← hdegf, ← hdegg] at hmap
  exact hmap

end BezoutReal

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1.H1 := by
  intro G hGir hCred U hU
  obtain ⟨A, B, c, m, hc0, hG_eq, h2m, hA_deg, hB_deg, hA0, hB0, hAB_cop⟩ :=
    BezoutReal.real_decomposition hGir hCred
  have hU_AB : ∀ p ∈ U,
      MvPolynomial.eval (fun i => p i) A = 0 ∧ MvPolynomial.eval (fun i => p i) B = 0 := by
    intro p hp
    have h0 := hU p hp
    rw [hG_eq, map_mul, map_add, map_pow, map_pow, MvPolynomial.eval_C] at h0
    have hsq : MvPolynomial.eval (fun i => p i) A ^ 2 +
        MvPolynomial.eval (fun i => p i) B ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_right hc0
    exact ⟨by nlinarith [sq_nonneg (MvPolynomial.eval (fun i => p i) B)],
      by nlinarith [sq_nonneg (MvPolynomial.eval (fun i => p i) A)]⟩
  let bad : Finset ℝ :=
    (U ×ˢ U).image (fun pq => -(pq.1 1 - pq.2 1) / (pq.1 0 - pq.2 0))
  obtain ⟨t, -, ht⟩ := (Set.infinite_univ (α := ℝ)).exists_notMem_finset bad
  let ycoord : ℝ² → ℝ := fun p => p 1 + t * p 0
  have hy_inj : Set.InjOn ycoord (U : Set ℝ²) := by
    intro p hp q hq hpq
    dsimp only [ycoord] at hpq
    by_cases h0 : p 0 = q 0
    · have h1 : p 1 = q 1 := by
        rw [h0] at hpq
        exact add_right_cancel hpq
      exact OMA.R_Erdos101_erdos_101_R1.coordinates_eq h0 h1
    · exfalso
      apply ht
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      have hsub : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr h0
      rw [div_eq_iff hsub]
      linarith
  let A' : MvPolynomial (Fin 2) ℝ := BezoutReal.shearEquiv t A
  let B' : MvPolynomial (Fin 2) ℝ := BezoutReal.shearEquiv t B
  let f : Polynomial (Polynomial ℝ) := BezoutReal.mvToPoly2 A'
  let g : Polynomial (Polynomial ℝ) := BezoutReal.mvToPoly2 B'
  have hf0 : f ≠ 0 := by
    intro h
    exact hA0 ((BezoutReal.shearEquiv t).injective (BezoutReal.mvToPoly2.injective (by simpa [f, A'] using h)))
  have hg0 : g ≠ 0 := by
    intro h
    exact hB0 ((BezoutReal.shearEquiv t).injective (BezoutReal.mvToPoly2.injective (by simpa [g, B'] using h)))
  have hA'_deg : A'.totalDegree ≤ m := (BezoutReal.totalDegree_shearEquiv_le t A).trans hA_deg
  have hB'_deg : B'.totalDegree ≤ m := (BezoutReal.totalDegree_shearEquiv_le t B).trans hB_deg
  have hf_deg : f.natDegree ≤ m := (BezoutReal.natDegree_mvToPoly2_le A').trans hA'_deg
  have hg_deg : g.natDegree ≤ m := (BezoutReal.natDegree_mvToPoly2_le B').trans hB'_deg
  have hf_coeff : ∀ k, (f.coeff k).natDegree ≤ m :=
    fun k => (BezoutReal.natDegree_coeff_mvToPoly2_le A' k).trans hA'_deg
  have hg_coeff : ∀ k, (g.coeff k).natDegree ≤ m :=
    fun k => (BezoutReal.natDegree_coeff_mvToPoly2_le B' k).trans hB'_deg
  have hUf : ∀ p ∈ U, (f.map (Polynomial.evalRingHom (ycoord p))).eval (p 0) = 0 := by
    intro p hp
    dsimp only [f, A', ycoord]
    rw [BezoutReal.eval_mvToPoly2, BezoutReal.eval_shearEquiv, BezoutReal.eval_vec2]
    exact (hU_AB p hp).1
  have hUg : ∀ p ∈ U, (g.map (Polynomial.evalRingHom (ycoord p))).eval (p 0) = 0 := by
    intro p hp
    dsimp only [g, B', ycoord]
    rw [BezoutReal.eval_mvToPoly2, BezoutReal.eval_shearEquiv, BezoutReal.eval_vec2]
    exact (hU_AB p hp).2
  have hfg_cop : ∀ D : Polynomial (Polynomial ℝ), D ∣ f → D ∣ g → IsUnit D := by
    intro D hDf hDg
    let D' : MvPolynomial (Fin 2) ℝ :=
      (BezoutReal.shearEquiv t).symm (BezoutReal.mvToPoly2.symm D)
    have hDA : D' ∣ A := by
      have h1 : BezoutReal.mvToPoly2.symm D ∣ A' := by
        simpa [f] using map_dvd BezoutReal.mvToPoly2.symm.toRingHom hDf
      simpa [D', A'] using map_dvd (BezoutReal.shearEquiv t).symm.toRingHom h1
    have hDB : D' ∣ B := by
      have h1 : BezoutReal.mvToPoly2.symm D ∣ B' := by
        simpa [g] using map_dvd BezoutReal.mvToPoly2.symm.toRingHom hDg
      simpa [D', B'] using map_dvd (BezoutReal.shearEquiv t).symm.toRingHom h1
    have hD'u : IsUnit D' := hAB_cop D' hDA hDB
    have h1 := hD'u.map (BezoutReal.shearEquiv t).toRingHom
    have h2 := h1.map BezoutReal.mvToPoly2.toRingHom
    simpa [D'] using h2
  rw [← h2m]
  by_cases hfd0 : f.natDegree = 0
  · have hfeq : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hfd0
    have hfc0 : f.coeff 0 ≠ 0 := fun h => hf0 (by rw [hfeq, h, map_zero])
    have hroot : ∀ p ∈ U, (f.coeff 0).eval (ycoord p) = 0 := by
      intro p hp
      have h := hUf p hp
      rw [hfeq, Polynomial.map_C, Polynomial.eval_C, Polynomial.coe_evalRingHom] at h
      exact h
    exact (BezoutReal.card_le_natDegree_of_eval_zero hy_inj hfc0 hroot).trans
      ((hf_coeff 0).trans (by nlinarith))
  · have hres0 : f.resultant g ≠ 0 :=
      BezoutReal.resultant_ne_zero_of_no_common_factor f g hf0 hfg_cop
    obtain ⟨P, Q, _, _, hPQ⟩ :=
      Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl hfd0)
    have hroot : ∀ p ∈ U, (f.resultant g).eval (ycoord p) = 0 := by
      intro p hp
      have h := congrArg (fun q => (q.map (Polynomial.evalRingHom (ycoord p))).eval (p 0)) hPQ
      dsimp only at h
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.coe_evalRingHom, hUf p hp, hUg p hp, zero_mul, add_zero] at h
      exact h.symm
    have hres_deg : (f.resultant g).natDegree ≤ (2 * m) ^ 2 := by
      rw [Polynomial.resultant]
      have h1 : (Polynomial.sylvester f g f.natDegree g.natDegree).det.natDegree ≤
          (f.natDegree + g.natDegree) * m := by
        refine BezoutReal.natDegree_det_le _ fun i j => ?_
        induction j using Fin.addCases
        · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
          split_ifs
          · exact hg_coeff _
          · simp
        · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
          split_ifs
          · exact hf_coeff _
          · simp
      have h2 : f.natDegree + g.natDegree ≤ 2 * m := by omega
      calc (Polynomial.sylvester f g f.natDegree g.natDegree).det.natDegree
          ≤ (f.natDegree + g.natDegree) * m := h1
        _ ≤ (2 * m) * m := Nat.mul_le_mul_right m h2
        _ ≤ (2 * m) ^ 2 := by nlinarith
    exact (BezoutReal.card_le_natDegree_of_eval_zero hy_inj hres0 hroot).trans hres_deg
