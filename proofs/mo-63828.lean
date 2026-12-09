import OMAStatements.S_mo_63828

open MvPolynomial

namespace OMA.S_mo_63828_Proof

private lemma exists_good_modulus (F : Type) [Field F] [Fintype F]
    {t : ℕ} (hcard : 2 ^ (2 * t + 2) + 2 < Fintype.card F) :
    ∃ m : ℕ, 2 ^ (2 * t) < m ∧ m ∣ (Fintype.card F - 2) ∧ Nat.Coprime m (ringChar F) := by
  set q := Fintype.card F with hq_def
  set p := ringChar F
  have hp : Nat.Prime p := CharP.char_is_prime F p
  obtain ⟨n, -, hq_eq⟩ := FiniteField.card F p
  rw [← hq_def] at hq_eq
  have hn : 0 < (n : ℕ) := n.pos
  have h1_pow : 1 ≤ 2 ^ (2 * t) := Nat.one_le_pow _ _ (by norm_num)
  have hpow : 2 ^ (2 * t + 2) = 4 * 2 ^ (2 * t) := by ring
  have hq_ge : 6 ≤ q := by omega
  by_cases hp2 : p = 2
  · refine ⟨(q - 2) / 2, ?_, ?_, ?_⟩
    · omega
    · have heven : 2 ∣ q := by
        rw [hq_eq, hp2]
        exact dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp hn)
      have heven2 : 2 ∣ (q - 2) := by omega
      exact ⟨2, by omega⟩
    · rw [hp2]
      have h4 : 4 ∣ q := by
        have hn2 : 2 ≤ (n : ℕ) := by
          by_contra hlt
          push Not at hlt
          have hn1 : (n : ℕ) = 1 := by omega
          rw [hq_eq, hp2, hn1, pow_one] at hcard
          omega
        rw [hq_eq, hp2]
        calc 4 = 2 ^ 2 := by norm_num
          _ ∣ 2 ^ (n : ℕ) := Nat.pow_dvd_pow 2 hn2
      have hodd : ¬ (2 ∣ (q - 2) / 2) := by omega
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
  · refine ⟨q - 2, ?_, dvd_refl _, ?_⟩
    · omega
    · have hpdvd : p ∣ q := by
        rw [hq_eq]
        exact dvd_pow_self p (Nat.pos_iff_ne_zero.mp hn)
      have hpndvd : ¬ (p ∣ q - 2) := by
        intro h
        have h2 : p ∣ 2 := by
          have hq2 : q - 2 + 2 = q := by omega
          exact (Nat.dvd_add_right h).mp (hq2.symm ▸ hpdvd)
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
        exact hp2 this
      exact (hp.coprime_iff_not_dvd.mpr hpndvd).symm

private lemma aeval_d_eq_charpoly {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} (ζ : K) (A : Matrix (Fin n) (Fin n) F) :
    MvPolynomial.aeval (fun ij : Fin n × Fin n => if ij.1 = ij.2 then ζ else 0)
      (OMA.S_mo_63828.d A) = Polynomial.aeval ζ A.charpoly := by
  unfold OMA.S_mo_63828.d Matrix.charpoly
  rw [AlgHom.map_det, AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sub,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.charmatrix_apply, Matrix.diagonal_apply]
  split_ifs
  · simp
  · simp

private lemma eq_algebraMap_of_pow_card_sub_one {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {x : K} (hx : x ^ (Fintype.card F - 1) = 1) :
    ∃ c : F, algebraMap F K c = x := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q - 1 := by omega
  let Q : Polynomial K := Polynomial.X ^ (q - 1) - 1
  have hQ_deg : Q.natDegree = q - 1 := by
    have h1 : (1 : Polynomial K).natDegree < (Polynomial.X ^ (q - 1) : Polynomial K).natDegree := by
      simp
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hQ_deg
    omega
  let S : Finset K := (Finset.univ.filter (fun a : F => a ≠ 0)).image (algebraMap F K)
  have hS_card : S.card = q - 1 := by
    rw [Finset.card_image_of_injective _ (algebraMap F K).injective]
    have hfilt : (Finset.univ.filter (fun a : F => a ≠ 0)) = Finset.univ.erase (0 : F) := by
      ext a; simp [Finset.mem_erase]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hS_sub : S ⊆ Q.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    have ha0 : a ≠ 0 := (Finset.mem_filter.mp ha).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← map_pow, FiniteField.pow_card_sub_one_eq_one a ha0, map_one, sub_self]
  have hcard_le : Q.roots.toFinset.card ≤ S.card := by
    calc Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ = q - 1 := hQ_deg
      _ = S.card := hS_card.symm
  have hEq : S = Q.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub hcard_le
  have hx_mem : x ∈ Q.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    simp [Q, hx]
  rw [← hEq] at hx_mem
  rcases Finset.mem_image.mp hx_mem with ⟨c, _, hc⟩
  exact ⟨c, hc⟩

private lemma aeval_ne_zero_of_natDegree_le {F : Type} [Field F] [Fintype F]
    {t m : ℕ} (hm_gt : 2 ^ (2 * t) < m) (hm_dvd : m ∣ Fintype.card F - 2)
    {ζ : AlgebraicClosure F} (hζ : IsPrimitiveRoot ζ m)
    {P : Polynomial F} (hP0 : P ≠ 0) (hPdeg : P.natDegree ≤ 2 * t) :
    Polynomial.aeval ζ P ≠ 0 := by
  intro hzero
  set q := Fintype.card F
  have hζ_int : IsIntegral F ζ := Algebra.IsIntegral.isIntegral ζ
  have hmin_dvd : minpoly F ζ ∣ P := minpoly.dvd F ζ hzero
  have hmin_deg_le : (minpoly F ζ).natDegree ≤ 2 * t :=
    (Polynomial.natDegree_le_of_dvd hmin_dvd hP0).trans hPdeg
  have hmin_deg_pos : 0 < (minpoly F ζ).natDegree := minpoly.natDegree_pos hζ_int
  let L := IntermediateField.adjoin F ({ζ} : Set (AlgebraicClosure F))
  have hfin : Module.finrank F L = (minpoly F ζ).natDegree :=
    IntermediateField.adjoin.finrank hζ_int
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  have : Finite L := Module.finite_of_finite F
  let _ : Fintype L := Fintype.ofFinite L
  have hL_card : Fintype.card L = q ^ (Module.finrank F L) := Module.card_eq_pow_finrank
  let ζL : L := ⟨ζ, IntermediateField.subset_adjoin F ({ζ} : Set (AlgebraicClosure F)) rfl⟩
  have hζL_ne : ζL ≠ 0 := by
    intro h0
    have hζ0 : ζ = 0 := congrArg Subtype.val h0
    have hm_pos : 0 < m := by
      have : 1 ≤ 2 ^ (2 * t) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have h1 := hζ.pow_eq_one
    rw [hζ0, zero_pow (Nat.pos_iff_ne_zero.mp hm_pos)] at h1
    exact zero_ne_one h1
  have hpowL : ζL ^ (Fintype.card L - 1) = 1 := FiniteField.pow_card_sub_one_eq_one ζL hζL_ne
  have hpowK : ζ ^ (q ^ (Module.finrank F L) - 1) = 1 := by
    have hval := congrArg Subtype.val hpowL
    simpa [ζL, hL_card] using hval
  have hm_dvd_qd : m ∣ (q ^ (Module.finrank F L) - 1) := hζ.dvd_of_pow_eq_one _ hpowK
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hq_mod : 2 ≡ q [MOD m] := by
    rw [Nat.modEq_iff_dvd' hq_ge2]
    exact hm_dvd
  have hqd_mod : 2 ^ (Module.finrank F L) ≡ q ^ (Module.finrank F L) [MOD m] :=
    hq_mod.pow (Module.finrank F L)
  have hm_dvd_2d : m ∣ (2 ^ (Module.finrank F L) - 1) := by
    have hqd_ge1 : 1 ≤ q ^ (Module.finrank F L) := Nat.one_le_pow _ _ (by omega)
    have h2d_ge1 : 1 ≤ 2 ^ (Module.finrank F L) := Nat.one_le_pow _ _ (by norm_num)
    have h1 : 1 ≡ q ^ (Module.finrank F L) [MOD m] := by
      rw [Nat.modEq_iff_dvd' hqd_ge1]
      exact hm_dvd_qd
    have h2 : 1 ≡ 2 ^ (Module.finrank F L) [MOD m] := h1.trans hqd_mod.symm
    rwa [Nat.modEq_iff_dvd' h2d_ge1] at h2
  have h2d_pos : 0 < 2 ^ (Module.finrank F L) - 1 := by
    have hd1 : 1 ≤ Module.finrank F L := by omega
    have h2ge : 2 ^ 1 ≤ 2 ^ (Module.finrank F L) := Nat.pow_le_pow_right (by norm_num) hd1
    omega
  have hm_le : m ≤ 2 ^ (Module.finrank F L) - 1 := Nat.le_of_dvd h2d_pos hm_dvd_2d
  have hpow_le : 2 ^ (Module.finrank F L) ≤ 2 ^ (2 * t) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private theorem main_proof :
    ∀ t : ℕ, ∃ N : ℕ, ∀ (F : Type) [Field F] [Fintype F], N < Fintype.card F →
      ∀ (A B : Fin t → Matrix (Fin (2 * t)) (Fin (2 * t)) F),
      Function.Injective (Sum.elim A B) →
      (∏ i, OMA.S_mo_63828.d (A i)) *
        (∏ i, (OMA.S_mo_63828.d (B i) ^ (Fintype.card F - 1) - 1)) ∉
          OMA.S_mo_63828.I F (2 * t) := by
  intro t
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, fun F _ _ _ A B _ hmem => ?_⟩
    have hI : OMA.S_mo_63828.I F (2 * 0) = ⊥ := by
      unfold OMA.S_mo_63828.I
      have hempty : Set.range (fun ij : Fin (2 * 0) × Fin (2 * 0) =>
          (X ij : OMA.S_mo_63828.P F (2 * 0)) ^ (Fintype.card F - 1) - X ij) = ∅ := by
        ext p
        simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro ⟨i, _⟩
        exact Fin.elim0 i
      rw [hempty, Ideal.span_empty]
    rw [hI, Ideal.mem_bot] at hmem
    simp at hmem
  · refine ⟨2 ^ (2 * t + 2) + 2, fun F _ _ hcard A B _ hmem => ?_⟩
    obtain ⟨m, hm_gt, hm_dvd, hm_cop⟩ := exists_good_modulus F hcard
    let K := AlgebraicClosure F
    have hm_pos : 0 < m := by
      have : 1 ≤ 2 ^ (2 * t) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hm_ne_K : (m : K) ≠ 0 := by
      intro hm0
      have hm0F : (m : F) = 0 := by
        apply (algebraMap F K).injective
        simpa using hm0
      have hdvd : ringChar F ∣ m := (CharP.cast_eq_zero_iff F (ringChar F) m).mp hm0F
      have hgcd : Nat.gcd m (ringChar F) = 1 := hm_cop
      have hrc : ringChar F ∣ Nat.gcd m (ringChar F) := Nat.dvd_gcd hdvd (dvd_refl _)
      rw [hgcd, Nat.dvd_one] at hrc
      have hprime := CharP.char_is_prime F (ringChar F)
      exact hprime.ne_one hrc
    have : NeZero (m : K) := ⟨hm_ne_K⟩
    have hcyc_deg : (Polynomial.cyclotomic m K).degree ≠ 0 := by
      rw [Polynomial.degree_cyclotomic m K]
      have htot : 0 < Nat.totient m := Nat.totient_pos.mpr hm_pos
      exact_mod_cast (Nat.pos_iff_ne_zero.mp htot)
    obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic m K) hcyc_deg
    have hζ : IsPrimitiveRoot ζ m := (Polynomial.isRoot_cyclotomic_iff).mp hζ_root
    have hζ_pow : ζ ^ (Fintype.card F - 1) = ζ := by
      have hq2 : 1 ≤ Fintype.card F - 1 := by
        have := Fintype.one_lt_card (α := F); omega
      have hsub : Fintype.card F - 1 = (Fintype.card F - 2) + 1 := by omega
      rw [hsub, pow_succ, (hζ.pow_eq_one_iff_dvd _).mpr hm_dvd, one_mul]
    let M : Fin (2 * t) × Fin (2 * t) → K := fun ij => if ij.1 = ij.2 then ζ else 0
    have hvanish : ∀ g ∈ OMA.S_mo_63828.I F (2 * t), MvPolynomial.aeval M g = 0 := by
      intro g hg
      have hle : OMA.S_mo_63828.I F (2 * t) ≤ RingHom.ker (MvPolynomial.aeval M).toRingHom := by
        unfold OMA.S_mo_63828.I
        rw [Ideal.span_le]
        rintro _ ⟨ij, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, map_sub, map_pow, MvPolynomial.aeval_X]
        dsimp only [M]
        split_ifs
        · rw [hζ_pow, sub_self]
        · have hq1 : Fintype.card F - 1 ≠ 0 := by
            have := Fintype.one_lt_card (α := F); omega
          rw [zero_pow hq1, sub_self]
      exact hle hg
    have hzero := hvanish _ hmem
    rw [map_mul, map_prod, map_prod] at hzero
    have hA_ne : ∀ i : Fin t, MvPolynomial.aeval M (OMA.S_mo_63828.d (A i)) ≠ 0 := by
      intro i
      rw [aeval_d_eq_charpoly ζ (A i)]
      exact aeval_ne_zero_of_natDegree_le hm_gt hm_dvd hζ
        (A i).charpoly_monic.ne_zero
        (by rw [(A i).charpoly_natDegree_eq_dim, Fintype.card_fin])
    have hB_ne : ∀ i : Fin t,
        MvPolynomial.aeval M (OMA.S_mo_63828.d (B i) ^ (Fintype.card F - 1) - 1) ≠ 0 := by
      intro i hBi
      rw [map_sub, map_pow, map_one, sub_eq_zero, aeval_d_eq_charpoly ζ (B i)] at hBi
      obtain ⟨c, hc⟩ := eq_algebraMap_of_pow_card_sub_one hBi
      let P : Polynomial F := (B i).charpoly - Polynomial.C c
      have hdeg_char : (B i).charpoly.natDegree = 2 * t := by
        rw [(B i).charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hC_lt : (Polynomial.C c).natDegree < (B i).charpoly.natDegree := by
        rw [Polynomial.natDegree_C, hdeg_char]
        omega
      have hP_deg : P.natDegree = 2 * t := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hC_lt, hdeg_char]
      have hP_ne : P ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hP_deg
        omega
      have hP_eval : Polynomial.aeval ζ P = 0 := by
        simp [P, hc]
      exact aeval_ne_zero_of_natDegree_le hm_gt hm_dvd hζ hP_ne (le_of_eq hP_deg) hP_eval
    have hprod_ne :
        (∏ i : Fin t, MvPolynomial.aeval M (OMA.S_mo_63828.d (A i))) *
        (∏ i : Fin t, MvPolynomial.aeval M
          (OMA.S_mo_63828.d (B i) ^ (Fintype.card F - 1) - 1)) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hA_ne i)
        (Finset.prod_ne_zero_iff.mpr fun i _ => hB_ne i)
    exact hprod_ne hzero

end OMA.S_mo_63828_Proof

theorem OMA.solution : type_of% @OMA.S_mo_63828.main :=
  OMA.S_mo_63828_Proof.main_proof
