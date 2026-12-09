import OMAStatements.S_mo_88242

open OMA.S_mo_88242 Polynomial

private lemma irreducible_X_pow_sub_p (p : ℕ) (hp : p.Prime) :
    Irreducible (X ^ p - C (p : ℚ) : ℚ[X]) := by
  let f : ℤ[X] := X ^ p - C (p : ℤ)
  have hf_deg : f.natDegree = p := by
    have hlt : (-C (p : ℤ) : ℤ[X]).natDegree < (X ^ p : ℤ[X]).natDegree := by
      simp [hp.pos]
    rw [show f = X ^ p + (-C (p : ℤ)) by simp only [f]; ring,
      natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hf_monic : f.Monic := by
    have hlt : (-C (p : ℤ) : ℤ[X]).degree < (X ^ p : ℤ[X]).degree := by
      have : (0 : WithBot ℕ) < (p : WithBot ℕ) := by exact_mod_cast hp.pos
      calc (-C (p : ℤ) : ℤ[X]).degree = (C (p : ℤ) : ℤ[X]).degree := degree_neg _
        _ ≤ 0 := degree_C_le
        _ < p := this
        _ = (X ^ p : ℤ[X]).degree := by simp
    rw [show f = X ^ p + (-C (p : ℤ)) by simp only [f]; ring]
    exact (monic_X_pow p).add_of_left hlt
  have hPprime : (Ideal.span {(p : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)]
    exact Nat.prime_iff_prime_int.mp hp
  have hirrZ : Irreducible f := by
    apply irreducible_of_eisenstein_criterion hPprime
    · rw [hf_monic.leadingCoeff]
      intro hmem
      rw [Ideal.mem_span_singleton] at hmem
      have h1 : p ∣ 1 := by exact_mod_cast hmem
      exact hp.not_dvd_one h1
    · intro n hn
      rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg] at hn
      have hlt : n < p := by exact_mod_cast hn
      rw [Ideal.mem_span_singleton]
      simp only [f, coeff_sub, coeff_X_pow, coeff_C]
      have hne : n ≠ p := ne_of_lt hlt
      rw [if_neg hne]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · rw [if_neg hn0]; simp
    · rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg]; exact_mod_cast hp.pos
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp only [f, coeff_sub, coeff_X_pow, coeff_C, hp.ne_zero.symm, ↓reduceIte, zero_sub]
      intro hdvd
      have hdvd' : (p : ℤ) ^ 2 ∣ (p : ℤ) := dvd_neg.mp hdvd
      have hdvdN : p ^ 2 ∣ p := by exact_mod_cast hdvd'
      have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvdN
      have h2 := hp.two_le
      nlinarith
    · exact hf_monic.isPrimitive
  have hmap : f.map (Int.castRingHom ℚ) = X ^ p - C (p : ℚ) := by
    simp [f]
  rw [← hmap]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_monic.isPrimitive).mp hirrZ

private lemma normal_K (p : ℕ) (hp : p.Prime) : Normal ℚ (K p) := by
  let L : ℕ → IntermediateField ℚ ℂ := fun k => IntermediateField.adjoin ℚ {z : ℂ | z ^ (p ^ k) = 1}
  have hL_normal : ∀ k : ℕ, Normal ℚ (L k) := by
    intro k
    have hpk : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    have : NeZero (p ^ k) := ⟨hpk⟩
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p ^ k : ℕ))
    have hprim : IsPrimitiveRoot ζ (p ^ k) := Complex.isPrimitiveRoot_exp (p ^ k) hpk
    have hXpk_monic : ∀ {F : Type} [Field F], (X ^ (p ^ k) - 1 : F[X]).Monic := by
      intro F _
      have hlt : (-1 : F[X]).degree < (X ^ (p ^ k) : F[X]).degree := by
        have : (0 : WithBot ℕ) < (p ^ k : WithBot ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hpk
        calc (-1 : F[X]).degree = (1 : F[X]).degree := degree_neg _
          _ ≤ 0 := degree_one_le
          _ < p ^ k := this
          _ = (X ^ (p ^ k) : F[X]).degree := by simp
      rw [show (X ^ (p ^ k) - 1 : F[X]) = X ^ (p ^ k) + (-1) by ring]
      exact (monic_X_pow (p ^ k)).add_of_left hlt
    have hXpk_deg : ∀ {F : Type} [Field F], (X ^ (p ^ k) - 1 : F[X]).natDegree = p ^ k := by
      intro F _
      have hlt : (-1 : F[X]).natDegree < (X ^ (p ^ k) : F[X]).natDegree := by
        simp [Nat.pos_of_ne_zero hpk]
      rw [show (X ^ (p ^ k) - 1 : F[X]) = X ^ (p ^ k) + (-1) by ring,
        natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
    have hsplit : IsSplittingField ℚ (L k) (X ^ (p ^ k) - 1 : ℚ[X]) := by
      refine ⟨?_, ?_⟩
      · have hprod : (X ^ (p ^ k) - 1 : (L k)[X]) =
            ∏ j ∈ Finset.range (p ^ k), (X - C ⟨ζ ^ j, IntermediateField.subset_adjoin _ _ (by
              simp only [Set.mem_ofPred_eq]
              rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow])⟩) := by
          apply Polynomial.map_injective (algebraMap (L k) ℂ) (algebraMap (L k) ℂ).injective
          simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
            Polynomial.map_prod, Polynomial.map_C]
          have hC : (X ^ (p ^ k) - 1 : ℂ[X]) = ∏ j ∈ Finset.range (p ^ k), (X - C (ζ ^ j)) := by
            apply eq_of_monic_of_dvd_of_natDegree_le
              (monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)) hXpk_monic
            · refine Finset.prod_dvd_of_coprime ?_ ?_
              · intro i hi j hj hij
                have hne : ζ ^ i ≠ ζ ^ j := fun h => hij (hprim.injOn_pow hi hj h)
                exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
              · intro j _
                rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
                  ← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
            · rw [hXpk_deg, natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
              simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
                mul_one, le_rfl]
          exact hC
        have hmap : (X ^ (p ^ k) - 1 : ℚ[X]).map (algebraMap ℚ (L k)) = X ^ (p ^ k) - 1 := by simp
        rw [hmap, hprod]
        exact Polynomial.Splits.prod fun _ _ => Polynomial.Splits.X_sub_C _
      · rw [eq_top_iff]
        have hL_eq : L k = IntermediateField.adjoin ℚ ({ζ} : Set ℂ) := by
          apply le_antisymm
          · rw [IntermediateField.adjoin_le_iff]
            intro z hz
            obtain ⟨j, _, rfl⟩ := hprim.eq_pow_of_pow_eq_one hz
            exact (IntermediateField.adjoin ℚ {ζ}).pow_mem
              (IntermediateField.subset_adjoin _ _ (Set.mem_singleton ζ)) j
          · rw [IntermediateField.adjoin_le_iff]
            rintro _ rfl
            exact IntermediateField.subset_adjoin _ _ hprim.pow_eq_one
        have hζ_mem : ζ ∈ L k := IntermediateField.subset_adjoin _ _ hprim.pow_eq_one
        let ζL : L k := ⟨ζ, hζ_mem⟩
        have hζ_root : ζL ∈ (X ^ (p ^ k) - 1 : ℚ[X]).rootSet (L k) := by
          rw [mem_rootSet_of_ne hXpk_monic.ne_zero]
          simp only [map_sub, map_pow, aeval_X, map_one]
          apply Subtype.ext
          change ζ ^ (p ^ k) - 1 = 0
          exact sub_eq_zero.mpr hprim.pow_eq_one
        have hζ_alg : ∀ y ∈ ({ζ} : Set ℂ), IsAlgebraic ℚ y := by
          rintro _ rfl
          exact ⟨X ^ (p ^ k) - 1, hXpk_monic.ne_zero, by simp [hprim.pow_eq_one]⟩
        have hsub_eq : (IntermediateField.adjoin ℚ ({ζ} : Set ℂ)).toSubalgebra =
            Algebra.adjoin ℚ ({ζ} : Set ℂ) :=
          IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hζ_alg
        rintro ⟨z, hz⟩ _
        have hz' : z ∈ Algebra.adjoin ℚ ({ζ} : Set ℂ) := by
          rw [hL_eq] at hz
          rwa [← hsub_eq]
        have hmem_adjoin : ∀ y ∈ Algebra.adjoin ℚ ({ζ} : Set ℂ),
            ∀ (hy : y ∈ L k), (⟨y, hy⟩ : L k) ∈ Algebra.adjoin ℚ ((X ^ (p ^ k) - 1 : ℚ[X]).rootSet (L k)) := by
          intro y hy
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
          · rintro _ rfl _
            exact Algebra.subset_adjoin hζ_root
          · intro q _
            have hq : (⟨algebraMap ℚ ℂ q, (L k).algebraMap_mem q⟩ : L k) = algebraMap ℚ (L k) q := rfl
            rw [hq]
            exact Subalgebra.algebraMap_mem _ q
          · intro a b ha hb iha ihb hab
            have haL : a ∈ L k := by rw [hL_eq]; change a ∈ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra; rw [hsub_eq]; exact ha
            have hbL : b ∈ L k := by rw [hL_eq]; change b ∈ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra; rw [hsub_eq]; exact hb
            exact Subalgebra.add_mem _ (iha haL) (ihb hbL)
          · intro a b ha hb iha ihb hab
            have haL : a ∈ L k := by rw [hL_eq]; change a ∈ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra; rw [hsub_eq]; exact ha
            have hbL : b ∈ L k := by rw [hL_eq]; change b ∈ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra; rw [hsub_eq]; exact hb
            exact Subalgebra.mul_mem _ (iha haL) (ihb hbL)
        exact hmem_adjoin z hz' hz
    exact Normal.of_isSplittingField (X ^ (p ^ k) - 1 : ℚ[X])
  have hKeq : K p = ⨆ k : ℕ, L k := by
    apply le_antisymm
    · unfold K
      rw [IntermediateField.adjoin_le_iff]
      rintro z ⟨k, hk⟩
      exact le_iSup L k (IntermediateField.subset_adjoin _ _ hk)
    · refine iSup_le fun k => ?_
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      exact IntermediateField.subset_adjoin _ _ ⟨k, hz⟩
  rw [hKeq]
  exact @IntermediateField.normal_iSup _ _ _ _ _ _ L hL_normal

theorem OMA.solution : type_of% @OMA.S_mo_88242.main := by
  refine ⟨?_, ?_⟩
  · intro p hp hp2
    rintro ⟨x, hxK, hxp⟩
    have : Normal ℚ (K p) := normal_K p hp
    let r : ℝ := (p : ℝ) ^ ((1 : ℝ) / (p : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
    have hrp : r ^ p = (p : ℝ) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ p)]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [one_div_mul_cancel hp0, Real.rpow_one]
    have hrpC : (r : ℂ) ^ p = (p : ℂ) := by exact_mod_cast hrp
    have hxr_pow : (x / (r : ℂ)) ^ p = 1 := by
      have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr_pos
      rw [div_pow, hxp, hrpC, div_self (by exact_mod_cast hp.ne_zero)]
    have hxrK : x / (r : ℂ) ∈ K p :=
      IntermediateField.subset_adjoin _ _ ⟨1, by simpa using hxr_pow⟩
    have hrK : (r : ℂ) ∈ K p := by
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.ne_zero] at hxp
        exact (by exact_mod_cast hp.ne_zero : (p : ℂ) ≠ 0) hxp.symm
      have hne : x / (r : ℂ) ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.ne_zero] at hxr_pow
        exact zero_ne_one hxr_pow
      have hdiv : (r : ℂ) = x / (x / (r : ℂ)) := by
        field_simp [hx0, hne, show (r : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hr_pos]
      rw [hdiv]
      exact (K p).div_mem hxK hxrK
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℕ))
    have hωprim : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp.ne_zero
    have hωK : ω ∈ K p :=
      IntermediateField.subset_adjoin _ _ ⟨1, by simpa using hωprim.pow_eq_one⟩
    have hωrK : ω * (r : ℂ) ∈ K p := (K p).mul_mem hωK hrK
    let rL : K p := ⟨(r : ℂ), hrK⟩
    let ωrL : K p := ⟨ω * (r : ℂ), hωrK⟩
    have hirr : Irreducible (X ^ p - C (p : ℚ) : ℚ[X]) := irreducible_X_pow_sub_p p hp
    have hmonic : (X ^ p - C (p : ℚ) : ℚ[X]).Monic := by
      have hlt : (-C (p : ℚ) : ℚ[X]).degree < (X ^ p : ℚ[X]).degree := by
        have : (0 : WithBot ℕ) < (p : WithBot ℕ) := by exact_mod_cast hp.pos
        calc (-C (p : ℚ) : ℚ[X]).degree = (C (p : ℚ) : ℚ[X]).degree := degree_neg _
          _ ≤ 0 := degree_C_le
          _ < p := this
          _ = (X ^ p : ℚ[X]).degree := by simp
      rw [show (X ^ p - C (p : ℚ) : ℚ[X]) = X ^ p + (-C (p : ℚ)) by ring]
      exact (monic_X_pow p).add_of_left hlt
    have hrL_root : aeval rL (X ^ p - C (p : ℚ)) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C]
      apply Subtype.ext
      change (r : ℂ) ^ p - (p : ℂ) = 0
      rw [hrpC, sub_self]
    have hωrL_root : aeval ωrL (X ^ p - C (p : ℚ)) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C]
      apply Subtype.ext
      change (ω * (r : ℂ)) ^ p - (p : ℂ) = 0
      rw [mul_pow, hωprim.pow_eq_one, one_mul, hrpC, sub_self]
    have hmin : minpoly ℚ rL = X ^ p - C (p : ℚ) :=
      (minpoly.eq_of_irreducible_of_monic hirr hrL_root hmonic).symm
    have hralg : IsAlgebraic ℚ rL := ⟨X ^ p - C (p : ℚ), hmonic.ne_zero, hrL_root⟩
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hralg (by rw [hmin]; exact hωrL_root)
    have hconj_mem : ∀ z ∈ K p, starRingEnd ℂ z ∈ K p := by
      let cAlg : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.restrictScalars ℚ).toAlgHom
      have hle : K p ≤ (K p).comap cAlg := by
        unfold K
        rw [IntermediateField.adjoin_le_iff]
        rintro z ⟨k, hk⟩
        show starRingEnd ℂ z ∈ K p
        refine IntermediateField.subset_adjoin _ _ ⟨k, ?_⟩
        rw [← map_pow, hk, map_one]
      intro z hz
      exact hle hz
    let conjK : K p →ₐ[ℚ] K p :=
      { toFun := fun y => ⟨starRingEnd ℂ y.1, hconj_mem y.1 y.2⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _)
        commutes' := fun q => Subtype.ext (by simp) }
    have hstar_inv : ∀ z : ℂ, ∀ k : ℕ, z ^ (p ^ k) = 1 → starRingEnd ℂ z = z⁻¹ := by
      intro z k hk
      have hnorm : ‖z‖ = 1 := by
        have h1 : ‖z‖ ^ (p ^ k) = 1 := by rw [← norm_pow, hk, norm_one]
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (pow_ne_zero k hp.ne_zero)).mp h1
      have hmul : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
      have hz0 : z ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
      exact (eq_inv_of_mul_eq_one_right hmul)
    let E : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | ∃ hz : z ∈ K p, conjK (σ ⟨z, hz⟩) = σ (conjK ⟨z, hz⟩)}
        add_mem' := by
          rintro a b ⟨ha, hca⟩ ⟨hb, hcb⟩
          refine ⟨(K p).add_mem ha hb, ?_⟩
          have hab : (⟨a + b, (K p).add_mem ha hb⟩ : K p) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [hab, map_add, map_add, map_add, map_add, hca, hcb]
        mul_mem' := by
          rintro a b ⟨ha, hca⟩ ⟨hb, hcb⟩
          refine ⟨(K p).mul_mem ha hb, ?_⟩
          have hab : (⟨a * b, (K p).mul_mem ha hb⟩ : K p) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
          rw [hab, map_mul, map_mul, map_mul, map_mul, hca, hcb]
        zero_mem' := ⟨(K p).zero_mem, by
          show conjK (σ 0) = σ (conjK 0); simp⟩
        one_mem' := ⟨(K p).one_mem, by
          show conjK (σ 1) = σ (conjK 1); simp⟩
        inv_mem' := by
          rintro a ⟨ha, hca⟩
          refine ⟨(K p).inv_mem ha, ?_⟩
          have hia : (⟨a⁻¹, (K p).inv_mem ha⟩ : K p) = ⟨a, ha⟩⁻¹ := rfl
          rw [hia, map_inv₀, map_inv₀, map_inv₀, map_inv₀, hca]
        algebraMap_mem' := fun q => ⟨(K p).algebraMap_mem q, by
          have hq : (⟨algebraMap ℚ ℂ q, (K p).algebraMap_mem q⟩ : K p) = algebraMap ℚ (K p) q := rfl
          rw [hq, AlgEquiv.commutes, AlgHom.commutes, AlgEquiv.commutes]⟩ }
    have hKE : K p ≤ E := by
      unfold K
      rw [IntermediateField.adjoin_le_iff]
      rintro z ⟨k, hk⟩
      have hzK : z ∈ K p := IntermediateField.subset_adjoin _ _ ⟨k, hk⟩
      refine ⟨hzK, ?_⟩
      have hσz_pow : (σ ⟨z, hzK⟩).1 ^ (p ^ k) = 1 := by
        have h1 : (σ ⟨z, hzK⟩) ^ (p ^ k) = 1 := by
          rw [← map_pow]
          have : (⟨z, hzK⟩ : K p) ^ (p ^ k) = 1 := Subtype.ext (by simpa using hk)
          rw [this, map_one]
        exact congrArg Subtype.val h1
      have hconj_z : conjK ⟨z, hzK⟩ = ⟨z, hzK⟩⁻¹ :=
        Subtype.ext (hstar_inv z k hk)
      have hconj_σz : conjK (σ ⟨z, hzK⟩) = (σ ⟨z, hzK⟩)⁻¹ :=
        Subtype.ext (hstar_inv (σ ⟨z, hzK⟩).1 k hσz_pow)
      rw [hconj_z, hconj_σz, map_inv₀]
    obtain ⟨_, hcomm⟩ := hKE hrK
    have hconj_r : conjK rL = rL := Subtype.ext (Complex.conj_ofReal r)
    have hconj_ωr : conjK ωrL = ωrL := by
      rw [← hσ, hcomm, hconj_r]
    have hconj_eq : starRingEnd ℂ (ω * (r : ℂ)) = ω * (r : ℂ) := congrArg Subtype.val hconj_ωr
    rw [map_mul, Complex.conj_ofReal] at hconj_eq
    have hω_conj : starRingEnd ℂ ω = ω :=
      mul_right_cancel₀ (by exact_mod_cast ne_of_gt hr_pos) hconj_eq
    have hω_im : ω.im = 0 := by
      have := congrArg Complex.im hω_conj
      simp at this
      linarith
    have hω_sin : ω.im = Real.sin (2 * Real.pi / (p : ℝ)) := by
      dsimp only [ω]
      rw [show (2 * Real.pi * Complex.I / (p : ℕ) : ℂ) = ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re,
        Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
    have hp3 : 3 ≤ p := by
      have := hp.two_le; omega
    have hpos : 0 < 2 * Real.pi / (p : ℝ) := by positivity
    have hlt : 2 * Real.pi / (p : ℝ) < Real.pi := by
      have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < p)]
      nlinarith
    have hsin_pos : 0 < Real.sin (2 * Real.pi / (p : ℝ)) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
    linarith
  · let ζ : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩
    have hζ2 : ζ ^ 2 = Complex.I := by
      apply Complex.ext
      · simp [ζ, pow_two, Complex.mul_re]
      · simp [ζ, pow_two, Complex.mul_im]
        ring_nf
        norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hζ8 : ζ ^ (2 ^ 3) = 1 := by
      calc ζ ^ (2 ^ 3) = (ζ ^ 2) ^ 4 := by ring
        _ = Complex.I ^ 4 := by rw [hζ2]
        _ = 1 := by norm_num
    have hζK : ζ ∈ K 2 := IntermediateField.subset_adjoin _ _ ⟨3, hζ8⟩
    refine ⟨ζ - ζ ^ 3, (K 2).sub_mem hζK ((K 2).pow_mem hζK 3), ?_⟩
    have hζ3 : ζ ^ 3 = ⟨-(Real.sqrt 2 / 2), Real.sqrt 2 / 2⟩ := by
      rw [show ζ ^ 3 = ζ * ζ ^ 2 by ring, hζ2]
      apply Complex.ext <;> simp [ζ, Complex.mul_re, Complex.mul_im]
    have hx : ζ - ζ ^ 3 = (Real.sqrt 2 : ℂ) := by
      apply Complex.ext
      · simp [ζ, hζ3]
      · simp [ζ, hζ3]
    have hx2 : (ζ - ζ ^ 3) ^ 2 = (2 : ℂ) := by
      rw [hx]
      norm_cast
      exact Real.sq_sqrt (by norm_num)
    exact hx2
