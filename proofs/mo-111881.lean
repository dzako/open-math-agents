import OMAStatements.S_mo_111881

/-!
# Proof of nonextendible automorphisms of arbitrarily high jet order (`mo-111881`)

We identify `Ambient = ℚ[[x, y, z]] / (x - z²)` with `CoordinateSeries = ℚ[[z, y]]`
via `piBar` (`x ↦ z²`, `y ↦ y`, `z ↦ z`) and `iotaBar` (`z ↦ z`, `y ↦ y`), proving
`f - ι(π f) ∈ relationIdeal` by explicit power-series division by `x - z²`.
This gives both `Ambient ≃+* CoordinateSeries` and injectivity of `coordinates`.
For any `N : ℕ`, taking the shear `α : (x, y) ↦ (x + y^(2N+1), y)`, `α a - a`
is divisible by `y^(N+1)` and hence lies in `(maximalIdeal CoordinateSeries)^(N+1)`,
whereas any ring extension `β` of `α` to `Ambient` yields `(β z)² = z² + y^(2N+1)`,
whose `z = 0` specialization in `ℚ[[y]]` has odd lowest degree, impossible for a square.
-/

namespace OMA.P_mo_111881

open OMA.S_mo_111881

private noncomputable def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

private noncomputable def exp2 (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp]
private lemma exp3_apply_0 (a b c : ℕ) : exp3 a b c 0 = a := by simp [exp3]

@[simp]
private lemma exp3_apply_1 (a b c : ℕ) : exp3 a b c 1 = b := by simp [exp3]

@[simp]
private lemma exp3_apply_2 (a b c : ℕ) : exp3 a b c 2 = c := by simp [exp3]

private lemma exp3_eq (e : Fin 3 →₀ ℕ) : e = exp3 (e 0) (e 1) (e 2) := by
  ext i; fin_cases i <;> simp [exp3]

@[simp]
private lemma exp2_apply_0 (a b : ℕ) : exp2 a b 0 = a := by simp [exp2]

@[simp]
private lemma exp2_apply_1 (a b : ℕ) : exp2 a b 1 = b := by simp [exp2]

private lemma exp2_eq (e : Fin 2 →₀ ℕ) : e = exp2 (e 0) (e 1) := by
  ext i; fin_cases i <;> simp [exp2]

private lemma X_pow_eq_monomial {σ : Type*} [DecidableEq σ] (i : σ) (n : ℕ) :
    (MvPowerSeries.X i : MvPowerSeries σ ℚ) ^ n = MvPowerSeries.monomial (Finsupp.single i n) 1 := by
  have hX : (MvPowerSeries.X i : MvPowerSeries σ ℚ) = MvPowerSeries.monomial (Finsupp.single i 1) 1 := rfl
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, hX, MvPowerSeries.monomial_mul_monomial, Finsupp.single_add, one_mul]

private lemma coeff_X_pow_prod3 (a b c : ℕ) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e
        ((MvPowerSeries.X (0 : Fin 3) : AmbientSeries) ^ a *
          MvPowerSeries.X 1 ^ b * MvPowerSeries.X 2 ^ c) =
      if e = exp3 a b c then 1 else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    MvPowerSeries.monomial_mul_monomial, MvPowerSeries.monomial_mul_monomial,
    one_mul, one_mul, MvPowerSeries.coeff_monomial]
  have hexp : ((Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b) + Finsupp.single 2 c) =
      exp3 a b c := rfl
  rw [hexp]

private lemma coeff_X_pow_prod2 (a b : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e
        ((MvPowerSeries.X (0 : Fin 2) : CoordinateSeries) ^ a * MvPowerSeries.X 1 ^ b) =
      if e = exp2 a b then 1 else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, MvPowerSeries.monomial_mul_monomial,
    one_mul, MvPowerSeries.coeff_monomial]
  have hexp : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = exp2 a b := rfl
  rw [hexp]

private noncomputable def aPi : Fin 3 → CoordinateSeries :=
  ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1, MvPowerSeries.X 0]

private lemma haPi : MvPowerSeries.HasSubst aPi := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_
  fin_cases i <;> simp [aPi]

private noncomputable def piHom : AmbientSeries →ₐ[ℚ] CoordinateSeries :=
  MvPowerSeries.substAlgHom haPi

private lemma piHom_apply (f : AmbientSeries) : piHom f = MvPowerSeries.subst aPi f :=
  MvPowerSeries.substAlgHom_apply haPi f

private noncomputable def aIota : Fin 2 → AmbientSeries :=
  ![MvPowerSeries.X 2, MvPowerSeries.X 1]

private lemma haIota : MvPowerSeries.HasSubst aIota := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_
  fin_cases i <;> simp [aIota]

private noncomputable def iotaHom : CoordinateSeries →ₐ[ℚ] AmbientSeries :=
  MvPowerSeries.substAlgHom haIota

private lemma iotaHom_apply (g : CoordinateSeries) : iotaHom g = MvPowerSeries.subst aIota g :=
  MvPowerSeries.substAlgHom_apply haIota g

private lemma fin3_prod_aPi (d : Fin 3 →₀ ℕ) :
    d.prod (fun s k => aPi s ^ k) =
      (MvPowerSeries.X (0 : Fin 2) : CoordinateSeries) ^ (2 * d 0 + d 2) *
        MvPowerSeries.X 1 ^ d 1 := by
  have h : d.prod (fun s k => aPi s ^ k) = ∏ s : Fin 3, aPi s ^ d s :=
    Finsupp.prod_fintype d (fun s k => aPi s ^ k) (fun _ => pow_zero _)
  rw [h, Fin.prod_univ_three]
  simp only [aPi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  rw [← pow_mul, pow_add]
  ring

private lemma fin2_prod_aIota (d : Fin 2 →₀ ℕ) :
    d.prod (fun s k => aIota s ^ k) =
      (MvPowerSeries.X (0 : Fin 3) : AmbientSeries) ^ 0 *
        MvPowerSeries.X 1 ^ d 1 * MvPowerSeries.X 2 ^ d 0 := by
  have h : d.prod (fun s k => aIota s ^ k) = ∏ s : Fin 2, aIota s ^ d s :=
    Finsupp.prod_fintype d (fun s k => aIota s ^ k) (fun _ => pow_zero _)
  rw [h, Fin.prod_univ_two]
  simp only [aIota, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [pow_zero, one_mul, mul_comm]

private lemma coeff_piHom (f : AmbientSeries) (a b : ℕ) :
    MvPowerSeries.coeff (exp2 a b) (piHom f) =
      ∑ t ∈ Finset.range (a / 2 + 1), MvPowerSeries.coeff (exp3 t b (a - 2 * t)) f := by
  rw [piHom_apply, MvPowerSeries.coeff_subst haPi f (exp2 a b)]
  simp only [fin3_prod_aPi, coeff_X_pow_prod2, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [finsum_eq_sum_of_support_subset _
    (s := (Finset.range (a / 2 + 1)).image (fun t => exp3 t b (a - 2 * t)))]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have hle : 2 * t ≤ a := by
        have ht' := Finset.mem_range.mp ht
        omega
      have heq : exp2 a b = exp2 (2 * t + (a - 2 * t)) b := by
        ext i; fin_cases i <;> simp [exp2]; omega
      simp only [exp3_apply_0, exp3_apply_1, exp3_apply_2]
      rw [if_pos heq]
    · intro x _ y _ hxy
      have h0 := congrArg (fun u => u 0) hxy
      simpa using h0
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_image]
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hd
    rcases hd with ⟨heq, _⟩
    have h0 : 2 * d 0 + d 2 = a := by
      have := congrArg (fun u => u 0) heq
      simpa using this.symm
    have h1 : d 1 = b := by
      have := congrArg (fun u => u 1) heq
      simpa using this.symm
    refine ⟨d 0, Finset.mem_range.mpr (by omega), ?_⟩
    ext i; fin_cases i
    · simp
    · simp [h1]
    · simp; omega

private lemma coeff_iotaHom (g : CoordinateSeries) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (iotaHom g) =
      if e 0 = 0 then MvPowerSeries.coeff (exp2 (e 2) (e 1)) g else 0 := by
  rw [iotaHom_apply, MvPowerSeries.coeff_subst haIota g e]
  simp only [fin2_prod_aIota, coeff_X_pow_prod3, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h0 : e 0 = 0
  · simp only [h0, ↓reduceIte]
    have hsingle : ∀ d : Fin 2 →₀ ℕ, d ≠ exp2 (e 2) (e 1) →
        (if e = exp3 0 (d 1) (d 0) then MvPowerSeries.coeff d g else 0) = 0 := by
      intro d hd
      rw [if_neg]
      intro he
      apply hd
      ext i; fin_cases i
      · have := congrArg (fun u => u 2) he; simpa using this.symm
      · have := congrArg (fun u => u 1) he; simpa using this.symm
    rw [finsum_eq_single _ (exp2 (e 2) (e 1)) hsingle]
    have he : e = exp3 0 (exp2 (e 2) (e 1) 1) (exp2 (e 2) (e 1) 0) := by
      ext i; fin_cases i <;> simp [h0]
    rw [if_pos he]
  · simp only [h0, ↓reduceIte]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    rw [if_neg]
    intro he
    apply h0
    have := congrArg (fun u => u 0) he
    simpa using this

private lemma piHom_iotaHom (g : CoordinateSeries) : piHom (iotaHom g) = g := by
  ext e
  rw [exp2_eq e, coeff_piHom]
  have hsingle : ∀ t ∈ Finset.range (e 0 / 2 + 1), t ≠ 0 →
      MvPowerSeries.coeff (exp3 t (e 1) (e 0 - 2 * t)) (iotaHom g) = 0 := by
    intro t _ ht
    rw [coeff_iotaHom, if_neg]
    simpa using ht
  rw [Finset.sum_eq_single 0 hsingle (by simp)]
  rw [coeff_iotaHom, if_pos (by simp)]
  have hexp : exp2 (exp3 0 (e 1) (e 0 - 2 * 0) 2) (exp3 0 (e 1) (e 0 - 2 * 0) 1) = exp2 (e 0) (e 1) := by
    ext i; fin_cases i <;> simp
  rw [hexp]

private noncomputable def piBar : Ambient →ₐ[ℚ] CoordinateSeries :=
  Ideal.Quotient.liftₐ relationIdeal piHom (by
    intro x hx
    rw [relationIdeal, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    rw [map_mul, map_sub, map_pow]
    have h0 : piHom (MvPowerSeries.X (0 : Fin 3)) = MvPowerSeries.X (0 : Fin 2) ^ 2 := by
      rw [piHom, MvPowerSeries.substAlgHom_X]
      simp [aPi]
    have h2 : piHom (MvPowerSeries.X (2 : Fin 3)) = MvPowerSeries.X (0 : Fin 2) := by
      rw [piHom, MvPowerSeries.substAlgHom_X]
      simp [aPi]
    rw [h0, h2, sub_self, zero_mul])

private noncomputable def iotaBar : CoordinateSeries →ₐ[ℚ] Ambient :=
  (Ideal.Quotient.mkₐ ℚ relationIdeal).comp iotaHom

private lemma piBar_iotaBar (g : CoordinateSeries) : piBar (iotaBar g) = g := by
  change piHom (iotaHom g) = g
  exact piHom_iotaHom g

private lemma coeff_X0_mul (q : AmbientSeries) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X (0 : Fin 3) * q) =
      if 0 < e 0 then MvPowerSeries.coeff (exp3 (e 0 - 1) (e 1) (e 2)) q else 0 := by
  have hX : (MvPowerSeries.X (0 : Fin 3) : AmbientSeries) =
      MvPowerSeries.monomial (Finsupp.single 0 1) 1 := rfl
  rw [hX, MvPowerSeries.coeff_monomial_mul]
  by_cases h : Finsupp.single (0 : Fin 3) 1 ≤ e
  · have hpos : 0 < e 0 := by
      have := h 0
      simp at this
      omega
    have hexp : e - Finsupp.single (0 : Fin 3) 1 = exp3 (e 0 - 1) (e 1) (e 2) := by
      ext i; fin_cases i <;> simp [exp3, Finsupp.tsub_apply]
    rw [if_pos h, if_pos hpos, one_mul, hexp]
  · have hnpos : ¬ 0 < e 0 := by
      intro hp
      apply h
      intro i
      fin_cases i
      · simp; omega
      · simp
      · simp
    rw [if_neg h, if_neg hnpos]

private lemma coeff_X2_sq_mul (q : AmbientSeries) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (MvPowerSeries.X (2 : Fin 3) ^ 2 * q) =
      if 2 ≤ e 2 then MvPowerSeries.coeff (exp3 (e 0) (e 1) (e 2 - 2)) q else 0 := by
  have hX : (MvPowerSeries.X (2 : Fin 3) : AmbientSeries) ^ 2 =
      MvPowerSeries.monomial (Finsupp.single 2 2) 1 := X_pow_eq_monomial 2 2
  rw [hX, MvPowerSeries.coeff_monomial_mul]
  by_cases h : Finsupp.single (2 : Fin 3) 2 ≤ e
  · have hle : 2 ≤ e 2 := by
      have := h 2
      simp at this
      exact this
    have hexp : e - Finsupp.single (2 : Fin 3) 2 = exp3 (e 0) (e 1) (e 2 - 2) := by
      ext i; fin_cases i <;> simp [exp3, Finsupp.tsub_apply]
    rw [if_pos h, if_pos hle, one_mul, hexp]
  · have hnle : ¬ 2 ≤ e 2 := by
      intro hl
      apply h
      intro i
      fin_cases i
      · simp
      · simp
      · simp; exact hl
    rw [if_neg h, if_neg hnle]

private lemma sub_iota_pi_mem (f : AmbientSeries) : f - iotaHom (piHom f) ∈ relationIdeal := by
  let q : AmbientSeries := fun e =>
    ∑ t ∈ Finset.range (e 2 / 2 + 1), MvPowerSeries.coeff (exp3 (e 0 + 1 + t) (e 1) (e 2 - 2 * t)) f
  have hq : ∀ e, MvPowerSeries.coeff e q =
      ∑ t ∈ Finset.range (e 2 / 2 + 1), MvPowerSeries.coeff (exp3 (e 0 + 1 + t) (e 1) (e 2 - 2 * t)) f :=
    fun _ => rfl
  rw [relationIdeal, Ideal.mem_span_singleton]
  refine ⟨q, ?_⟩
  ext e
  rw [map_sub, sub_mul, map_sub, coeff_X0_mul, coeff_X2_sq_mul, coeff_iotaHom]
  simp only [hq, exp3_apply_0, exp3_apply_1, exp3_apply_2]
  by_cases h0 : e 0 = 0
  · rw [if_pos h0, if_neg (by omega), zero_sub, coeff_piHom]
    by_cases h2 : 2 ≤ e 2
    · rw [if_pos h2, Finset.sum_range_succ']
      simp only [Nat.mul_zero, Nat.sub_zero]
      have hexp : ∀ t, exp3 (t + 1) (e 1) (e 2 - 2 * (t + 1)) =
          exp3 (0 + 1 + t) (e 1) (e 2 - 2 - 2 * t) := fun t => by
        ext i; fin_cases i <;> simp <;> omega
      have hshift : ∑ x ∈ Finset.range (e 2 / 2),
          MvPowerSeries.coeff (exp3 (x + 1) (e 1) (e 2 - 2 * (x + 1))) f =
          ∑ t ∈ Finset.range ((e 2 - 2) / 2 + 1),
            MvPowerSeries.coeff (exp3 (0 + 1 + t) (e 1) (e 2 - 2 - 2 * t)) f := by
        have hr : e 2 / 2 = (e 2 - 2) / 2 + 1 := by omega
        rw [hr]
        simp_rw [hexp]
      rw [hshift]
      have h0e : exp3 0 (e 1) (e 2) = e := by rw [← h0, ← exp3_eq e]
      rw [h0e]
      simp only [h0, zero_add, add_zero]
      ring
    · rw [if_neg h2]
      have hr : e 2 / 2 + 1 = 1 := by omega
      rw [hr, Finset.sum_range_one]
      simp only [Nat.mul_zero, Nat.sub_zero]
      have h0e : exp3 0 (e 1) (e 2) = e := by rw [← h0, ← exp3_eq e]
      rw [h0e]
      ring
  · have hpos : 0 < e 0 := Nat.pos_of_ne_zero h0
    rw [if_neg h0, if_pos hpos, sub_zero, Finset.sum_range_succ']
    simp only [Nat.mul_zero, Nat.sub_zero]
    have hhead : exp3 (e 0 - 1 + 1 + 0) (e 1) (e 2) = e := by
      ext i; fin_cases i <;> simp <;> omega
    rw [hhead]
    by_cases h2 : 2 ≤ e 2
    · rw [if_pos h2]
      have hexp : ∀ t, exp3 (e 0 - 1 + 1 + (t + 1)) (e 1) (e 2 - 2 * (t + 1)) =
          exp3 (e 0 + 1 + t) (e 1) (e 2 - 2 - 2 * t) := fun t => by
        ext i; fin_cases i <;> simp <;> omega
      have hshift : ∑ x ∈ Finset.range (e 2 / 2),
          MvPowerSeries.coeff (exp3 (e 0 - 1 + 1 + (x + 1)) (e 1) (e 2 - 2 * (x + 1))) f =
          ∑ t ∈ Finset.range ((e 2 - 2) / 2 + 1),
            MvPowerSeries.coeff (exp3 (e 0 + 1 + t) (e 1) (e 2 - 2 - 2 * t)) f := by
        have hr : e 2 / 2 = (e 2 - 2) / 2 + 1 := by omega
        rw [hr]
        simp_rw [hexp]
      rw [hshift]
      ring
    · rw [if_neg h2]
      have hr : e 2 / 2 = 0 := by omega
      rw [hr, Finset.sum_range_zero]
      ring

private lemma iotaBar_piBar (x : Ambient) : iotaBar (piBar x) = x := by
  rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
  change Ideal.Quotient.mk relationIdeal (iotaHom (piHom f)) = Ideal.Quotient.mk relationIdeal f
  symm
  exact Ideal.Quotient.eq.mpr (sub_iota_pi_mem f)

private noncomputable def ambientEquiv : Ambient ≃+* CoordinateSeries where
  toFun := piBar
  invFun := iotaBar
  left_inv := iotaBar_piBar
  right_inv := piBar_iotaBar
  map_mul' := map_mul piBar
  map_add' := map_add piBar

private lemma coeff_rename_castLE_ne_zero (g : CoordinateSeries) (d : Fin 3 →₀ ℕ) (hd : d 2 ≠ 0) :
    MvPowerSeries.coeff d (MvPowerSeries.rename (Fin.castLE (by decide : 2 ≤ 3)) g) = 0 := by
  apply MvPowerSeries.coeff_rename_eq_zero
  rintro ⟨u, hu⟩
  apply hd
  have h2 : (Finsupp.mapDomain (Fin.castLE (by decide : 2 ≤ 3)) u) 2 = 0 := by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    fin_cases j <;> simp at hj
  rw [← hu]
  exact h2

private lemma coeff_rename_castLE_mapDomain (g : CoordinateSeries) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain (Fin.castLE (by decide : 2 ≤ 3)) e)
      (MvPowerSeries.rename (Fin.castLE (by decide : 2 ≤ 3)) g) = MvPowerSeries.coeff e g := by
  rw [MvPowerSeries.coeff_rename]
  refine Finset.sum_eq_single e (fun d hd hne => ?_) (fun hnot => ?_)
  · exfalso
    rw [Set.Finite.mem_toFinset] at hd
    exact hne (Finsupp.mapDomain_injective (Fin.castLE_injective _) hd)
  · exfalso
    apply hnot
    rw [Set.Finite.mem_toFinset]
    rfl

private lemma coordinates_injective : Function.Injective coordinates := by
  intro g₁ g₂ hg
  have hpi : piBar (coordinates g₁) = piBar (coordinates g₂) := congrArg piBar hg
  ext e
  have coeff_comp : ∀ g : CoordinateSeries,
      MvPowerSeries.coeff (exp2 (2 * e 0) (e 1)) (piBar (coordinates g)) =
        MvPowerSeries.coeff e g := by
    intro g
    change MvPowerSeries.coeff (exp2 (2 * e 0) (e 1))
      (piHom (MvPowerSeries.rename (Fin.castLE (by decide : 2 ≤ 3)) g)) = _
    rw [coeff_piHom]
    have hsingle : ∀ t ∈ Finset.range (2 * e 0 / 2 + 1), t ≠ e 0 →
        MvPowerSeries.coeff (exp3 t (e 1) (2 * e 0 - 2 * t))
          (MvPowerSeries.rename (Fin.castLE (by decide : 2 ≤ 3)) g) = 0 := by
      intro t ht hne
      apply coeff_rename_castLE_ne_zero
      have hle : t ≤ e 0 := by
        have ht' := Finset.mem_range.mp ht
        omega
      simp only [exp3_apply_2]
      omega
    rw [Finset.sum_eq_single (e 0) hsingle (fun hnot => False.elim (hnot (Finset.mem_range.mpr (by omega))))]
    have hzero : 2 * e 0 - 2 * e 0 = 0 := by omega
    rw [hzero]
    have hexp : exp3 (e 0) (e 1) 0 = Finsupp.mapDomain (Fin.castLE (by decide : 2 ≤ 3)) e := by
      have h0 : Fin.castLE (by decide : 2 ≤ 3) 0 = 0 := rfl
      have h1 : Fin.castLE (by decide : 2 ≤ 3) 1 = 1 := rfl
      ext i
      fin_cases i
      · change exp3 (e 0) (e 1) 0 0 = Finsupp.mapDomain (Fin.castLE (by decide : 2 ≤ 3)) e 0
        rw [exp3_apply_0, ← h0, Finsupp.mapDomain_apply (Fin.castLE_injective _)]
      · change exp3 (e 0) (e 1) 0 1 = Finsupp.mapDomain (Fin.castLE (by decide : 2 ≤ 3)) e 1
        rw [exp3_apply_1, ← h1, Finsupp.mapDomain_apply (Fin.castLE_injective _)]
      · change exp3 (e 0) (e 1) 0 2 = Finsupp.mapDomain (Fin.castLE (by decide : 2 ≤ 3)) e 2
        rw [exp3_apply_2]
        symm
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨j, hj⟩
        fin_cases j <;> simp at hj
    rw [hexp, coeff_rename_castLE_mapDomain]
  rw [← coeff_comp g₁, ← coeff_comp g₂, hpi]

private noncomputable def aShear (N : ℕ) (c : ℚ) : Fin 2 → CoordinateSeries :=
  ![MvPowerSeries.X 0 + c • MvPowerSeries.X 1 ^ (2 * N + 1), MvPowerSeries.X 1]

private lemma aShear_0 (N : ℕ) (c : ℚ) :
    aShear N c 0 = MvPowerSeries.X 0 + c • MvPowerSeries.X 1 ^ (2 * N + 1) := rfl

private lemma aShear_1 (N : ℕ) (c : ℚ) : aShear N c 1 = MvPowerSeries.X 1 := rfl

private lemma haShear (N : ℕ) (c : ℚ) : MvPowerSeries.HasSubst (aShear N c) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_
  fin_cases i
  · simp [aShear, pow_succ]
  · simp [aShear]

private noncomputable def shearHom (N : ℕ) (c : ℚ) : CoordinateSeries →ₐ[ℚ] CoordinateSeries :=
  MvPowerSeries.substAlgHom (haShear N c)

private lemma substAlgHom_X_id :
    (MvPowerSeries.substAlgHom
        (MvPowerSeries.hasSubst_of_constantCoeff_zero
          (fun i : Fin 2 => by simp : ∀ i : Fin 2, MvPowerSeries.constantCoeff (MvPowerSeries.X i : CoordinateSeries) = 0))) =
      AlgHom.id ℚ CoordinateSeries := by
  ext f e
  have hX : MvPowerSeries.HasSubst (fun i : Fin 2 => (MvPowerSeries.X i : CoordinateSeries)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp
  rw [AlgHom.id_apply, MvPowerSeries.substAlgHom_apply, MvPowerSeries.coeff_subst hX]
  have hprod : ∀ d : Fin 2 →₀ ℕ,
      d.prod (fun s k => (MvPowerSeries.X s : CoordinateSeries) ^ k) =
        MvPowerSeries.monomial d 1 := by
    intro d
    have h : d.prod (fun s k => (MvPowerSeries.X s : CoordinateSeries) ^ k) =
        ∏ s : Fin 2, (MvPowerSeries.X s : CoordinateSeries) ^ d s :=
      Finsupp.prod_fintype d (fun s k => (MvPowerSeries.X s : CoordinateSeries) ^ k) (fun _ => pow_zero _)
    have hexp : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) = d := (exp2_eq d).symm
    rw [h, Fin.prod_univ_two, X_pow_eq_monomial, X_pow_eq_monomial,
      MvPowerSeries.monomial_mul_monomial, one_mul, hexp]
  simp_rw [hprod, MvPowerSeries.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [finsum_eq_single _ e (fun d hd => if_neg hd.symm), if_pos rfl]

private lemma shearHom_comp (N : ℕ) (c₁ c₂ : ℚ) (g : CoordinateSeries) :
    shearHom N c₁ (shearHom N c₂ g) = shearHom N (c₁ + c₂) g := by
  change (AlgHom.restrictScalars ℚ (MvPowerSeries.substAlgHom (haShear N c₁))).comp
    (MvPowerSeries.substAlgHom (haShear N c₂)) g = MvPowerSeries.substAlgHom (haShear N (c₁ + c₂)) g
  have hcomp :
      ((AlgHom.restrictScalars ℚ (MvPowerSeries.substAlgHom (haShear N c₁))).comp
        (MvPowerSeries.substAlgHom (haShear N c₂))) =
      MvPowerSeries.substAlgHom (haShear N (c₁ + c₂)) := by
    rw [MvPowerSeries.substAlgHom_comp_substAlgHom (haShear N c₂) (haShear N c₁)]
    congr 1
    funext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> rw [h]
    · rw [aShear_0, map_add, map_smul, map_pow, MvPowerSeries.substAlgHom_X,
        MvPowerSeries.substAlgHom_X, aShear_0, aShear_1, aShear_0 N (c₁ + c₂),
        add_smul, add_assoc, add_comm (c₁ • _)]
    · rw [aShear_1, MvPowerSeries.substAlgHom_X, aShear_1]
      rfl
  rw [hcomp]

private lemma shearHom_zero (N : ℕ) (g : CoordinateSeries) : shearHom N 0 g = g := by
  have h0 : aShear N 0 = fun i : Fin 2 => (MvPowerSeries.X i : CoordinateSeries) := by
    funext i; fin_cases i <;> simp [aShear]
  have hcomp : shearHom N 0 = AlgHom.id ℚ CoordinateSeries := by
    rw [← substAlgHom_X_id]
    simp only [shearHom, h0]
  rw [hcomp, AlgHom.id_apply]

private noncomputable def shearEquiv (N : ℕ) : CoordinateSeries ≃+* CoordinateSeries where
  toFun := shearHom N 1
  invFun := shearHom N (-1)
  left_inv g := by rw [shearHom_comp, neg_add_cancel, shearHom_zero]
  right_inv g := by rw [shearHom_comp, add_neg_cancel, shearHom_zero]
  map_mul' := map_mul (shearHom N 1)
  map_add' := map_add (shearHom N 1)

private lemma coeff_shear_pow (N : ℕ) (m e : Fin 2 →₀ ℕ) (he : e 1 < 2 * N + 1) :
    MvPowerSeries.coeff e (m.prod (fun s k => aShear N 1 s ^ k)) =
      if m = e then 1 else 0 := by
  have h : m.prod (fun s k => aShear N 1 s ^ k) = ∏ s : Fin 2, aShear N 1 s ^ m s :=
    Finsupp.prod_fintype m (fun s k => aShear N 1 s ^ k) (fun _ => pow_zero _)
  rw [h, Fin.prod_univ_two, aShear_0, aShear_1, one_smul]
  rw [add_pow, Finset.sum_mul, map_sum]
  have hsum : ∀ k ∈ Finset.range (m 0 + 1), k ≠ m 0 →
      MvPowerSeries.coeff e
        ((MvPowerSeries.X 0 : CoordinateSeries) ^ k *
          (MvPowerSeries.X 1 ^ (2 * N + 1)) ^ (m 0 - k) *
          (↑((m 0).choose k) : CoordinateSeries) * MvPowerSeries.X 1 ^ m 1) = 0 := by
    intro k hk hne
    have hlt : k < m 0 := by
      have hk' := Finset.mem_range.mp hk
      omega
    have hre : (MvPowerSeries.X 0 : CoordinateSeries) ^ k *
        (MvPowerSeries.X 1 ^ (2 * N + 1)) ^ (m 0 - k) *
        (↑((m 0).choose k) : CoordinateSeries) * MvPowerSeries.X 1 ^ m 1 =
        ((m 0).choose k : ℚ) • ((MvPowerSeries.X 0 : CoordinateSeries) ^ k *
          MvPowerSeries.X 1 ^ ((2 * N + 1) * (m 0 - k) + m 1)) := by
      rw [← pow_mul, pow_add, Algebra.smul_def, map_natCast]
      ring
    rw [hre, map_smul, coeff_X_pow_prod2]
    have hneq : e ≠ exp2 k ((2 * N + 1) * (m 0 - k) + m 1) := by
      intro heq
      have h1 := congrArg (fun u => u 1) heq
      simp only [exp2_apply_1] at h1
      have hpos : 1 ≤ m 0 - k := by omega
      have hge : 2 * N + 1 ≤ (2 * N + 1) * (m 0 - k) := Nat.le_mul_of_pos_right _ hpos
      omega
    simp [hneq]
  rw [Finset.sum_eq_single (m 0) hsum (fun hnot => False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))))]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
  rw [coeff_X_pow_prod2]
  have hme : e = exp2 (m 0) (m 1) ↔ m = e := by
    rw [← exp2_eq m]
    exact eq_comm
  by_cases h1 : e = exp2 (m 0) (m 1)
  · rw [if_pos h1, if_pos (hme.mp h1)]
  · rw [if_neg h1, if_neg (fun hm => h1 (hme.mpr hm))]

private lemma shear_sub_mem_maximalIdeal_pow (N : ℕ) (a : CoordinateSeries) :
    shearEquiv N a - a ∈ (IsLocalRing.maximalIdeal CoordinateSeries) ^ (N + 1) := by
  have hcoeff : ∀ e : Fin 2 →₀ ℕ, e 1 < N + 1 →
      MvPowerSeries.coeff e (shearEquiv N a - a) = 0 := by
    intro e he
    rw [map_sub]
    have he' : e 1 < 2 * N + 1 := by omega
    have hsub : shearEquiv N a = MvPowerSeries.subst (aShear N 1) a :=
      MvPowerSeries.substAlgHom_apply (haShear N 1) a
    rw [hsub, MvPowerSeries.coeff_subst (haShear N 1) a e]
    have hrewrite : ∀ m : Fin 2 →₀ ℕ,
        (MvPowerSeries.coeff m) a • (MvPowerSeries.coeff e) (m.prod fun s k => aShear N 1 s ^ k) =
          if m = e then MvPowerSeries.coeff e a else 0 := by
      intro m
      rw [coeff_shear_pow N m e he', smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with hme
      · rw [hme]
      · rfl
    simp_rw [hrewrite]
    rw [finsum_eq_single _ e (fun m hm => if_neg hm), if_pos rfl, sub_self]
  let q : CoordinateSeries := fun e => MvPowerSeries.coeff (e + Finsupp.single 1 (N + 1)) (shearEquiv N a - a)
  have hdiv : shearEquiv N a - a = MvPowerSeries.X (1 : Fin 2) ^ (N + 1) * q := by
    ext e
    rw [X_pow_eq_monomial, MvPowerSeries.coeff_monomial_mul, one_mul]
    by_cases hle : Finsupp.single (1 : Fin 2) (N + 1) ≤ e
    · rw [if_pos hle]
      have hsub : (e - Finsupp.single 1 (N + 1)) + Finsupp.single 1 (N + 1) = e := tsub_add_cancel_of_le hle
      change MvPowerSeries.coeff e (shearEquiv N a - a) =
        MvPowerSeries.coeff ((e - Finsupp.single 1 (N + 1)) + Finsupp.single 1 (N + 1)) (shearEquiv N a - a)
      rw [hsub]
    · rw [if_neg hle]
      apply hcoeff
      by_contra hge
      apply hle
      intro i
      fin_cases i
      · simp
      · simp; omega
  have hx1 : MvPowerSeries.X (1 : Fin 2) ∈ IsLocalRing.maximalIdeal CoordinateSeries := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    simp
  rw [hdiv]
  exact Ideal.mul_mem_right q _ (Ideal.pow_mem_pow hx1 (N + 1))

private noncomputable def aDropZ : Fin 2 → MvPowerSeries (Fin 1) ℚ :=
  ![0, MvPowerSeries.X 0]

private lemma haDropZ : MvPowerSeries.HasSubst aDropZ := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_
  fin_cases i <;> simp [aDropZ]

private noncomputable def dropZ : CoordinateSeries →ₐ[ℚ] MvPowerSeries (Fin 1) ℚ :=
  MvPowerSeries.substAlgHom haDropZ

private lemma dropZ_X0 : dropZ (MvPowerSeries.X (0 : Fin 2)) = 0 := by
  rw [dropZ, MvPowerSeries.substAlgHom_X]
  rfl

private lemma dropZ_X1 : dropZ (MvPowerSeries.X (1 : Fin 2)) = MvPowerSeries.X 0 := by
  rw [dropZ, MvPowerSeries.substAlgHom_X]
  rfl

private lemma no_sqrt_odd_X_pow (N : ℕ) (g : MvPowerSeries (Fin 1) ℚ) :
    g ^ 2 ≠ MvPowerSeries.X 0 ^ (2 * N + 1) := by
  intro hsq
  by_cases hg : g = 0
  · rw [hg, zero_pow (by decide : 2 ≠ 0)] at hsq
    have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (2 * N + 1))) hsq
    rw [X_pow_eq_monomial, MvPowerSeries.coeff_monomial, map_zero, if_pos rfl] at hcoeff
    exact one_ne_zero hcoeff.symm
  · have hex : ∃ k : ℕ, MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) g ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hg
      ext e
      have he : e = Finsupp.single (0 : Fin 1) (e 0) :=
        Finsupp.ext fun i => by fin_cases i; simp
      rw [he]
      exact hnone (e 0)
    classical
    let m := Nat.find hex
    have hm : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) m) g ≠ 0 := Nat.find_spec hex
    have hlt : ∀ j < m, MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) j) g = 0 :=
      fun j hj => not_not.mp (Nat.find_min hex hj)
    have h2m : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (2 * m)) (g ^ 2) =
        MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) m) g *
          MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) m) g := by
      rw [sq, MvPowerSeries.coeff_mul]
      have hsingle_eq : Finsupp.single (0 : Fin 1) (2 * m) =
          Finsupp.single (0 : Fin 1) m + Finsupp.single (0 : Fin 1) m :=
        Finsupp.ext fun i => by fin_cases i; simp; omega
      rw [Finset.sum_eq_single (Finsupp.single 0 m, Finsupp.single 0 m)]
      · intro p hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hsum0 : p.1 0 + p.2 0 = 2 * m := by
          have := congrArg (fun u => u 0) hp
          simpa using this
        have hp1_eq : p.1 = Finsupp.single 0 (p.1 0) := Finsupp.ext fun i => by fin_cases i; simp
        have hp2_eq : p.2 = Finsupp.single 0 (p.2 0) := Finsupp.ext fun i => by fin_cases i; simp
        have hneq0 : p.1 0 ≠ m := by
          intro h1
          apply hne
          ext
          · rw [hp1_eq, h1]
          · rw [hp2_eq, show p.2 0 = m by omega]
        by_cases hp1 : p.1 0 < m
        · rw [hp1_eq, hlt (p.1 0) hp1, zero_mul]
        · have hp2 : p.2 0 < m := by omega
          rw [hp2_eq, hlt (p.2 0) hp2, mul_zero]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        exact hsingle_eq.symm
    have hne0 : MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) (2 * m))
        (MvPowerSeries.X (0 : Fin 1) ^ (2 * N + 1) : MvPowerSeries (Fin 1) ℚ) ≠ 0 := by
      rw [← hsq, h2m]
      exact mul_ne_zero hm hm
    rw [X_pow_eq_monomial, MvPowerSeries.coeff_monomial] at hne0
    split_ifs at hne0 with heq
    · have h0 := congrArg (fun u => u 0) heq
      simp at h0
      omega
    · exact hne0 rfl

private lemma shear_not_extendable (N : ℕ) :
    ¬ ∃ β : Ambient ≃+* Ambient, ∀ a : CoordinateSeries,
      β (coordinates a) = coordinates (shearEquiv N a) := by
  rintro ⟨β, hβ⟩
  let w : CoordinateSeries := piBar (β (iotaBar (MvPowerSeries.X 0)))
  have hcoordX0 : coordinates (MvPowerSeries.X (0 : Fin 2)) = iotaBar (MvPowerSeries.X (0 : Fin 2) ^ 2) := by
    change Ideal.Quotient.mk relationIdeal (MvPowerSeries.rename (Fin.castLE (by decide : 2 ≤ 3)) (MvPowerSeries.X 0)) =
      Ideal.Quotient.mk relationIdeal (iotaHom (MvPowerSeries.X (0 : Fin 2) ^ 2))
    rw [MvPowerSeries.rename_X]
    have h0 : Fin.castLE (by decide : 2 ≤ 3) 0 = 0 := rfl
    rw [h0, map_pow]
    have hX2 : iotaHom (MvPowerSeries.X (0 : Fin 2)) = MvPowerSeries.X (2 : Fin 3) := by
      rw [iotaHom, MvPowerSeries.substAlgHom_X]
      rfl
    rw [hX2]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hw2 : w ^ 2 = MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ (2 * N + 1) := by
    calc
      w ^ 2 = piBar (β (iotaBar (MvPowerSeries.X 0 ^ 2))) := by
        simp [w, map_pow]
      _ = piBar (β (coordinates (MvPowerSeries.X 0))) := by rw [← hcoordX0]
      _ = piBar (coordinates (shearEquiv N (MvPowerSeries.X 0))) := by rw [hβ]
      _ = piBar (coordinates (MvPowerSeries.X 0 + MvPowerSeries.X 1 ^ (2 * N + 1))) := by
        have hsheared : shearEquiv N (MvPowerSeries.X 0) = MvPowerSeries.X 0 + MvPowerSeries.X 1 ^ (2 * N + 1) := by
          change MvPowerSeries.substAlgHom (haShear N 1) (MvPowerSeries.X 0) = _
          rw [MvPowerSeries.substAlgHom_X]
          simp [aShear]
        rw [hsheared]
      _ = MvPowerSeries.X 0 ^ 2 + MvPowerSeries.X 1 ^ (2 * N + 1) := by
        simp only [map_add, map_pow]
        have hc0 : piBar (coordinates (MvPowerSeries.X (0 : Fin 2))) = MvPowerSeries.X (0 : Fin 2) ^ 2 := by
          change piHom (MvPowerSeries.rename (Fin.castLE (by decide : 2 ≤ 3)) (MvPowerSeries.X 0)) = _
          rw [MvPowerSeries.rename_X]
          have h0 : Fin.castLE (by decide : 2 ≤ 3) 0 = 0 := rfl
          rw [h0, piHom, MvPowerSeries.substAlgHom_X]
          rfl
        have hc1 : piBar (coordinates (MvPowerSeries.X (1 : Fin 2))) = MvPowerSeries.X (1 : Fin 2) := by
          change piHom (MvPowerSeries.rename (Fin.castLE (by decide : 2 ≤ 3)) (MvPowerSeries.X 1)) = _
          rw [MvPowerSeries.rename_X]
          have h1 : Fin.castLE (by decide : 2 ≤ 3) 1 = 1 := rfl
          rw [h1, piHom, MvPowerSeries.substAlgHom_X]
          rfl
        rw [hc0, hc1]
  have hdrop := congrArg dropZ hw2
  rw [map_pow, map_add, map_pow, map_pow, dropZ_X0, dropZ_X1, zero_pow (by decide : 2 ≠ 0), zero_add] at hdrop
  exact no_sqrt_odd_X_pow N (dropZ w) hdrop

end OMA.P_mo_111881

/-- Proof of `OMA.S_mo_111881.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_111881.main :=
  ⟨OMA.P_mo_111881.coordinates_injective,
    ⟨OMA.P_mo_111881.ambientEquiv⟩,
    fun N => ⟨OMA.P_mo_111881.shearEquiv N,
      OMA.P_mo_111881.shear_sub_mem_maximalIdeal_pow N,
      OMA.P_mo_111881.shear_not_extendable N⟩⟩
