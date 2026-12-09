import OMAReductions.R_oeis_a319940_R1

-- Credit: @ilpoli

/-!
# Integrality of the A319940 diagonal recursion

For an integral prefix, the signed count of pointed decorated permutations
represents the diagonal residual. Weighted Burnside gives an integer after
factorial cancellation. At primes dividing the index, a direct coefficient
bound supplies the additional divisibility needed by the induction.
-/

/-!
# Weighted fixed point divisibility for A319940

These lemmas give the factorial cancellation at primes that do not divide
the row index, once the row is described as a weighted fixed point sum.
-/

open scoped BigOperators

namespace A319940Burnside

noncomputable section

theorem weighted_burnside {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (w : X → ℤ) (hw : ∀ (g : G) x, w (g • x) = w x) :
    letI : ∀ g : G, Fintype (MulAction.fixedBy X g) := fun _ ↦ Fintype.ofFinite _
    (Fintype.card G : ℤ) ∣ ∑ g : G, ∑ x : MulAction.fixedBy X g, w x.1 := by
  classical
  let _ : ∀ g : G, Fintype (MulAction.fixedBy X g) := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  let e := MulAction.sigmaFixedByEquivOrbitsProdGroup G X
  let wq : MulAction.orbitRel.Quotient G X → ℤ :=
    Quotient.lift w (by
      intro a b hab
      obtain ⟨g, hg⟩ := hab
      rw [← hg, hw])
  have he (gx : Σ g : G, ↥(MulAction.fixedBy X g)) : wq (e gx).1 = w gx.2.1 := by
    rfl
  refine ⟨∑ q : MulAction.orbitRel.Quotient G X, wq q, ?_⟩
  rw [← Fintype.sum_sigma']
  calc
    _ = ∑ qg : MulAction.orbitRel.Quotient G X × G, wq qg.1 :=
      Fintype.sum_equiv e _ _ (fun gx ↦ (he gx).symm)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [Finset.mul_sum]

theorem identity_weight_divisible {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [MulAction G X] (w : X → ℤ) (hw : ∀ (g : G) x, w (g • x) = w x)
    (hzero : ∀ g : G, g ≠ 1 →
      (letI : Fintype (MulAction.fixedBy X g) := Fintype.ofFinite _
       ∑ x : MulAction.fixedBy X g, w x.1) = 0) :
    (Fintype.card G : ℤ) ∣ ∑ x : X, w x := by
  classical
  let _ : ∀ g : G, Fintype (MulAction.fixedBy X g) := fun _ ↦ Fintype.ofFinite _
  have hd := weighted_burnside w hw
  suffices hs : (∑ g : G, ∑ x : MulAction.fixedBy X g, w x.1) = ∑ x : X, w x by
    rw [hs] at hd
    exact hd
  calc
    _ = ∑ x : MulAction.fixedBy X (1 : G), w x.1 := by
      apply Finset.sum_eq_single (1 : G)
      · exact fun g _ hg ↦ hzero g hg
      · simp
    _ = _ := by
      let e : MulAction.fixedBy X (1 : G) ≃ X :=
        Equiv.subtypeUnivEquiv (fun x ↦ one_smul G x)
      exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

end end A319940Burnside

/-!
# Primes dividing the row index in A319940

If the input prefix has integral coefficients, the residual in row n has
p-adic valuation at least that of n at each prime dividing n.
-/

open PowerSeries
open scoped BigOperators

namespace A319940DividingPrime

noncomputable section

def expFactor (n : ℕ) (P : PowerSeries ℚ) : PowerSeries ℚ :=
  (exp ℚ).subst (C (-(n : ℚ)) * P)

def geoFactor (n : ℕ) : PowerSeries ℚ := ((1 - C (n : ℚ) * X) ^ n)⁻¹

def row (n : ℕ) (P : PowerSeries ℚ) : PowerSeries ℚ := expFactor n P * geoFactor n

private theorem base_mul_inv (t : ℕ) :
    (1 - C (t : ℚ) * X) * (1 - C (t : ℚ) * X)⁻¹ = (1 : PowerSeries ℚ) :=
  PowerSeries.mul_inv_cancel _ (by simp)

private theorem geoFactor_eq_pow (t : ℕ) :
    geoFactor t = ((1 - C (t : ℚ) * X)⁻¹) ^ t := by
  apply (inv_eq_iff_mul_eq_one (by simp : constantCoeff
    ((1 - C (t : ℚ) * X) ^ t : PowerSeries ℚ) ≠ 0)).2
  rw [← mul_pow, mul_comm, base_mul_inv, one_pow]

private theorem coeff_inv_base (t k : ℕ) :
    coeff k ((1 - C (t : ℚ) * X)⁻¹) = (t : ℚ) ^ k := by
  have hi : ((1 - C (t : ℚ) * X) : PowerSeries ℚ)⁻¹ =
      rescale (t : ℚ) (invOneSubPow ℚ 1).val := by
    apply (inv_eq_iff_mul_eq_one (by simp : constantCoeff
      ((1 - C (t : ℚ) * X) : PowerSeries ℚ) ≠ 0)).2
    have hm := congrArg (rescale (t : ℚ)) (invOneSubPow ℚ 1).inv_val
    rw [invOneSubPow_inv_eq_one_sub_pow] at hm
    simpa [map_mul, map_pow, map_sub, rescale_X, mul_comm] using hm
  rw [hi, coeff_rescale, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ (by decide),
    coeff_mk]
  simp

/-- The derivative multiplier is the generating series for one cycle
with a distinguished label removed. -/
theorem derivative_row (t : ℕ) (P : PowerSeries ℚ) (hP : constantCoeff P = 0) :
    PowerSeries.derivative ℚ (row t P) = row t P * PowerSeries.mk (fun k ↦
      (t : ℚ) ^ (k + 2) - (t : ℚ) * (k + 1 : ℕ) * coeff (k + 1) P) := by
  let F : PowerSeries ℚ := (1 - C (t : ℚ) * X)⁻¹
  have hF : PowerSeries.derivative ℚ F = C (t : ℚ) * F ^ 2 := by
    dsimp only [F]
    rw [derivative_inv', map_sub, Derivation.map_one_eq_zero, Derivation.leibniz,
      derivative_C, derivative_X]
    simp [smul_eq_mul, mul_comm]
  have hg : PowerSeries.derivative ℚ (geoFactor t) = geoFactor t * (C ((t : ℚ) ^ 2) * F) := by
    rw [geoFactor_eq_pow]
    change PowerSeries.derivative ℚ (F ^ t) = F ^ t * (C ((t : ℚ) ^ 2) * F)
    rw [derivative_pow, hF]
    cases t with
    | zero => simp
    | succ t =>
      have hcast : ((t + 1 : ℕ) : PowerSeries ℚ) = C ((t + 1 : ℕ) : ℚ) :=
        (map_natCast C (t + 1)).symm
      rw [hcast, Nat.succ_sub_one, pow_succ F t, map_pow]
      ring
  have hsub : constantCoeff (C (-(t : ℚ)) * P) = 0 := by simp [hP]
  have he : PowerSeries.derivative ℚ (expFactor t P) =
      expFactor t P * (C (-(t : ℚ)) * PowerSeries.derivative ℚ P) := by
    rw [expFactor, derivative_subst (HasSubst.of_constantCoeff_zero' hsub),
      derivative_exp, Derivation.leibniz, derivative_C]
    simp [smul_eq_mul]
  have hw : (C (-(t : ℚ)) * PowerSeries.derivative ℚ P + C ((t : ℚ) ^ 2) * F) =
      PowerSeries.mk (fun k ↦ (t : ℚ) ^ (k + 2) -
        (t : ℚ) * (k + 1 : ℕ) * coeff (k + 1) P) := by
    ext k
    rw [map_add, coeff_C_mul, coeff_C_mul, coeff_derivative, coeff_mk,
      show coeff k F = (t : ℚ) ^ k from coeff_inv_base t k, pow_add]
    push_cast
    ring
  rw [row, Derivation.leibniz, he, hg, ← hw]
  simp only [smul_eq_mul]
  ring


private def valBound (p : ℕ) (s : ℤ) (x : ℚ) : Prop :=
  x = 0 ∨ s ≤ padicValRat p x

private theorem sum_bound {ι : Type*} {p : ℕ} [Fact p.Prime] {s : ℤ}
    (t : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ t, valBound p s (f i)) :
    valBound p s (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact Or.inl Finset.sum_empty
  | insert x t hx ih =>
    rw [Finset.sum_insert hx]
    rcases hf x (Finset.mem_insert_self x t) with hz | h
    · rw [hz, zero_add]
      exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rcases ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) with hz | ht
    · rw [hz, add_zero]
      exact Or.inr h
    by_cases hz : f x + (∑ i ∈ t, f i) = 0
    · exact Or.inl hz
    · exact Or.inr ((le_min h ht).trans (padicValRat.min_le_padicValRat_add hz))

private theorem mul_bound {p : ℕ} [Fact p.Prime] {s t : ℤ} {x y : ℚ}
    (hx : valBound p s x) (hy : valBound p t y) : valBound p (s + t) (x * y) := by
  by_cases hx₀ : x = 0
  · exact Or.inl (by simp [hx₀])
  by_cases hy₀ : y = 0
  · exact Or.inl (by simp [hy₀])
  right
  rw [padicValRat.mul hx₀ hy₀]
  exact add_le_add (hx.resolve_left hx₀) (hy.resolve_left hy₀)

private theorem coeff_exp_eq_sum (n k : ℕ) (P : PowerSeries ℚ)
    (hP : constantCoeff P = 0) :
    coeff k (expFactor n P) =
      ∑ j ∈ Finset.range (k + 1), ((-(n : ℚ)) ^ j / (j.factorial : ℚ)) * coeff k (P ^ j) := by
  unfold expFactor
  have hP' : constantCoeff (C (-(n : ℚ)) * P) = 0 := by simp [hP]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hP')]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1))]
  · apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, ← map_pow, coeff_C_mul, coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
    ring
  · intro j hj
    change _ ≠ 0 at hj
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! h
    apply hj
    have hlt : (k : ℕ∞) < ((C (-(n : ℚ)) * P : PowerSeries ℚ) ^ j).order :=
      (by exact_mod_cast (show k < j by omega) : (k : ℕ∞) < j).trans_le
        (le_order_pow_of_constantCoeff_eq_zero j hP')
    change (coeff j (exp ℚ) • coeff k ((C (-(n : ℚ)) * P) ^ j) : ℚ) = 0
    rw [coeff_of_lt_order k hlt, smul_zero]

theorem constantCoeff_row (t : ℕ) (P : PowerSeries ℚ) (hP : constantCoeff P = 0) :
    constantCoeff (row t P) = 1 := by
  have he : constantCoeff (expFactor t P) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_exp_eq_sum t 0 P hP]
    simp
  simp [row, he, geoFactor]

private theorem coeff_geometric (n k : ℕ) (hn : 0 < n) :
    coeff k (geoFactor n) = (n : ℚ) ^ k * ((n - 1 + k).choose (n - 1) : ℚ) := by
  have hi : ((1 - C (n : ℚ) * X) ^ n : PowerSeries ℚ)⁻¹ =
      rescale (n : ℚ) (invOneSubPow ℚ n).val := by
    apply (inv_eq_iff_mul_eq_one (by simp : constantCoeff
      ((1 - C (n : ℚ) * X) ^ n : PowerSeries ℚ) ≠ 0)).2
    have hm := congrArg (rescale (n : ℚ)) (invOneSubPow ℚ n).inv_val
    rw [invOneSubPow_inv_eq_one_sub_pow] at hm
    simpa [map_mul, map_pow, map_sub, rescale_X, mul_comm] using hm
  rw [geoFactor, hi, coeff_rescale, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hn,
    coeff_mk]

private theorem exp_coeff_bound {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (hpn : p ∣ n)
    (P : PowerSeries ℤ) (hP : constantCoeff P = 0) {k : ℕ} (hk : 0 < k) :
    valBound p (padicValNat p n) (coeff k (expFactor n (P.map (Int.castRingHom ℚ)))) := by
  have hPc : constantCoeff (P.map (Int.castRingHom ℚ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hP]
    exact map_zero _
  rw [coeff_exp_eq_sum _ _ _ hPc]
  apply sum_bound
  intro j hj
  by_cases hjz : j = 0
  · subst j
    exact Or.inl (by simp [coeff_one, hk.ne'])
  have hjv : padicValNat p j.factorial < j := padicValNat_factorial_lt_of_ne_zero p hjz
  have hnv : 1 ≤ padicValNat p n := one_le_padicValNat_of_dvd hn.ne' hpn
  have hsc : (padicValNat p n : ℤ) ≤ padicValRat p ((-(n : ℚ)) ^ j / (j.factorial : ℚ)) := by
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [padicValRat.div (pow_ne_zero _ (neg_ne_zero.mpr hn'))
      (by exact_mod_cast j.factorial_ne_zero), padicValRat.pow, padicValRat.neg,
      padicValRat.of_nat, padicValRat.of_nat]
    have hincr := Nat.mul_le_mul_left (j - 1) hnv
    have he : j * padicValNat p n = (j - 1) * padicValNat p n + padicValNat p n := by
      rw [← add_one_mul, Nat.sub_one_add_one_eq_of_pos (Nat.pos_of_ne_zero hjz)]
    rw [le_sub_iff_add_le]
    exact_mod_cast (show padicValNat p n + padicValNat p j.factorial ≤
      j * padicValNat p n by omega)
  rw [← map_pow, coeff_map]
  change valBound p (padicValNat p n) (((-(n : ℚ)) ^ j / (j.factorial : ℚ)) *
    (↑(coeff k (P ^ j)) : ℚ))
  simpa only [add_zero] using mul_bound (t := 0) (Or.inr hsc)
    (Or.inr (by simp [padicValRat.of_int, padicValInt]) : valBound p 0 (↑(coeff k (P ^ j)) : ℚ))

theorem dividing_prime_residual {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (hpn : p ∣ n)
    (P : PowerSeries ℤ) (hP : constantCoeff P = 0) :
    coeff n (row n (P.map (Int.castRingHom ℚ))) = 0 ∨
      (padicValNat p n : ℤ) ≤ padicValRat p
        (coeff n (row n (P.map (Int.castRingHom ℚ)))) := by
  rw [row, coeff_mul]
  apply sum_bound
  rintro ⟨i, j⟩ hij
  have hsum : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [coeff_geometric n j hn]
  have hc : valBound p 0 ((↑((n - 1 + j).choose (n - 1)) : ℚ)) := Or.inr (by simp)
  have hg (b : ℤ) (hb : b ≤ j * (padicValNat p n : ℤ)) :
      valBound p b ((n : ℚ) ^ j * ↑((n - 1 + j).choose (n - 1))) := by
    have hv : b ≤ padicValRat p ((n : ℚ) ^ j) := by
      simpa [padicValRat.pow, padicValRat.of_nat] using hb
    simpa only [add_zero] using mul_bound (Or.inr hv) hc
  by_cases hi : i = 0
  · subst i
    have he : coeff 0 (expFactor n (P.map (Int.castRingHom ℚ))) = 1 := by
      rw [coeff_exp_eq_sum]
      · simp
      · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hP]
        exact map_zero _
    rw [he, one_mul]
    apply hg
    have hj : (1 : ℤ) ≤ j := by omega
    simpa using mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (padicValNat p n : ℤ))
  · simpa only [add_zero] using mul_bound
      (exp_coeff_bound hn hpn P hP (Nat.pos_of_ne_zero hi)) (hg 0 (by positivity))

private theorem coeff_pow_agree {n : ℕ} {A B : PowerSeries ℚ}
    (h : ∀ i < n, coeff i A = coeff i B) (k : ℕ) {i : ℕ} (hi : i < n) :
    coeff i (A ^ k) = coeff i (B ^ k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨j, l⟩ hmem
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
    simp only [ih (by omega : j < n), h l (by omega)]

private theorem coeff_higher_pow_agree {n : ℕ} {A B : PowerSeries ℚ}
    (h : ∀ i < n, coeff i A = coeff i B)
    (hA : constantCoeff A = 0) (hB : constantCoeff B = 0) {k : ℕ} (hk : 2 ≤ k) :
    coeff n (A ^ k) = coeff n (B ^ k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨j, l⟩ hm
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
  have hz : k ≠ 0 := by omega
  by_cases hj : j = 0
  · subst j
    simp [coeff_zero_eq_constantCoeff_apply, hA, hB, hz]
  by_cases hl : l = 0
  · subst l
    simp [coeff_zero_eq_constantCoeff_apply, hA, hB]
  simp only [coeff_pow_agree h k (by omega : j < n), h l (by omega)]

theorem row_agree {n t : ℕ} {A B : PowerSeries ℚ}
    (h : ∀ i < n, coeff i A = coeff i B)
    (hA : constantCoeff A = 0) (hB : constantCoeff B = 0) {i : ℕ} (hi : i < n) :
    coeff i (row t A) = coeff i (row t B) := by
  rw [row, row, coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨j, l⟩ hm
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
  rw [coeff_exp_eq_sum _ _ _ hA, coeff_exp_eq_sum _ _ _ hB]
  simp_rw [fun k ↦ coeff_pow_agree h k (by omega : j < n)]

theorem leading_residual {n : ℕ} (hn : 0 < n) {A B : PowerSeries ℚ}
    (h : ∀ i < n, coeff i A = coeff i B) (hA : constantCoeff A = 0)
    (hB : constantCoeff B = 0) (hz : coeff n B = 0) :
    coeff n (row n A) - coeff n (row n B) = -(n : ℚ) * coeff n A := by
  have hm : coeff n (expFactor n A) - coeff n (expFactor n B) =
      -(n : ℚ) * coeff n A := by
    rw [coeff_exp_eq_sum _ _ _ hA, coeff_exp_eq_sum _ _ _ hB, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single 1]
    · simp [hz]
    · intro k _ hne
      by_cases hk : k = 0
      · simp [hk]
      · rw [coeff_higher_pow_agree h hA hB (by omega), sub_self]
    · intro hn'
      simp [hn] at hn'
  rw [row, row, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (n, 0)]
  · have hg : coeff 0 (geoFactor n) = 1 := by simp [geoFactor]
    simpa [hg] using hm
  · rintro ⟨i, j⟩ hij hne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hi : i < n := by
      by_contra! hi
      have he : i = n ∧ j = 0 := by omega
      exact hne (Prod.ext he.1 he.2)
    rw [coeff_exp_eq_sum _ _ _ hA, coeff_exp_eq_sum _ _ _ hB]
    simp_rw [fun k ↦ coeff_pow_agree h k hi, sub_self]
  · simp

private theorem den_eq_one_of_valuations (q : ℚ)
    (h : ∀ p : ℕ, p.Prime → 0 ≤ padicValRat p q) : q.den = 1 := by
  by_contra hden
  let p := q.den.minFac
  have hp : p.Prime := Nat.minFac_prime hden
  let _ : Fact p.Prime := ⟨hp⟩
  have hpd : p ∣ q.den := Nat.minFac_dvd _
  have hn : ¬ p ∣ q.num.natAbs := fun hd ↦
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd hpd q.reduced
  have hnum := padicValNat.eq_zero_of_not_dvd hn
  have hpos := one_le_padicValNat_of_dvd q.den_ne_zero hpd
  have ht := h p hp
  rw [padicValRat_def, padicValInt, hnum] at ht
  omega

/-- The induction and the primes dividing the index use the row identity
itself. The remaining input is the integer certificate from weighted Burnside. -/
theorem integrality_of_pointed_rows
    (hpointed : ∀ (n : ℕ) (P : PowerSeries ℤ), 0 < n → constantCoeff P = 0 →
      (∀ f : ℕ, 0 < f → f < n → coeff f (row f (P.map (Int.castRingHom ℚ))) = 0) →
      ∃ z : ℤ, (z : ℚ) = (n : ℚ) * coeff n (row n (P.map (Int.castRingHom ℚ))))
    {A : PowerSeries ℚ} (hA : constantCoeff A = 0)
    (hdiag : ∀ n : ℕ, 0 < n → coeff n (row n A) = 0) (n : ℕ) :
    (coeff n A).den = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [coeff_zero_eq_constantCoeff_apply, hA]
      rfl
    have hn' := Nat.pos_of_ne_zero hn
    let P : PowerSeries ℤ := mk (fun i ↦ if i < n then (coeff i A).num else 0)
    let B : PowerSeries ℚ := P.map (Int.castRingHom ℚ)
    have hP : constantCoeff P = 0 := by
      simp [P, ← coeff_zero_eq_constantCoeff_apply, hA]
    have hB : constantCoeff B = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hP]
      exact map_zero _
    have hg (i : ℕ) (hi : i < n) : coeff i A = coeff i B := by
      change coeff i A = coeff i (P.map (Int.castRingHom ℚ))
      rw [coeff_map, show coeff i P = (coeff i A).num by simp [P, hi]]
      exact (Rat.coe_int_num_of_den_eq_one (ih i hi)).symm
    have hz : coeff n B = 0 := by simp [B, P, coeff_map]
    have hlower (f : ℕ) (hf : 0 < f) (hlt : f < n) : coeff f (row f B) = 0 :=
      (row_agree hg hA hB hlt).symm.trans (hdiag f hf)
    have hr := leading_residual hn' hg hA hB hz
    rw [hdiag n hn'] at hr
    have hres : coeff n (row n B) = (n : ℚ) * coeff n A := by linarith
    obtain ⟨z, hz'⟩ := hpointed n P hn' hP hlower
    rw [show P.map (Int.castRingHom ℚ) = B by rfl, hres] at hz'
    apply den_eq_one_of_valuations
    intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases hq : coeff n A = 0
    · simp [hq]
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    by_cases hd : p ∣ n
    · have hlocal := dividing_prime_residual hn' hd P hP
      rw [show P.map (Int.castRingHom ℚ) = B by rfl, hres] at hlocal
      have hv := hlocal.resolve_left (mul_ne_zero hnq hq)
      rw [padicValRat.mul hnq hq, padicValRat.of_nat] at hv
      omega
    · have hv := congrArg (padicValRat p) hz'
      rw [padicValRat.mul hnq (mul_ne_zero hnq hq), padicValRat.mul hnq hq,
        padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd, padicValRat.of_int] at hv
      simp only [Int.natCast_zero, zero_add] at hv
      rw [← hv, padicValInt]
      positivity


end
end A319940DividingPrime

/-!
# Decorated permutations for the A319940 row

A rooted cycle contributes a signed weight. A cycle without a root
instead carries a colour at each of its vertices. Every cycle has one
ambient mark.
-/

open Equiv
open scoped BigOperators

namespace A319940DecoratedCycles

structure Data (V : Type) where
  perm : Perm V
  mark : V → V
  root : V → Option V
  colour : V → V

def Data.Valid {V : Type} (D : Data V) : Prop :=
  (∀ a b, D.perm.SameCycle a b → D.mark a = D.mark b) ∧
  (∀ a b, D.perm.SameCycle a b → D.root a = D.root b) ∧
  (∀ a b, D.root a = some b → D.perm.SameCycle a b ∧ D.colour a = a)

abbrev Config (V : Type) := {D : Data V // D.Valid}

def Data.relabel {V : Type} (g : Perm V) (D : Data V) : Data V where
  perm := g * D.perm * g⁻¹
  mark v := g (D.mark (g⁻¹ v))
  root v := (D.root (g⁻¹ v)).map g
  colour v := g (D.colour (g⁻¹ v))

theorem Data.relabel_valid {V : Type} (g : Perm V) {D : Data V} (h : D.Valid) :
    (D.relabel g).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    change (g * D.perm * g⁻¹).SameCycle a b at hab
    exact congrArg g (h.1 _ _ (Perm.sameCycle_conj.mp hab))
  · intro a b hab
    change (g * D.perm * g⁻¹).SameCycle a b at hab
    exact congrArg (Option.map g) (h.2.1 _ _ (Perm.sameCycle_conj.mp hab))
  · intro a b hab
    change (D.root (g⁻¹ a)).map g = some b at hab
    obtain ⟨c, hc, hcb⟩ := Option.map_eq_some_iff.mp hab
    have he : c = g⁻¹ b := by rw [← hcb]; simp
    obtain ⟨hcyc, hcol⟩ := h.2.2 _ _ hc
    refine ⟨Perm.sameCycle_conj.mpr (he ▸ hcyc), ?_⟩
    change g (D.colour (g⁻¹ a)) = a
    rw [hcol]
    simp

theorem Data.relabel_one {V : Type} (D : Data V) : D.relabel 1 = D := by
  cases D
  simp [Data.relabel]

theorem Data.relabel_mul {V : Type} (g h : Perm V) (D : Data V) :
    D.relabel (g * h) = (D.relabel h).relabel g := by
  cases D
  simp [Data.relabel, mul_assoc, Perm.mul_apply, Option.map_map, Function.comp_def]

instance {V : Type} : MulAction (Perm V) (Config V) where
  smul g D := ⟨D.1.relabel g, Data.relabel_valid g D.2⟩
  one_smul D := Subtype.ext (Data.relabel_one D.1)
  mul_smul g h D := Subtype.ext (Data.relabel_mul g h D.1)

instance {V : Type} [Finite V] : Finite (Data V) :=
  Finite.of_injective
    (fun D : Data V ↦ (D.perm, D.mark, D.root, D.colour))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; simpa using h)

noncomputable section

def cycleSize {V : Type} (σ : Perm V) (v : V) : ℕ :=
  Nat.card {u // σ.SameCycle v u}

theorem cycleSize_conj {V : Type} [Fintype V] (g σ : Perm V) (v : V) :
    cycleSize (g * σ * g⁻¹) (g v) = cycleSize σ v := by
  classical
  unfold cycleSize
  refine Nat.card_congr (g.symm.subtypeEquiv (fun u ↦ ?_))
  rw [Perm.sameCycle_conj]
  simp

def weight {V : Type} [Fintype V] (a : ℕ → ℤ) (D : Config V) : ℤ := by
  classical
  exact ∏ v : V, if D.1.root v = some v then -a (cycleSize D.1.perm v) else 1

theorem weight_relabel {V : Type} [Fintype V] (a : ℕ → ℤ) (g : Perm V) (D : Config V) :
    weight a (g • D) = weight a D := by
  classical
  unfold weight
  symm
  refine Fintype.prod_equiv g _ _ (fun v ↦ ?_)
  change (if D.1.root v = some v then -a (cycleSize D.1.perm v) else 1) =
    (if (D.1.root (g⁻¹ (g v))).map g = some (g v) then
      -a (cycleSize (g * D.1.perm * g⁻¹) (g v)) else 1)
  rw [cycleSize_conj]
  cases hs : D.1.root v <;> simp [hs]

abbrev Fixed {V : Type} (g : Perm V) := {v : V // g v = v}

theorem equivariance_of_fixed_config {V : Type} (g : Perm V) (D : Config V)
    (h : g • D = D) (v : V) :
    g (D.1.perm v) = D.1.perm (g v) ∧
      g (D.1.mark v) = D.1.mark (g v) ∧
      (D.1.root v).map g = D.1.root (g v) ∧
      g (D.1.colour v) = D.1.colour (g v) := by
  have hp := congrArg (fun E : Config V ↦ E.1.perm (g v)) h
  have hm := congrArg (fun E : Config V ↦ E.1.mark (g v)) h
  have hr := congrArg (fun E : Config V ↦ E.1.root (g v)) h
  have hc := congrArg (fun E : Config V ↦ E.1.colour (g v)) h
  change (g * D.1.perm * g⁻¹) (g v) = D.1.perm (g v) at hp
  change g (D.1.mark (g⁻¹ (g v))) = D.1.mark (g v) at hm
  change (D.1.root (g⁻¹ (g v))).map g = D.1.root (g v) at hr
  change g (D.1.colour (g⁻¹ (g v))) = D.1.colour (g v) at hc
  exact ⟨by simpa [Perm.mul_apply] using hp, by simpa using hm,
    by simpa using hr, by simpa using hc⟩

private theorem fixed_perm_iff {V : Type} (g : Perm V) (D : Config V)
    (h : g • D = D) (v : V) : g (D.1.perm v) = D.1.perm v ↔ g v = v := by
  rw [(equivariance_of_fixed_config g D h v).1]
  exact D.1.perm.injective.eq_iff

private def restrictOption {V : Type} {g : Perm V} (o : Option V) (h : o.map g = o) :
    Option (Fixed g) :=
  match o with
  | none => none
  | some v => some ⟨v, Option.some.inj h⟩

private theorem restrictOption_map {V : Type} {g : Perm V} (o : Option V) (h : o.map g = o) :
    (restrictOption o h).map Subtype.val = o := by
  cases o <;> rfl

private def restrictFixedData {V : Type} (g : Perm V) (D : Config V) (h : g • D = D) :
    Data (Fixed g) where
  perm := D.1.perm.subtypePerm (fixed_perm_iff g D h)
  mark v := ⟨D.1.mark v.1, by simpa only [v.2] using
    (equivariance_of_fixed_config g D h v.1).2.1⟩
  root v := restrictOption (D.1.root v.1) (by simpa only [v.2] using
    (equivariance_of_fixed_config g D h v.1).2.2.1)
  colour v := ⟨D.1.colour v.1, by simpa only [v.2] using
    (equivariance_of_fixed_config g D h v.1).2.2.2⟩

def restrictFixed {V : Type} (g : Perm V) (D : Config V) (h : g • D = D) :
    Config (Fixed g) := by
  refine ⟨restrictFixedData g D h, ?_, ?_, ?_⟩
  · intro a b hab
    exact Subtype.ext (D.2.1 _ _ (Perm.sameCycle_subtypePerm (h := fixed_perm_iff g D h) |>.mp hab))
  · intro a b hab
    have hr := D.2.2.1 _ _ (Perm.sameCycle_subtypePerm (h := fixed_perm_iff g D h) |>.mp hab)
    apply (Option.map_injective Subtype.val_injective)
    simpa only [restrictFixedData, restrictOption_map] using hr
  · intro a b hab
    have hr := congrArg (Option.map Subtype.val) hab
    simp only [restrictFixedData, restrictOption_map, Option.map_some] at hr
    obtain ⟨hcyc, hcol⟩ := D.2.2.2 _ _ hr
    exact ⟨Perm.sameCycle_subtypePerm (h := fixed_perm_iff g D h) |>.mpr hcyc, Subtype.ext hcol⟩

theorem sameCycle_fixed {V : Type} [Finite V] (g : Perm V) (D : Config V)
    (h : g • D = D) {u v : V} (hu : g u = u) (hv : D.1.perm.SameCycle u v) : g v = v := by
  obtain ⟨j, rfl⟩ := hv.exists_nat_pow_eq
  clear hv
  induction j with
  | zero => simpa using hu
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, fixed_perm_iff g D h]
    exact ih

theorem cycleSize_restrictFixed {V : Type} [Fintype V] (g : Perm V) (D : Config V)
    (h : g • D = D) [Fintype (Fixed g)] (v : Fixed g) :
    cycleSize (restrictFixed g D h).1.perm v = cycleSize D.1.perm v.1 := by
  classical
  unfold cycleSize
  apply Nat.card_congr
  exact {
    toFun := fun u ↦ ⟨u.1.1, Perm.sameCycle_subtypePerm (h := fixed_perm_iff g D h) |>.mp u.2⟩
    invFun := fun u ↦ ⟨⟨u.1, sameCycle_fixed g D h v.2 u.2⟩,
      Perm.sameCycle_subtypePerm (h := fixed_perm_iff g D h) |>.mpr u.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
  }

abbrev Moved {V : Type} (g : Perm V) := {v : V // g v ≠ v}

def movedPerm {V : Type} (g : Perm V) : Perm (Moved g) :=
  g.subtypePerm (fun _ ↦ not_congr g.injective.eq_iff)

structure MovedData {V : Type} (g : Perm V) where
  perm : Perm (Moved g)
  mark : Moved g → V
  root : Moved g → Option (Moved g)
  colour : Moved g → V

def MovedData.Valid {V : Type} {g : Perm V} (D : MovedData g) : Prop :=
  (∀ a b, D.perm.SameCycle a b → D.mark a = D.mark b) ∧
  (∀ a b, D.perm.SameCycle a b → D.root a = D.root b) ∧
  (∀ a b, D.root a = some b → D.perm.SameCycle a b ∧ D.colour a = a.1) ∧
  ∀ v, movedPerm g (D.perm v) = D.perm (movedPerm g v) ∧
    g (D.mark v) = D.mark (movedPerm g v) ∧
    (D.root v).map (movedPerm g) = D.root (movedPerm g v) ∧
    g (D.colour v) = D.colour (movedPerm g v)

abbrev MovedConfig {V : Type} (g : Perm V) := {D : MovedData g // D.Valid}

instance {V : Type} [Finite V] (g : Perm V) : Finite (MovedData g) :=
  Finite.of_injective
    (fun D : MovedData g ↦ (D.perm, D.mark, D.root, D.colour))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; simpa using h)

private def liftOption {V : Type} {p : V → Prop} (o : Option V)
    (h : ∀ v, o = some v → p v) : Option {v // p v} :=
  match o with
  | none => none
  | some v => some ⟨v, h v rfl⟩

private theorem liftOption_map {V : Type} {p : V → Prop} (o : Option V)
    (h : ∀ v, o = some v → p v) : (liftOption o h).map Subtype.val = o := by
  cases o <;> rfl

private theorem moved_perm_iff {V : Type} (g : Perm V) (D : Config V)
    (h : g • D = D) (v : V) :
    g (D.1.perm v) ≠ D.1.perm v ↔ g v ≠ v :=
  not_congr (fixed_perm_iff g D h v)

private def restrictMovedData {V : Type} [Finite V] (g : Perm V) (D : Config V)
    (h : g • D = D) : MovedData g where
  perm := D.1.perm.subtypePerm (moved_perm_iff g D h)
  mark v := D.1.mark v.1
  root v := liftOption (D.1.root v.1) (fun _ hu hv ↦
    v.2 (sameCycle_fixed g D h hv (D.2.2.2 _ _ hu).1.symm))
  colour v := D.1.colour v.1

def restrictMoved {V : Type} [Finite V] (g : Perm V) (D : Config V)
    (h : g • D = D) : MovedConfig g := by
  let E := restrictMovedData g D h
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact D.2.1 _ _ (Perm.sameCycle_subtypePerm (h := moved_perm_iff g D h) |>.mp hab)
  · intro a b hab
    have hr := D.2.2.1 _ _ (Perm.sameCycle_subtypePerm (h := moved_perm_iff g D h) |>.mp hab)
    apply (Option.map_injective Subtype.val_injective)
    simpa only [E, restrictMovedData, liftOption_map] using hr
  · intro a b hab
    have hr := congrArg (Option.map Subtype.val) hab
    simp only [E, restrictMovedData, liftOption_map, Option.map_some] at hr
    obtain ⟨hcyc, hcol⟩ := D.2.2.2 _ _ hr
    exact ⟨Perm.sameCycle_subtypePerm (h := moved_perm_iff g D h) |>.mpr hcyc, hcol⟩
  · intro v
    obtain ⟨hp, hm, hr, hc⟩ := equivariance_of_fixed_config g D h v.1
    refine ⟨Subtype.ext hp, hm, ?_, hc⟩
    apply (Option.map_injective Subtype.val_injective)
    rw [Option.map_map]
    have he : (Subtype.val ∘ movedPerm g : Moved g → V) = g ∘ Subtype.val := rfl
    rw [he, ← Option.map_map]
    simp only [E, restrictMovedData, liftOption_map]
    change (D.1.root v.1).map g = D.1.root (g v.1)
    exact hr

theorem cycleSize_restrictMoved {V : Type} [Fintype V] (g : Perm V) (D : Config V)
    (h : g • D = D) [Fintype (Moved g)] (v : Moved g) :
    cycleSize (restrictMoved g D h).1.perm v = cycleSize D.1.perm v.1 := by
  classical
  unfold cycleSize
  apply Nat.card_congr
  exact {
    toFun := fun u ↦ ⟨u.1.1, Perm.sameCycle_subtypePerm (h := moved_perm_iff g D h) |>.mp u.2⟩
    invFun := fun u ↦ ⟨⟨u.1, fun hfix ↦ v.2 (sameCycle_fixed g D h hfix u.2.symm)⟩,
      Perm.sameCycle_subtypePerm (h := moved_perm_iff g D h) |>.mpr u.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
  }

def movedWeight {V : Type} {g : Perm V} [Fintype (Moved g)]
    (a : ℕ → ℤ) (D : MovedConfig g) : ℤ := by
  classical
  exact ∏ v : Moved g, if D.1.root v = some v then -a (cycleSize D.1.perm v) else 1

theorem weight_split {V : Type} [Fintype V] (a : ℕ → ℤ) (g : Perm V)
    [Fintype (Fixed g)] [Fintype (Moved g)] (D : Config V) (h : g • D = D) :
    weight a D = weight a (restrictFixed g D h) * movedWeight a (restrictMoved g D h) := by
  classical
  unfold weight movedWeight
  let e : Fixed g ⊕ Moved g ≃ V := Equiv.sumCompl (fun v ↦ g v = v)
  let f : V → ℤ := fun v ↦ if D.1.root v = some v then -a (cycleSize D.1.perm v) else 1
  change (∏ v, f v) = _
  rw [← (Equiv.prod_comp e f), Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    rw [show e (Sum.inl v) = v.1 from rfl, cycleSize_restrictFixed]
    have hr : (restrictFixed g D h).1.root v = some v ↔ D.1.root v.1 = some v.1 := by
      rw [← (Option.map_injective Subtype.val_injective).eq_iff]
      simp only [restrictFixed, restrictFixedData, restrictOption_map, Option.map_some]
    simp only [f, hr]
  · apply Finset.prod_congr rfl
    intro v _
    rw [show e (Sum.inr v) = v.1 from rfl, cycleSize_restrictMoved]
    have hr : (restrictMoved g D h).1.root v = some v ↔ D.1.root v.1 = some v.1 := by
      rw [← (Option.map_injective Subtype.val_injective).eq_iff]
      simp only [restrictMoved, restrictMovedData, liftOption_map, Option.map_some]
    simp only [f, hr]

private def chooseSide {V W : Type} (p : V → Prop) [DecidablePred p]
    (left : Subtype p → W) (right : {v // ¬p v} → W) (v : V) : W :=
  if h : p v then left ⟨v, h⟩ else right ⟨v, h⟩

private def joinData {V : Type} {g : Perm V} (L : Config (Fixed g)) (R : MovedConfig g) :
    Data V := by
  classical
  let p : V → Prop := fun v ↦ g v = v
  exact {
    perm := L.1.perm.subtypeCongr R.1.perm
    mark := chooseSide p (fun v ↦ (L.1.mark v).1) R.1.mark
    root := chooseSide p (fun v ↦ (L.1.root v).map Subtype.val)
      (fun v ↦ (R.1.root v).map Subtype.val)
    colour := chooseSide p (fun v ↦ (L.1.colour v).1) R.1.colour
  }

private theorem joinData_fixed {V : Type} {g : Perm V} (L : Config (Fixed g))
    (R : MovedConfig g) (v : Fixed g) :
    (joinData L R).perm v.1 = (L.1.perm v).1 ∧
      (joinData L R).mark v.1 = (L.1.mark v).1 ∧
      (joinData L R).root v.1 = (L.1.root v).map Subtype.val ∧
      (joinData L R).colour v.1 = (L.1.colour v).1 := by
  classical
  refine ⟨Perm.subtypeCongr.left_apply_subtype _ _ v, ?_, ?_, ?_⟩ <;>
    simp [joinData, chooseSide, v.2]

private theorem joinData_moved {V : Type} {g : Perm V} (L : Config (Fixed g))
    (R : MovedConfig g) (v : Moved g) :
    (joinData L R).perm v.1 = (R.1.perm v).1 ∧
      (joinData L R).mark v.1 = R.1.mark v ∧
      (joinData L R).root v.1 = (R.1.root v).map Subtype.val ∧
      (joinData L R).colour v.1 = R.1.colour v := by
  classical
  refine ⟨Perm.subtypeCongr.right_apply_subtype _ _ v, ?_, ?_, ?_⟩ <;>
    simp [joinData, chooseSide, v.2]

private theorem joinData_preserves {V : Type} {g : Perm V} (L : Config (Fixed g))
    (R : MovedConfig g) (v : V) :
    g ((joinData L R).perm v) = (joinData L R).perm v ↔ g v = v := by
  by_cases hv : g v = v
  · rw [(joinData_fixed L R ⟨v, hv⟩).1]
    exact iff_of_true (L.1.perm ⟨v, hv⟩).2 hv
  · rw [(joinData_moved L R ⟨v, hv⟩).1]
    exact iff_of_false (R.1.perm ⟨v, hv⟩).2 hv

private theorem joinData_cycle_fixed {V : Type} {g : Perm V} (L : Config (Fixed g))
    (R : MovedConfig g) (u v : Fixed g) :
    (joinData L R).perm.SameCycle u.1 v.1 ↔ L.1.perm.SameCycle u v := by
  have he : (joinData L R).perm.subtypePerm (joinData_preserves L R) = L.1.perm := by
    ext a
    exact (joinData_fixed L R a).1
  rw [← he]
  exact (Perm.sameCycle_subtypePerm (h := joinData_preserves L R)).symm

private theorem joinData_cycle_moved {V : Type} {g : Perm V} (L : Config (Fixed g))
    (R : MovedConfig g) (u v : Moved g) :
    (joinData L R).perm.SameCycle u.1 v.1 ↔ R.1.perm.SameCycle u v := by
  let preserves := fun x ↦ not_congr (joinData_preserves L R x)
  have he : (joinData L R).perm.subtypePerm preserves = R.1.perm := by
    ext a
    exact (joinData_moved L R a).1
  rw [← he]
  exact (Perm.sameCycle_subtypePerm (h := preserves)).symm

private theorem joinData_cycle_side {V : Type} [Finite V] {g : Perm V} (L : Config (Fixed g))
    (R : MovedConfig g) {v w : V} (h : (joinData L R).perm.SameCycle v w) :
    g v = v ↔ g w = w := by
  obtain ⟨j, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, joinData_preserves L R]
    exact ih

private def joinConfig {V : Type} [Finite V] {g : Perm V}
    (L : Config (Fixed g)) (R : MovedConfig g) : Config V := by
  refine ⟨joinData L R, ?_, ?_, ?_⟩
  · intro a b hab
    by_cases ha : g a = a
    · have hb := (joinData_cycle_side L R hab).mp ha
      have hcyc := (joinData_cycle_fixed L R ⟨a, ha⟩ ⟨b, hb⟩).mp hab
      exact (joinData_fixed L R ⟨a, ha⟩).2.1.trans
        ((congrArg Subtype.val (L.2.1 _ _ hcyc)).trans (joinData_fixed L R ⟨b, hb⟩).2.1.symm)
    · have hb := mt (joinData_cycle_side L R hab).mpr ha
      have hcyc := (joinData_cycle_moved L R ⟨a, ha⟩ ⟨b, hb⟩).mp hab
      exact (joinData_moved L R ⟨a, ha⟩).2.1.trans
        ((R.2.1 _ _ hcyc).trans (joinData_moved L R ⟨b, hb⟩).2.1.symm)
  · intro a b hab
    by_cases ha : g a = a
    · have hb := (joinData_cycle_side L R hab).mp ha
      have hcyc := (joinData_cycle_fixed L R ⟨a, ha⟩ ⟨b, hb⟩).mp hab
      rw [(joinData_fixed L R ⟨a, ha⟩).2.2.1, (joinData_fixed L R ⟨b, hb⟩).2.2.1,
        L.2.2.1 _ _ hcyc]
    · have hb := mt (joinData_cycle_side L R hab).mpr ha
      have hcyc := (joinData_cycle_moved L R ⟨a, ha⟩ ⟨b, hb⟩).mp hab
      rw [(joinData_moved L R ⟨a, ha⟩).2.2.1, (joinData_moved L R ⟨b, hb⟩).2.2.1,
        R.2.2.1 _ _ hcyc]
  · intro a b hab
    by_cases ha : g a = a
    · rw [(joinData_fixed L R ⟨a, ha⟩).2.2.1] at hab
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hab
      obtain ⟨hcyc, hcol⟩ := L.2.2.2 _ _ hr
      exact ⟨(joinData_cycle_fixed L R ⟨a, ha⟩ r).mpr hcyc,
        (joinData_fixed L R ⟨a, ha⟩).2.2.2.trans (congrArg Subtype.val hcol)⟩
    · rw [(joinData_moved L R ⟨a, ha⟩).2.2.1] at hab
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hab
      obtain ⟨hcyc, hcol⟩ := R.2.2.2.1 _ _ hr
      exact ⟨(joinData_cycle_moved L R ⟨a, ha⟩ r).mpr hcyc,
        (joinData_moved L R ⟨a, ha⟩).2.2.2.trans hcol⟩

private theorem data_eq {V : Type} {A B : Data V} (hp : A.perm = B.perm)
    (hm : A.mark = B.mark) (hr : A.root = B.root) (hc : A.colour = B.colour) : A = B := by
  cases A
  cases B
  simp_all

private theorem movedData_eq {V : Type} {g : Perm V} {A B : MovedData g}
    (hp : A.perm = B.perm) (hm : A.mark = B.mark) (hr : A.root = B.root)
    (hc : A.colour = B.colour) : A = B := by
  cases A
  cases B
  simp_all

private theorem fixed_config_of_equivariance {V : Type} (g : Perm V) (D : Config V)
    (h : ∀ v, g (D.1.perm v) = D.1.perm (g v) ∧
      g (D.1.mark v) = D.1.mark (g v) ∧
      (D.1.root v).map g = D.1.root (g v) ∧
      g (D.1.colour v) = D.1.colour (g v)) :
    g • D = D := by
  apply Subtype.ext
  apply data_eq
  · apply Equiv.ext
    intro v
    change (D.1.relabel g).perm v = D.1.perm v
    simpa [Data.relabel, Perm.mul_apply] using (h (g⁻¹ v)).1
  · funext v
    change (D.1.relabel g).mark v = D.1.mark v
    simpa [Data.relabel] using (h (g⁻¹ v)).2.1
  · funext v
    change (D.1.relabel g).root v = D.1.root v
    simpa [Data.relabel] using (h (g⁻¹ v)).2.2.1
  · funext v
    change (D.1.relabel g).colour v = D.1.colour v
    simpa [Data.relabel] using (h (g⁻¹ v)).2.2.2

private theorem joinConfig_fixed {V : Type} [Finite V] {g : Perm V}
    (L : Config (Fixed g)) (R : MovedConfig g) : g • joinConfig L R = joinConfig L R := by
  apply fixed_config_of_equivariance
  intro v
  change g ((joinData L R).perm v) = (joinData L R).perm (g v) ∧
    g ((joinData L R).mark v) = (joinData L R).mark (g v) ∧
    ((joinData L R).root v).map g = (joinData L R).root (g v) ∧
    g ((joinData L R).colour v) = (joinData L R).colour (g v)
  by_cases hv : g v = v
  · have ⟨hp, hm, hr, hc⟩ := joinData_fixed L R ⟨v, hv⟩
    rw [hv, hp, hm, hr, hc]
    refine ⟨(L.1.perm ⟨v, hv⟩).2, (L.1.mark ⟨v, hv⟩).2, ?_, (L.1.colour ⟨v, hv⟩).2⟩
    cases L.1.root ⟨v, hv⟩ with
    | none => rfl
    | some w => simpa only [Option.map_some, Option.some.injEq] using w.2
  · let w : Moved g := ⟨v, hv⟩
    have ⟨hp, hm, hr, hc⟩ := joinData_moved L R w
    have ⟨hp', hm', hr', hc'⟩ := joinData_moved L R (movedPerm g w)
    change (joinData L R).perm (g v) = _ at hp'
    change (joinData L R).mark (g v) = _ at hm'
    change (joinData L R).root (g v) = _ at hr'
    change (joinData L R).colour (g v) = _ at hc'
    change (joinData L R).perm v = _ at hp
    change (joinData L R).mark v = _ at hm
    change (joinData L R).root v = _ at hr
    change (joinData L R).colour v = _ at hc
    rw [hp, hm, hr, hc, hp', hm', hr', hc']
    obtain ⟨hperm, hmark, hroot, hcolour⟩ := R.2.2.2.2 w
    refine ⟨congrArg Subtype.val hperm, hmark, ?_, hcolour⟩
    rw [Option.map_map, ← hroot, Option.map_map]
    rfl

private theorem join_restrict {V : Type} [Finite V] (g : Perm V)
    (D : Config V) (h : g • D = D) :
    joinConfig (restrictFixed g D h) (restrictMoved g D h) = D := by
  let L := restrictFixed g D h
  let R := restrictMoved g D h
  have field_eq (v : V) :
      (joinData L R).perm v = D.1.perm v ∧ (joinData L R).mark v = D.1.mark v ∧
        (joinData L R).root v = D.1.root v ∧ (joinData L R).colour v = D.1.colour v := by
    by_cases hv : g v = v
    · simpa only [L, restrictFixed, restrictFixedData, Perm.subtypePerm_apply, restrictOption_map]
        using joinData_fixed L R ⟨v, hv⟩
    · simpa only [R, restrictMoved, restrictMovedData, Perm.subtypePerm_apply, liftOption_map]
        using joinData_moved L R ⟨v, hv⟩
  exact Subtype.ext (data_eq (Equiv.ext fun v ↦ (field_eq v).1)
    (funext fun v ↦ (field_eq v).2.1) (funext fun v ↦ (field_eq v).2.2.1)
    (funext fun v ↦ (field_eq v).2.2.2))

private theorem restrict_join_fixed {V : Type} [Finite V] {g : Perm V}
    (L : Config (Fixed g)) (R : MovedConfig g) :
    restrictFixed g (joinConfig L R) (joinConfig_fixed L R) = L := by
  apply Subtype.ext
  apply data_eq
  · apply Equiv.ext
    intro v
    exact Subtype.ext (joinData_fixed L R v).1
  · funext v
    exact Subtype.ext (joinData_fixed L R v).2.1
  · funext v
    apply (Option.map_injective Subtype.val_injective)
    calc
      _ = (joinConfig L R).1.root v.1 := restrictOption_map _ _
      _ = _ := (joinData_fixed L R v).2.2.1
  · funext v
    exact Subtype.ext (joinData_fixed L R v).2.2.2

private theorem restrict_join_moved {V : Type} [Finite V] {g : Perm V}
    (L : Config (Fixed g)) (R : MovedConfig g) :
    restrictMoved g (joinConfig L R) (joinConfig_fixed L R) = R := by
  apply Subtype.ext
  apply movedData_eq
  · apply Equiv.ext
    intro v
    exact Subtype.ext (joinData_moved L R v).1
  · funext v
    exact (joinData_moved L R v).2.1
  · funext v
    apply (Option.map_injective Subtype.val_injective)
    calc
      _ = (joinConfig L R).1.root v.1 := liftOption_map _ _
      _ = _ := (joinData_moved L R v).2.2.1
  · funext v
    exact (joinData_moved L R v).2.2.2

/-- Fixed decorations split into an ordinary configuration on the fixed labels
and an equivariant configuration on the moved labels. -/
def fixedSplit {V : Type} [Finite V] (g : Perm V) :
    MulAction.fixedBy (Config V) g ≃ Config (Fixed g) × MovedConfig g where
  toFun D := (restrictFixed g D.1 D.2, restrictMoved g D.1 D.2)
  invFun D := ⟨joinConfig D.1 D.2, joinConfig_fixed D.1 D.2⟩
  left_inv D := Subtype.ext (join_restrict g D.1 D.2)
  right_inv D := Prod.ext (restrict_join_fixed D.1 D.2) (restrict_join_moved D.1 D.2)

private def fixedPairs {V : Type} (g : Perm V) :
    MulAction.fixedBy (Config V × V) g ≃ MulAction.fixedBy (Config V) g × Fixed g where
  toFun x := (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
  invFun x := ⟨(x.1.1, x.2.1), Prod.ext x.1.2 x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In the fixed sum for pointed configurations, the distinguished vertex
must belong to the fixed part. -/
theorem sum_pointed_fixed {V : Type} [Fintype V] (a : ℕ → ℤ) (g : Perm V)
    [Fintype (Fixed g)] [Fintype (Moved g)]
    [Fintype (Config (Fixed g))] [Fintype (MovedConfig g)]
    [Fintype (MulAction.fixedBy (Config V × V) g)] :
    (∑ x : MulAction.fixedBy (Config V × V) g, weight a x.1.1) =
      (∑ L : Config (Fixed g), weight a L) *
        (∑ R : MovedConfig g, movedWeight a R) * Fintype.card (Fixed g) := by
  classical
  let e := (fixedPairs g).trans ((fixedSplit g).prodCongr (Equiv.refl (Fixed g)))
  calc
    _ = ∑ x : (Config (Fixed g) × MovedConfig g) × Fixed g,
        weight a x.1.1 * movedWeight a x.1.2 :=
      Fintype.sum_equiv e _ _ fun x ↦ weight_split a g x.1.1 (congrArg Prod.fst x.2)
    _ = _ := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro L _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro R _
      ring

abbrev CycleClass {V : Type} (σ : Perm V) := Quotient (Perm.SameCycle.setoid σ)

def classOf {V : Type} (σ : Perm V) (v : V) : CycleClass σ :=
  Quotient.mk _ v

abbrev CycleMember {V : Type} (σ : Perm V) (q : CycleClass σ) :=
  {v : V // classOf σ v = q}

private theorem classOf_eq_iff {V : Type} {σ : Perm V} {u v : V} :
    classOf σ u = classOf σ v ↔ σ.SameCycle u v :=
  ⟨@Quotient.exact V (Perm.SameCycle.setoid σ) u v,
    @Quotient.sound V (Perm.SameCycle.setoid σ) u v⟩

private theorem classOf_out {V : Type} {σ : Perm V} (q : CycleClass σ) :
    classOf σ q.out = q :=
  Quotient.out_eq q

abbrev CycleDecoration {V : Type} (σ : Perm V) (q : CycleClass σ) :=
  V × (CycleMember σ q ⊕ (CycleMember σ q → V))

abbrev PermConfig {V : Type} (σ : Perm V) := {D : Config V // D.1.perm = σ}

private def chosenRoot {V : Type} {σ : Perm V} {q : CycleClass σ}
    (d : CycleDecoration σ q) : Option V :=
  d.2.elim (fun r ↦ some r.1) (fun _ ↦ none)

private def chosenColour {V : Type} {σ : Perm V} {q : CycleClass σ}
    (d : CycleDecoration σ q) (v : CycleMember σ q) : V :=
  d.2.elim (fun _ ↦ v.1) (fun c ↦ c v)

private theorem chosenRoot_eq_some {V : Type} {σ : Perm V} {q : CycleClass σ}
    (d : CycleDecoration σ q) {r : V} (hr : chosenRoot d = some r) :
    ∃ (x : CycleMember σ q), d.2 = Sum.inl x ∧ x.1 = r := by
  obtain ⟨m, x | c⟩ := d
  · exact ⟨x, rfl, Option.some.inj hr⟩
  · cases hr

private def decorateCycles {V : Type} (σ : Perm V)
    (E : ∀ q : CycleClass σ, CycleDecoration σ q) : PermConfig σ := by
  let D : Data V := {
    perm := σ
    mark := fun v ↦ (E (classOf σ v)).1
    root := fun v ↦ chosenRoot (E (classOf σ v))
    colour := fun v ↦ chosenColour (E (classOf σ v)) ⟨v, rfl⟩
  }
  refine ⟨⟨D, ?_, ?_, ?_⟩, rfl⟩
  · intro u v huv
    dsimp [D]
    rw [classOf_eq_iff.mpr huv]
  · intro u v huv
    dsimp [D]
    rw [classOf_eq_iff.mpr huv]
  · intro v r hr
    obtain ⟨x, hx, rfl⟩ := chosenRoot_eq_some (E (classOf σ v)) hr
    refine ⟨classOf_eq_iff.mp x.2.symm, ?_⟩
    change (E (classOf σ v)).2.elim (fun _ ↦ v) (fun c ↦ c ⟨v, rfl⟩) = v
    rw [hx]
    rfl

private def readRoot {V : Type} {σ : Perm V} (D : PermConfig σ) (q : CycleClass σ) :
    Option (CycleMember σ q) :=
  liftOption (D.1.1.root q.out) (fun r hr ↦ by
    have h := (D.1.2.2.2 _ _ hr).1
    rw [D.2] at h
    exact (classOf_eq_iff.mpr h).symm.trans (classOf_out q))

private theorem readRoot_map {V : Type} {σ : Perm V} (D : PermConfig σ) (q : CycleClass σ) :
    (readRoot D q).map Subtype.val = D.1.1.root q.out :=
  liftOption_map _ _

private def readDecoration {V : Type} {σ : Perm V} (D : PermConfig σ)
    (q : CycleClass σ) : CycleDecoration σ q :=
  ⟨D.1.1.mark q.out,
    (readRoot D q).elim (Sum.inr fun v ↦ D.1.1.colour v.1) Sum.inl⟩

private theorem sameCycle_out {V : Type} {σ : Perm V} (D : PermConfig σ) (v : V) :
    D.1.1.perm.SameCycle (classOf σ v).out v := by
  rw [D.2]
  exact classOf_eq_iff.mp (classOf_out _)

private theorem decorate_readDecoration {V : Type} {σ : Perm V} (D : PermConfig σ) :
    decorateCycles σ (readDecoration D) = D := by
  apply Subtype.ext
  apply Subtype.ext
  apply data_eq D.2.symm
  · funext v
    exact D.1.2.1 _ _ (sameCycle_out D v)
  · funext v
    let q := classOf σ v
    have hr := D.1.2.2.1 _ _ (sameCycle_out D v)
    change D.1.1.root q.out = D.1.1.root v at hr
    change chosenRoot (readDecoration D q) = D.1.1.root v
    rw [← hr, ← readRoot_map]
    cases h : readRoot D q <;> simp [readDecoration, h, chosenRoot]
  · funext v
    let q := classOf σ v
    have hr := D.1.2.2.1 _ _ (sameCycle_out D v)
    change D.1.1.root q.out = D.1.1.root v at hr
    change chosenColour (readDecoration D q) ⟨v, rfl⟩ = D.1.1.colour v
    cases h : readRoot D q with
    | none => simp [readDecoration, h, chosenColour]
    | some r =>
      have hroot : D.1.1.root v = some r.1 := by rw [← hr, ← readRoot_map, h]; rfl
      have hc := (D.1.2.2.2 v r.1 hroot).2
      simp [readDecoration, h, chosenColour, hc]

private theorem decorateCycles_fields {V : Type} {σ : Perm V}
    (E : ∀ q : CycleClass σ, CycleDecoration σ q) (q : CycleClass σ) (v : CycleMember σ q) :
    (decorateCycles σ E).1.1.mark v.1 = (E q).1 ∧
      (decorateCycles σ E).1.1.root v.1 = chosenRoot (E q) ∧
      (decorateCycles σ E).1.1.colour v.1 = chosenColour (E q) v := by
  obtain ⟨v, rfl⟩ := v
  exact ⟨rfl, rfl, rfl⟩

private theorem readDecoration_decorate {V : Type} {σ : Perm V}
    (E : ∀ q : CycleClass σ, CycleDecoration σ q) :
    readDecoration (decorateCycles σ E) = E := by
  funext q
  let D := decorateCycles σ E
  have ⟨hm, hr, _⟩ := decorateCycles_fields E q ⟨q.out, classOf_out q⟩
  apply Prod.ext hm
  change (readDecoration D q).2 = (E q).2
  cases he : (E q).2 with
  | inl r =>
    have h : readRoot D q = some r := by
      apply Option.map_injective Subtype.val_injective
      rw [readRoot_map, Option.map_some]
      simpa [chosenRoot, he] using hr
    simp [readDecoration, h]
  | inr c =>
    have h : readRoot D q = none := by
      apply Option.map_injective Subtype.val_injective
      rw [readRoot_map, Option.map_none]
      simpa [chosenRoot, he] using hr
    simp only [readDecoration, h, Option.elim_none, Sum.inr.injEq]
    funext v
    simpa [chosenColour, he] using (decorateCycles_fields E q v).2.2

/-- For a fixed permutation the cycle decorations are independent. -/
def cycleDecorations {V : Type} (σ : Perm V) :
    PermConfig σ ≃ ∀ q : CycleClass σ, CycleDecoration σ q where
  toFun := readDecoration
  invFun := decorateCycles σ
  left_inv := decorate_readDecoration
  right_inv := readDecoration_decorate

theorem cycleSize_eq_card_member {V : Type} [Fintype V] {σ : Perm V}
    {q : CycleClass σ} [Fintype (CycleMember σ q)] (v : CycleMember σ q) :
    cycleSize σ v.1 = Fintype.card (CycleMember σ q) := by
  unfold cycleSize
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun u ↦ by
    rw [← classOf_eq_iff, v.2, eq_comm]

private def decorationValue {V : Type} {σ : Perm V} {q : CycleClass σ}
    [Fintype (CycleMember σ q)] (a : ℕ → ℤ) (d : CycleDecoration σ q) : ℤ :=
  d.2.elim (fun _ ↦ -a (Fintype.card (CycleMember σ q))) (fun _ ↦ 1)

private theorem product_cycle_weight {V : Type} [Fintype V] {σ : Perm V}
    [Fintype (CycleClass σ)] [∀ q, Fintype (CycleMember σ q)]
    (a : ℕ → ℤ) (E : ∀ q : CycleClass σ, CycleDecoration σ q) :
    weight a (decorateCycles σ E).1 = ∏ q, decorationValue a (E q) := by
  classical
  unfold weight
  let e := Equiv.sigmaFiberEquiv (classOf σ)
  let f : V → ℤ := fun v ↦ if (decorateCycles σ E).1.1.root v = some v then
    -a (cycleSize (decorateCycles σ E).1.1.perm v) else 1
  change (∏ v, f v) = _
  rw [← Equiv.prod_comp e f, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro q _
  have hf (v : CycleMember σ q) :
      f v.1 = if chosenRoot (E q) = some v.1 then
        -a (Fintype.card (CycleMember σ q)) else 1 := by
    dsimp [f]
    rw [(decorateCycles_fields E q v).2.1, (decorateCycles σ E).2,
      cycleSize_eq_card_member v]
  change (∏ v : CycleMember σ q, f v.1) = _
  simp_rw [hf]
  cases h : (E q).2 with
  | inl r =>
    simp only [decorationValue, chosenRoot, h, Sum.elim_inl, Option.some.injEq,
      Subtype.val_inj]
    rw [Finset.prod_eq_single r]
    · simp
    · intro v _ hv
      exact if_neg (Ne.symm hv)
    · simp
  | inr c =>
    simp [decorationValue, chosenRoot, h]

def cycleWeight (t : ℕ) (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  (t : ℤ) * ((k : ℤ) * -a k + (t : ℤ) ^ k)

private theorem sum_one_cycle {V : Type} [Fintype V] {σ : Perm V} {q : CycleClass σ}
    [Fintype (CycleMember σ q)] [DecidableEq (CycleMember σ q)]
    (a : ℕ → ℤ) :
    (∑ e : CycleDecoration σ q, decorationValue a e) =
      cycleWeight (Fintype.card V) a (Fintype.card (CycleMember σ q)) := by
  rw [Fintype.sum_prod_type]
  simp [decorationValue, Fintype.sum_sum_type, cycleWeight]

theorem sum_fixed_permutation {V : Type} [Fintype V] (σ : Perm V)
    [Fintype (CycleClass σ)] [∀ q, Fintype (CycleMember σ q)] [Fintype (PermConfig σ)]
    (a : ℕ → ℤ) :
    (∑ D : PermConfig σ, weight a D.1) =
      ∏ q : CycleClass σ, cycleWeight (Fintype.card V) a (Fintype.card (CycleMember σ q)) := by
  classical
  calc
    _ = ∑ E : ∀ q : CycleClass σ, CycleDecoration σ q, ∏ q, decorationValue a (E q) :=
      Fintype.sum_equiv (cycleDecorations σ) _ _ fun D ↦ by
        have h := product_cycle_weight a (cycleDecorations σ D)
        change weight a ((cycleDecorations σ).symm (cycleDecorations σ D)).1 = _ at h
        simpa only [Equiv.symm_apply_apply] using h
    _ = ∏ q : CycleClass σ, ∑ e : CycleDecoration σ q, decorationValue a e :=
      (Fintype.prod_sum (fun q (e : CycleDecoration σ q) ↦ decorationValue a e)).symm
    _ = _ := Finset.prod_congr rfl fun _ _ ↦ sum_one_cycle a



end
end A319940DecoratedCycles

/-!
# Recurrence for weighted permutations

Split a permutation into the cycle of a distinguished vertex and the
permutation on its complement.
-/

open Equiv
open scoped BigOperators

namespace A319940CycleRecurrence

noncomputable section

abbrev CycleSet {V : Type} (v : V) := {s : Finset V // v ∈ s}

abbrev Inside {V : Type} {v : V} (s : CycleSet v) := {u : V // u ∈ s.1}

abbrev Outside {V : Type} {v : V} (s : CycleSet v) := {u : V // u ∉ s.1}

abbrev SingleCycle {V : Type} {v : V} (s : CycleSet v) :=
  {p : Perm (Inside s) // ∀ u, p.SameCycle ⟨v, s.2⟩ u}

private def orbitSet {V : Type} [Fintype V] (σ : Perm V) (v : V) : CycleSet v := by
  classical
  exact ⟨Finset.univ.filter (σ.SameCycle v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩⟩

private theorem mem_orbitSet {V : Type} [Fintype V] (σ : Perm V) (v u : V) :
    u ∈ (orbitSet σ v).1 ↔ σ.SameCycle v u := by
  classical
  simp [orbitSet]

private theorem preserves {V : Type} {v : V} (σ : Perm V) (s : CycleSet v)
    (h : ∀ u, u ∈ s.1 ↔ σ.SameCycle v u) (u : V) : σ u ∈ s.1 ↔ u ∈ s.1 :=
  (h _).trans (Perm.sameCycle_apply_right.trans (h _).symm)

private def parts {V : Type} {v : V} (σ : Perm V) (s : CycleSet v)
    (h : ∀ u, u ∈ s.1 ↔ σ.SameCycle v u) : SingleCycle s × Perm (Outside s) :=
  (⟨σ.subtypePerm (preserves σ s h), fun u ↦
    Perm.sameCycle_subtypePerm.mpr ((h u.1).mp u.2)⟩,
    σ.subtypePerm fun u ↦ not_congr (preserves σ s h u))

private def join {V : Type} {v : V} {s : CycleSet v} (L : SingleCycle s)
    (R : Perm (Outside s)) : Perm V := by
  classical
  exact L.1.subtypeCongr R

private theorem join_inside {V : Type} {v : V} {s : CycleSet v} (L : SingleCycle s)
    (R : Perm (Outside s)) (u : Inside s) : join L R u.1 = (L.1 u).1 := by
  classical
  exact Perm.subtypeCongr.left_apply_subtype _ _ u

private theorem join_outside {V : Type} {v : V} {s : CycleSet v} (L : SingleCycle s)
    (R : Perm (Outside s)) (u : Outside s) : join L R u.1 = (R u).1 := by
  classical
  exact Perm.subtypeCongr.right_apply_subtype _ _ u

private theorem join_preserves {V : Type} {v : V} {s : CycleSet v} (L : SingleCycle s)
    (R : Perm (Outside s)) (u : V) : join L R u ∈ s.1 ↔ u ∈ s.1 := by
  classical
  by_cases hu : u ∈ s.1
  · rw [join_inside L R ⟨u, hu⟩]
    exact iff_of_true (L.1 ⟨u, hu⟩).2 hu
  · rw [join_outside L R ⟨u, hu⟩]
    exact iff_of_false (R ⟨u, hu⟩).2 hu

private theorem join_sameCycle {V : Type} [Finite V] {v : V} {s : CycleSet v}
    (L : SingleCycle s) (R : Perm (Outside s)) (u : V) :
    u ∈ s.1 ↔ (join L R).SameCycle v u := by
  constructor
  · intro hu
    have he : (join L R).subtypePerm (join_preserves L R) = L.1 :=
      Equiv.ext fun w ↦ Subtype.ext (join_inside L R w)
    apply (Perm.sameCycle_subtypePerm (h := join_preserves L R)
      (x := ⟨v, s.2⟩) (y := ⟨u, hu⟩)).mp
    rw [he]
    exact L.2 _
  · rintro h
    obtain ⟨j, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction j with
    | zero => simpa using s.2
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply, join_preserves]
      exact ih

private theorem join_parts {V : Type} {v : V} (σ : Perm V) (s : CycleSet v)
    (h : ∀ u, u ∈ s.1 ↔ σ.SameCycle v u) :
    join (parts σ s h).1 (parts σ s h).2 = σ := by
  classical
  ext u
  by_cases hu : u ∈ s.1
  · exact join_inside _ _ ⟨u, hu⟩
  · exact join_outside _ _ ⟨u, hu⟩

private theorem parts_join {V : Type} [Finite V] {v : V} {s : CycleSet v}
    (L : SingleCycle s) (R : Perm (Outside s)) :
    parts (join L R) s (join_sameCycle L R) = (L, R) := by
  refine Prod.ext (Subtype.ext (Equiv.ext fun u ↦ Subtype.ext (join_inside L R u))) ?_
  exact Equiv.ext fun u ↦ Subtype.ext (join_outside L R u)

private def cut {V : Type} [Fintype V] (v : V) (σ : Perm V) :
    Σ s : CycleSet v, SingleCycle s × Perm (Outside s) :=
  ⟨orbitSet σ v, parts σ (orbitSet σ v) (mem_orbitSet σ v)⟩

private theorem cut_eq {V : Type} [Fintype V] {v : V} (σ : Perm V) (s : CycleSet v)
    (h : ∀ u, u ∈ s.1 ↔ σ.SameCycle v u) : cut v σ = ⟨s, parts σ s h⟩ := by
  have hs : s = orbitSet σ v :=
    Subtype.ext (Finset.ext fun u ↦ (h u).trans (mem_orbitSet σ v u).symm)
  subst s
  rfl

/-- The orbit of the distinguished label determines both components. -/
def splitAtVertex {V : Type} [Fintype V] (v : V) :
    Perm V ≃ Σ s : CycleSet v, SingleCycle s × Perm (Outside s) where
  toFun := cut v
  invFun x := join x.2.1 x.2.2
  left_inv σ := join_parts σ (orbitSet σ v) (mem_orbitSet σ v)
  right_inv := by
    rintro ⟨s, L, R⟩
    rw [cut_eq (join L R) s (join_sameCycle L R), parts_join]

private theorem transitive_iff_cycleType {V : Type} [Fintype V] [DecidableEq V] (v : V)
    (σ : Perm V) (hn : 2 ≤ Fintype.card V) :
    (∀ u, σ.SameCycle v u) ↔ σ.cycleType = {Fintype.card V} := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  constructor
  · intro h
    have hon : σ.IsCycleOn Set.univ :=
      ⟨Set.bijOn_univ.mpr σ.bijective, fun u _ w _ ↦ (h u).symm.trans (h w)⟩
    have hm (u : V) : σ u ≠ u := hon.apply_ne Set.nontrivial_univ (Set.mem_univ _)
    have hc : σ.IsCycle := ⟨v, hm v, fun {u} _ ↦ h u⟩
    have hs : σ.support = Finset.univ := Finset.eq_univ_of_forall fun u ↦
      Perm.mem_support.mpr (hm u)
    rw [hc.cycleType, hs, Finset.card_univ]
  · intro h
    have hc : σ.IsCycle := Perm.card_cycleType_eq_one.mp (by rw [h]; rfl)
    have hcard := σ.sum_cycleType
    rw [h, Multiset.sum_singleton] at hcard
    have hs : σ.support = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, hcard])
    exact fun u ↦ hc.sameCycle (Perm.mem_support.mp (by simp [hs]))
      (Perm.mem_support.mp (by simp [hs]))

theorem card_singleCycle {V : Type} [Fintype V] (v : V)
    [Fintype {σ : Perm V // ∀ u, σ.SameCycle v u}] :
    Fintype.card {σ : Perm V // ∀ u, σ.SameCycle v u} = (Fintype.card V - 1).factorial := by
  classical
  by_cases hn : 2 ≤ Fintype.card V
  · let T := ({σ | σ.cycleType = {Fintype.card V}} : Finset (Perm V))
    have e : {σ : Perm V // ∀ u, σ.SameCycle v u} ≃ T :=
      Equiv.subtypeEquivRight fun σ ↦ by
        simpa [T] using transitive_iff_cycleType v σ hn
    rw [Fintype.card_congr e, Fintype.card_coe]
    have hcard := Perm.card_of_cycleType_singleton (α := V) hn (le_refl (Fintype.card V))
    simpa [T] using hcard
  · have hc : Fintype.card V ≤ 1 := by omega
    let : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hc
    let : Unique {σ : Perm V // ∀ u, σ.SameCycle v u} := {
      default := ⟨1, fun u ↦ Subsingleton.elim u v ▸ .rfl⟩
      uniq := fun σ ↦ Subtype.ext (Equiv.ext fun u ↦ Subsingleton.elim _ _) }
    rw [Fintype.card_unique, show Fintype.card V - 1 = 0 by omega, Nat.factorial_zero]


end
end A319940CycleRecurrence
open Equiv
open scoped BigOperators

namespace A319940CycleRecurrence

open A319940DecoratedCycles

noncomputable section

def cycleProduct {V : Type} [Finite V] (w : ℕ → ℤ) (σ : Perm V) : ℤ := by
  letI : Fintype (CycleClass σ) := Fintype.ofFinite _
  exact ∏ q : CycleClass σ, w (Nat.card (CycleMember σ q))

private theorem outside_sameCycle_iff {V : Type} {v : V} {s : CycleSet v} (L : SingleCycle s)
    (R : Perm (Outside s)) (u w : Outside s) :
    (join L R).SameCycle u.1 w.1 ↔ R.SameCycle u w := by
  let h (x : V) := not_congr (join_preserves L R x)
  have he : (join L R).subtypePerm h = R :=
    Equiv.ext fun x ↦ Subtype.ext (join_outside L R x)
  simpa only [he] using (Perm.sameCycle_subtypePerm (h := h) (x := u) (y := w)).symm

private def outsideLift {V : Type} {v : V} {s : CycleSet v} (L : SingleCycle s)
    (R : Perm (Outside s)) : CycleClass R → CycleClass (join L R) :=
  Quotient.map Subtype.val (fun u w h ↦ (outside_sameCycle_iff L R u w).mpr h)

private theorem outsideLift_classOf {V : Type} {v : V} {s : CycleSet v} (L : SingleCycle s)
    (R : Perm (Outside s)) (u : Outside s) :
    outsideLift L R (classOf R u) = classOf (join L R) u.1 := rfl

private def joinClass {V : Type} {v : V} {s : CycleSet v} (L : SingleCycle s)
    (R : Perm (Outside s)) : Option (CycleClass R) → CycleClass (join L R)
  | none => classOf (join L R) v
  | some q => outsideLift L R q

private theorem anchor_ne_outside {V : Type} [Finite V] {v : V} {s : CycleSet v}
    (L : SingleCycle s) (R : Perm (Outside s)) (q : CycleClass R) :
    classOf (join L R) v ≠ outsideLift L R q := by
  refine Quotient.inductionOn q fun u ↦ ?_
  intro h
  change classOf (join L R) v = classOf (join L R) u.1 at h
  exact u.2 ((join_sameCycle L R u.1).mpr (classOf_eq_iff.mp h))

private def joinClasses {V : Type} [Finite V] {v : V} {s : CycleSet v} (L : SingleCycle s)
    (R : Perm (Outside s)) : Option (CycleClass R) ≃ CycleClass (join L R) := by
  classical
  apply Equiv.ofBijective (joinClass L R)
  constructor
  · intro q r h
    cases q with
    | none =>
      cases r with
      | none => rfl
      | some r => exact (anchor_ne_outside L R r h).elim
    | some q =>
      cases r with
      | none => exact (anchor_ne_outside L R q h.symm).elim
      | some r =>
        congr 1
        change outsideLift L R q = outsideLift L R r at h
        revert h
        refine Quotient.inductionOn₂ q r fun u w h ↦ ?_
        exact classOf_eq_iff.mpr ((outside_sameCycle_iff L R u w).mp (classOf_eq_iff.mp h))
  · intro q
    let u := q.out
    by_cases h : u ∈ s.1
    · refine ⟨none, ?_⟩
      exact (classOf_eq_iff.mpr ((join_sameCycle L R u).mp h)).trans (classOf_out q)
    · exact ⟨some (classOf R ⟨u, h⟩), classOf_out q⟩

private theorem card_anchor_class {V : Type} [Finite V] {v : V} {s : CycleSet v}
    (L : SingleCycle s) (R : Perm (Outside s)) :
    Nat.card (CycleMember (join L R) (classOf (join L R) v)) = Nat.card (Inside s) := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun u ↦
    (classOf_eq_iff.trans ⟨Perm.SameCycle.symm, Perm.SameCycle.symm⟩).trans
      (join_sameCycle L R u).symm

private theorem card_outside_class {V : Type} [Finite V] {v : V} {s : CycleSet v}
    (L : SingleCycle s) (R : Perm (Outside s)) (q : CycleClass R) :
    Nat.card (CycleMember (join L R) (outsideLift L R q)) = Nat.card (CycleMember R q) := by
  refine Quotient.inductionOn q fun u ↦ ?_
  change Nat.card (CycleMember (join L R) (classOf (join L R) u.1)) =
    Nat.card (CycleMember R (classOf R u))
  have hside (w : CycleMember (join L R) (classOf (join L R) u.1)) : w.1 ∉ s.1 := by
    intro hw
    exact u.2 ((join_sameCycle L R u.1).mpr
      (((join_sameCycle L R w.1).mp hw).trans (classOf_eq_iff.mp w.2)))
  exact Nat.card_congr {
    toFun := fun w ↦ ⟨⟨w.1, hside w⟩, classOf_eq_iff.mpr
      ((outside_sameCycle_iff L R _ _).mp (classOf_eq_iff.mp w.2))⟩
    invFun := fun w ↦ ⟨w.1.1, classOf_eq_iff.mpr
      ((outside_sameCycle_iff L R _ _).mpr (classOf_eq_iff.mp w.2))⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
  }

theorem cycleProduct_join {V : Type} [Finite V] {v : V} {s : CycleSet v} (w : ℕ → ℤ)
    (L : SingleCycle s) (R : Perm (Outside s)) :
    cycleProduct w (join L R) = w s.1.card * cycleProduct w R := by
  classical
  let : Fintype (CycleClass (join L R)) := Fintype.ofFinite _
  let : Fintype (CycleClass R) := Fintype.ofFinite _
  unfold cycleProduct
  let f (q : CycleClass (join L R)) := w (Nat.card (CycleMember (join L R) q))
  change (∏ q, f q) = _
  rw [← Equiv.prod_comp (joinClasses L R) f, Fintype.prod_option]
  have hs : Nat.card (Inside s) = s.1.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [show f (joinClasses L R none) = w s.1.card by
    change w (Nat.card (CycleMember (join L R) (classOf (join L R) v))) = _
    rw [card_anchor_class, hs]]
  congr 1
  exact Finset.prod_congr rfl fun q _ ↦ congrArg w (card_outside_class L R q)

private def transportPerm {V U : Type} (e : V ≃ U) : Perm V ≃* Perm U where
  toEquiv := e.permCongr
  map_mul' a b := by ext v; simp [Equiv.permCongr_apply, Perm.mul_apply]

private theorem transported_sameCycle {V U : Type} (e : V ≃ U) (σ : Perm V) (x y : V) :
    (transportPerm e σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  have h (k : ℤ) : ((transportPerm e σ) ^ k) (e x) = e ((σ ^ k) x) := by
    rw [← map_zpow]
    change (e.permCongr (σ ^ k)) (e x) = _
    simp
  unfold Perm.SameCycle
  exact exists_congr fun k ↦ by rw [h, e.injective.eq_iff]

private def transportClass {V U : Type} (e : V ≃ U) (σ : Perm V) :
    CycleClass σ ≃ CycleClass (transportPerm e σ) :=
  Quotient.congr e fun x y ↦ (transported_sameCycle e σ x y).symm

theorem cycleProduct_transport {V U : Type} [Finite V] [Finite U]
    (e : V ≃ U) (w : ℕ → ℤ) (σ : Perm V) :
    cycleProduct w (transportPerm e σ) = cycleProduct w σ := by
  classical
  let : Fintype (CycleClass σ) := Fintype.ofFinite _
  let : Fintype (CycleClass (transportPerm e σ)) := Fintype.ofFinite _
  unfold cycleProduct
  symm
  apply Fintype.prod_equiv (transportClass e σ)
  intro q
  apply congrArg w
  exact Nat.card_congr (e.subtypeEquiv fun u ↦
    (transportClass e σ).injective.eq_iff.symm)

def weightedSum (V : Type) [Fintype V] (w : ℕ → ℤ) : ℤ := by
  classical
  exact ∑ σ : Perm V, cycleProduct w σ

theorem weightedSum_transport {V U : Type} [Fintype V] [Fintype U]
    (e : V ≃ U) (w : ℕ → ℤ) : weightedSum V w = weightedSum U w := by
  classical
  unfold weightedSum
  exact Fintype.sum_equiv (transportPerm e).toEquiv _ _
    fun σ ↦ (cycleProduct_transport e w σ).symm

theorem weightedSum_zero (w : ℕ → ℤ) : weightedSum (Fin 0) w = 1 := by
  classical
  unfold weightedSum cycleProduct
  simp

private theorem card_outside {V : Type} [Fintype V] {v : V} (s : CycleSet v)
    [Fintype (Outside s)] : Fintype.card (Outside s) = Fintype.card V - s.1.card := by
  classical
  let e : Outside s ≃ ↥(s.1ᶜ : Finset V) :=
    Equiv.subtypeEquivRight fun u ↦ Finset.mem_compl.symm
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_compl]

private theorem sum_fintype_irrel {X : Type} (I J : Fintype X) (f : X → ℤ) :
    (∑ x ∈ @Finset.univ X I, f x) = ∑ x ∈ @Finset.univ X J, f x := by
  cases Subsingleton.elim I J
  rfl

theorem weightedSum_subsets {V : Type} [Fintype V] (v : V) (w : ℕ → ℤ) :
    letI : Fintype (CycleSet v) := Fintype.ofFinite _
    weightedSum V w = ∑ s : CycleSet v,
      w s.1.card * ((s.1.card - 1).factorial : ℤ) *
        weightedSum (Fin (Fintype.card V - s.1.card)) w := by
  classical
  let : Fintype (CycleSet v) := Fintype.ofFinite _
  let : ∀ s : CycleSet v, Fintype (Outside s) := fun _ ↦ Fintype.ofFinite _
  let : ∀ s : CycleSet v, Fintype (SingleCycle s) := fun _ ↦ Fintype.ofFinite _
  unfold weightedSum at ⊢
  calc
    _ = ∑ x : Σ s : CycleSet v, SingleCycle s × Perm (Outside s),
        w x.1.1.card * cycleProduct w x.2.2 := by
      refine Fintype.sum_equiv (splitAtVertex v) _ _ fun σ ↦ ?_
      let x := splitAtVertex v σ
      have h := cycleProduct_join w x.2.1 x.2.2
      change cycleProduct w ((splitAtVertex v).symm x) = _ at h
      simpa only [x, Equiv.symm_apply_apply] using h
    _ = _ := by
      rw [Fintype.sum_sigma (fun x : Σ s : CycleSet v, SingleCycle s × Perm (Outside s) ↦
        w x.1.1.card * cycleProduct w x.2.2)]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      change (∑ _ : SingleCycle s, ∑ R : Perm (Outside s), w s.1.card * cycleProduct w R) = _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      have hc : Fintype.card (SingleCycle s) = (s.1.card - 1).factorial := by
        simpa only [Fintype.card_coe] using card_singleCycle (⟨v, s.2⟩ : Inside s)
      rw [hc]
      let e := (Fintype.equivFin (Outside s)).trans (finCongr (card_outside s))
      have hsum : (∑ R : Perm (Outside s), cycleProduct w R) =
          ∑ R : Perm (Fin (Fintype.card V - s.1.card)), cycleProduct w R :=
        Fintype.sum_equiv (transportPerm e).toEquiv (cycleProduct w) (cycleProduct w)
          fun R ↦ (cycleProduct_transport e w R).symm
      rw [hsum]
      let S := (∑ R : Perm (Fin (Fintype.card V - s.1.card)), cycleProduct w R)
      calc
        _ = w s.1.card * ((s.1.card - 1).factorial : ℤ) * S := by
          change ((s.1.card - 1).factorial : ℤ) * (w s.1.card * S) = _
          ring
        _ = _ := congrArg (fun z : ℤ ↦ w s.1.card * ((s.1.card - 1).factorial : ℤ) * z)
          (sum_fintype_irrel _ _ (cycleProduct w))

private def eraseVertex {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    CycleSet v ≃ ↥((Finset.univ.erase v : Finset V).powerset) where
  toFun s := ⟨s.1.erase v, Finset.mem_powerset.mpr (Finset.erase_subset_erase v
    (Finset.subset_univ _))⟩
  invFun s := ⟨insert v s.1, Finset.mem_insert_self _ _⟩
  left_inv s := Subtype.ext (Finset.insert_erase s.2)
  right_inv s := Subtype.ext (Finset.erase_insert (fun h ↦
    Finset.notMem_erase v Finset.univ ((Finset.mem_powerset.mp s.2) h)))

theorem weightedSum_succ (n : ℕ) (w : ℕ → ℤ) :
    weightedSum (Fin (n + 1)) w =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * (j.factorial : ℤ) *
        w (j + 1) * weightedSum (Fin (n - j)) w := by
  classical
  let v : Fin (n + 1) := 0
  let B : Finset (Fin (n + 1)) := Finset.univ.erase v
  let e := eraseVertex v
  let f (k : ℕ) := w (k + 1) * (k.factorial : ℤ) * weightedSum (Fin (n - k)) w
  have hB : B.card = n := by simp [B]
  let : Fintype (CycleSet v) := Fintype.ofFinite _
  rw [weightedSum_subsets v]
  calc
    _ = ∑ s : B.powerset, f s.1.card := by
      apply Fintype.sum_equiv e
      intro s
      have h := Finset.card_erase_add_one s.2
      rw [Fintype.card_fin]
      change w s.1.card * ((s.1.card - 1).factorial : ℤ) *
        weightedSum (Fin (n + 1 - s.1.card)) w = f (s.1.erase v).card
      rw [← h, Nat.add_sub_cancel, Nat.add_sub_add_right]
    _ = ∑ s ∈ B.powerset, f s.card := Finset.sum_coe_sort B.powerset (fun s ↦ f s.card)
    _ = _ := by
      trans ∑ j ∈ Finset.range (B.card + 1), ∑ s ∈ B.powersetCard j, f s.card
      · rw [Finset.powerset_card_disjiUnion]
        exact Finset.sum_disjiUnion _ _ _
      rw [hB]
      apply Finset.sum_congr rfl
      intro j _
      rw [show (∑ s ∈ B.powersetCard j, f s.card) = ∑ _s ∈ B.powersetCard j, f j by
        exact Finset.sum_congr rfl fun s hs ↦ congrArg f (Finset.mem_powersetCard.mp hs).2]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hB]
      dsimp [f]
      ring


end
end A319940CycleRecurrence
open PowerSeries Equiv
open scoped BigOperators

namespace A319940Finish

open A319940DecoratedCycles A319940DividingPrime A319940CycleRecurrence

noncomputable section

def Enumeration : Prop :=
  ∀ (V : Type) [Fintype V] [Fintype (Config V)] (P : PowerSeries ℤ), constantCoeff P = 0 →
    ((∑ D : Config V, weight (fun j ↦ coeff j P) D : ℤ) : ℚ) =
      ((Fintype.card V).factorial : ℚ) *
        coeff (Fintype.card V) (row (Fintype.card V) (P.map (Int.castRingHom ℚ)))

theorem pointed_row (hcount : Enumeration) (n : ℕ) (P : PowerSeries ℤ)
    (_hn : 0 < n) (hP : constantCoeff P = 0)
    (hlower : ∀ f : ℕ, 0 < f → f < n → coeff f (row f (P.map (Int.castRingHom ℚ))) = 0) :
    ∃ z : ℤ, (z : ℚ) = (n : ℚ) * coeff n (row n (P.map (Int.castRingHom ℚ))) := by
  classical
  let V := Fin n
  let a : ℕ → ℤ := fun j ↦ coeff j P
  let W : Config V × V → ℤ := fun x ↦ weight a x.1
  let : Fintype (Config V) := Fintype.ofFinite _
  have hinv (g : Perm V) (x : Config V × V) : W (g • x) = W x :=
    weight_relabel a g x.1
  have hzero (g : Perm V) (hg : g ≠ 1) :
      letI : Fintype (MulAction.fixedBy (Config V × V) g) := Fintype.ofFinite _
      (∑ x : MulAction.fixedBy (Config V × V) g, W x.1) = 0 := by
    let : Fintype (MulAction.fixedBy (Config V × V) g) := Fintype.ofFinite _
    let : Fintype (Fixed g) := Fintype.ofFinite _
    let : Fintype (Moved g) := Fintype.ofFinite _
    let : Fintype (Config (Fixed g)) := Fintype.ofFinite _
    let : Fintype (MovedConfig g) := Fintype.ofFinite _
    change (∑ x : MulAction.fixedBy (Config V × V) g, weight a x.1.1) = 0
    rw [sum_pointed_fixed]
    by_cases hz : Fintype.card (Fixed g) = 0
    · simp [hz]
    · obtain ⟨v, hv⟩ : ∃ v, g v ≠ v := by
        by_contra! h
        exact hg (Equiv.ext h)
      have hlt : Fintype.card (Fixed g) < n := by
        have h := @Fintype.card_subtype_lt V _ (fun u ↦ g u = u) _ v hv
        simpa [V] using h
      have hl := hcount (Fixed g) P hP
      have hsum : (∑ D : Config (Fixed g), weight a D) = 0 := by
        rw [hlower _ (Nat.pos_of_ne_zero hz) hlt, mul_zero] at hl
        exact_mod_cast hl
      rw [hsum, zero_mul, zero_mul]
  obtain ⟨z, hz⟩ := A319940Burnside.identity_weight_divisible W hinv hzero
  have hcard : Fintype.card (Perm V) = n.factorial := by simp [V, Fintype.card_perm]
  rw [hcard] at hz
  have hw : (∑ x : Config V × V, W x) = (n : ℤ) * ∑ D : Config V, weight a D := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp [V, W]
  rw [hw] at hz
  have hq := congrArg (Int.cast : ℤ → ℚ) hz
  push_cast at hq
  have hh := hcount V P hP
  simp only [V, Fintype.card_fin] at hh
  change ((∑ D : Config V, weight a D : ℤ) : ℚ) = _ at hh
  push_cast at hh
  rw [hh] at hq
  have hnq : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  refine ⟨z, mul_left_cancel₀ hnq ?_⟩
  rw [← hq]
  ring

theorem integral_of_enumeration (hcount : Enumeration) (A : PowerSeries ℚ)
    (hA : OMA.S_oeis_a319940.IsSol A) (n : ℕ) : (coeff n A).den = 1 :=
  integrality_of_pointed_rows (pointed_row hcount) hA.1 hA.2 n

private theorem row_recurrence (t n : ℕ) (P : PowerSeries ℤ) (hP : constantCoeff P = 0) :
    let B := P.map (Int.castRingHom ℚ)
    coeff (n + 1) (row t B) * (n + 1 : ℚ) = ∑ j ∈ Finset.range (n + 1),
      (cycleWeight t (fun k ↦ coeff k P) (j + 1) : ℚ) * coeff (n - j) (row t B) := by
  let B := P.map (Int.castRingHom ℚ)
  let M := PowerSeries.mk (fun k ↦ (t : ℚ) ^ (k + 2) -
        (t : ℚ) * (k + 1 : ℕ) * coeff (k + 1) B)
  have hB : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, show coeff 0 B = _ from coeff_map _ _ _,
      coeff_zero_eq_constantCoeff_apply, hP]
    exact map_zero _
  have h := congrArg (coeff n) (derivative_row t B hB)
  change coeff n (PowerSeries.derivative ℚ (row t B)) = coeff n (row t B * M) at h
  rw [coeff_derivative, mul_comm (row t B) M, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k ↦
      coeff j M * coeff k (row t B))] at h
  change coeff (n + 1) (row t B) * (n + 1 : ℚ) = _
  rw [h]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  dsimp only [M, B, cycleWeight]
  rw [coeff_mk, coeff_map, pow_succ' (t : ℚ) (j + 1)]
  have hcast (m : ℤ) : Int.castRingHom ℚ m = (m : ℚ) := rfl
  simp only [hcast]
  push_cast
  ring

private theorem weightedSum_row (t n : ℕ) (P : PowerSeries ℤ) (hP : constantCoeff P = 0) :
    (weightedSum (Fin n) (cycleWeight t (fun k ↦ coeff k P)) : ℚ) =
      (n.factorial : ℚ) * coeff n (row t (P.map (Int.castRingHom ℚ))) := by
  let B := P.map (Int.castRingHom ℚ)
  let w := cycleWeight t (fun k ↦ coeff k P)
  have hB : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, show coeff 0 B = _ from coeff_map _ _ _,
      coeff_zero_eq_constantCoeff_apply, hP]
    exact map_zero _
  change (weightedSum (Fin n) w : ℚ) = (n.factorial : ℚ) * coeff n (row t B)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [weightedSum_zero, coeff_zero_eq_constantCoeff_apply, constantCoeff_row t B hB]
      simp
    | succ n =>
      rw [weightedSum_succ]
      push_cast
      calc
        _ = ∑ j ∈ Finset.range (n + 1), (n.factorial : ℚ) *
            ((w (j + 1) : ℚ) * coeff (n - j) (row t B)) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [ih (n - j) (by omega)]
          have hc : (n.choose j : ℚ) * j.factorial * (n - j).factorial = n.factorial := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
          rw [← hc]
          ring
        _ = _ := by
          rw [← Finset.mul_sum, ← row_recurrence t n P hP]
          rw [Nat.factorial_succ]
          push_cast
          ring

theorem enumeration : Enumeration := by
  classical
  intro V _ _ P hP
  let a := fun k ↦ coeff k P
  let w := cycleWeight (Fintype.card V) a
  let : ∀ σ : Perm V, Fintype (PermConfig σ) := fun _ ↦ Fintype.ofFinite _
  let : ∀ σ : Perm V, Fintype (CycleClass σ) := fun _ ↦ Fintype.ofFinite _
  let : ∀ (σ : Perm V) (q : CycleClass σ), Fintype (CycleMember σ q) := fun _ _ ↦
    Fintype.ofFinite _
  have hs : (∑ D : Config V, weight a D) = weightedSum V w := by
    let e := Equiv.sigmaFiberEquiv (fun D : Config V ↦ D.1.perm)
    rw [← Equiv.sum_comp e (weight a)]
    change (∑ x : Σ σ : Perm V, PermConfig σ, weight a x.2.1) = weightedSum V w
    rw [Fintype.sum_sigma' (fun (_ : Perm V) (D : PermConfig _) ↦ weight a D.1)]
    unfold weightedSum
    apply Finset.sum_congr rfl
    intro σ _
    rw [sum_fixed_permutation σ a]
    unfold cycleProduct
    exact Finset.prod_congr rfl fun q _ ↦ congrArg w (Nat.card_eq_fintype_card (α := CycleMember σ q)).symm
  change ((∑ D : Config V, weight a D : ℤ) : ℚ) = _
  rw [hs, weightedSum_transport (Fintype.equivFin V)]
  exact weightedSum_row _ _ P hP

theorem a319940_integral (A : PowerSeries ℚ) (hA : OMA.S_oeis_a319940.IsSol A) (n : ℕ) :
    (coeff n A).den = 1 :=
  integral_of_enumeration enumeration A hA n


end
end A319940Finish

theorem OMA.solution : OMA.R_oeis_a319940_R1.H1 :=
  A319940Finish.a319940_integral
