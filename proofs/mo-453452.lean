import OMAStatements.S_mo_453452

-- Credit: @Oceanswave

/-!
In characteristic `p` over `ZMod p`, `f * g = (∑ j < p, X^j) * f^p`, and Frobenius gives
`(f^p).coeff k = f.coeff (k / p)` if `p ∣ k` and `0` otherwise. Multiplying by `∑ j < p, X^j`
therefore repeats each coefficient of `f` exactly `p` times: `(f * g).coeff n = f.coeff (n / p)`.
Hence `countValue (f * g) a N = p * countValue f a (N / p) + O(p)`, preserving equidistribution.
-/

open OMA.S_mo_453452 Filter PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_453452.main := by
  intro p hp f g hf _hg_eq hg
  have : Fact p.Prime := ⟨hp⟩
  have hC_inj : Function.Injective (PowerSeries.C (R := ZMod p)) := fun a b h => by
    simpa [PowerSeries.constantCoeff_C] using congrArg PowerSeries.constantCoeff h
  have : CharP (PowerSeries (ZMod p)) p := charP_of_injective_ringHom hC_inj p
  have hfg : f * g = (∑ j ∈ Finset.range p, PowerSeries.X ^ j) * f ^ p := by
    rw [hg, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
  have hpow (k : ℕ) : (f ^ p).coeff k = if p ∣ k then f.coeff (k / p) else 0 := by
    let P : PowerSeries (ZMod p) := ∑ i ∈ Finset.range (k + 1), C (f.coeff i) * X ^ i
    let r : PowerSeries (ZMod p) := f - P
    have hf_eq : f = P + r := by simp [r]
    have hr_dvd : (X : PowerSeries (ZMod p)) ^ (k + 1) ∣ r := by
      rw [X_pow_dvd_iff]
      intro m hm
      simp only [r, P, map_sub, map_sum, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single m]
      · simp
      · intro i _ him; simp [him.symm]
      · intro hm'; exact absurd (Finset.mem_range.mpr hm) hm'
    have hrp_coeff : (r ^ p).coeff k = 0 :=
      (X_pow_dvd_iff.mp (hr_dvd.trans (dvd_pow_self r hp.ne_zero))) k (Nat.lt_succ_self k)
    have hP_pow : P ^ p = ∑ i ∈ Finset.range (k + 1), C (f.coeff i) * X ^ (i * p) := by
      change frobenius (PowerSeries (ZMod p)) p P = _
      dsimp only [P]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frobenius_def, mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul]
    rw [hf_eq, add_pow_char, map_add, hrp_coeff, add_zero, hP_pow, map_sum]
    simp_rw [coeff_C_mul_X_pow]
    by_cases hd : p ∣ k
    · rw [if_pos hd, Finset.sum_eq_single (k / p)]
      · rw [if_pos (Nat.div_mul_cancel hd).symm, ← hf_eq]
      · intro i _ hi
        rw [if_neg]
        intro hki
        exact hi (by rw [hki, Nat.mul_div_cancel _ hp.pos])
      · intro hk_not
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self k p))) hk_not
    · rw [if_neg hd]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      intro hki
      exact hd ⟨i, by rw [hki, mul_comm]⟩
  have hcoeff (n : ℕ) : (f * g).coeff n = f.coeff (n / p) := by
    rw [hfg, Finset.sum_mul, map_sum]
    simp_rw [coeff_X_pow_mul']
    rw [Finset.sum_eq_single (n % p)]
    · rw [if_pos (Nat.mod_le n p), hpow]
      have hsub : n - n % p = p * (n / p) := by
        have := Nat.div_add_mod n p
        omega
      rw [hsub, if_pos (dvd_mul_right p (n / p)), Nat.mul_div_cancel_left _ hp.pos]
    · intro j hj hjn
      by_cases hle : j ≤ n
      · rw [if_pos hle, hpow, if_neg]
        rintro ⟨q, hq⟩
        have hlt : j < p := Finset.mem_range.mp hj
        have hmod : n % p = j := by
          have : n = j + p * q := by omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
        exact hjn hmod.symm
      · rw [if_neg hle]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.mod_lt n hp.pos)) hnot
  have hcount_mul (a : ZMod p) (q : ℕ) :
      countValue (f * g) a (p * q) = (p : ℝ) * countValue f a q := by
    induction q with
    | zero => simp [countValue]
    | succ q ih =>
      rw [Nat.mul_succ, countValue, Finset.sum_range_add]
      have htail :
          (∑ x ∈ Finset.range p, if (f * g).coeff (p * q + x) = a then (1 : ℝ) else 0) =
            (p : ℝ) * (if f.coeff q = a then 1 else 0) := by
        have h1 : ∀ x ∈ Finset.range p, (f * g).coeff (p * q + x) = f.coeff q := by
          intro x hx
          rw [hcoeff, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (Finset.mem_range.mp hx), add_zero]
        rw [Finset.sum_congr rfl fun x hx => by rw [h1 x hx], Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      change countValue (f * g) a (p * q) +
          (∑ x ∈ Finset.range p, if (f * g).coeff (p * q + x) = a then (1 : ℝ) else 0) = _
      rw [ih, htail]
      have hsucc : countValue f a (q + 1) = countValue f a q + if f.coeff q = a then 1 else 0 := by
        simp only [countValue, Finset.sum_range_succ]
      rw [hsucc]
      ring
  intro a
  let R : ℕ → ℝ := fun N =>
    ∑ x ∈ Finset.range (N % p), if (f * g).coeff (p * (N / p) + x) = a then 1 else 0
  have hsplit (N : ℕ) : countValue (f * g) a N = (p : ℝ) * countValue f a (N / p) + R N := by
    have hN : N = p * (N / p) + N % p := (Nat.div_add_mod N p).symm
    conv_lhs => rw [hN]
    rw [countValue, Finset.sum_range_add]
    exact congrArg (· + R N) (hcount_mul a (N / p))
  have hR_nonneg (N : ℕ) : 0 ≤ R N :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hR_le (N : ℕ) : R N ≤ (p : ℝ) := by
    calc R N ≤ ∑ _x ∈ Finset.range (N % p), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = ((N % p : ℕ) : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ (p : ℝ) := by exact_mod_cast (Nat.mod_lt N hp.pos).le
  have hdiv_atTop : Tendsto (fun N : ℕ => N / p) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b * p, fun N hN => (Nat.le_div_iff_mul_le hp.pos).mpr hN⟩
  have hmain : Tendsto (fun N : ℕ => countValue f a (N / p) / ((N / p : ℕ) : ℝ))
      atTop (nhds (1 / (p : ℝ))) := (hf a).comp hdiv_atTop
  have hR_zero : Tendsto (fun N : ℕ => R N / (N : ℝ)) atTop (nhds 0) :=
    squeeze_zero (fun N => div_nonneg (hR_nonneg N) (Nat.cast_nonneg N))
      (fun N => div_le_div_of_nonneg_right (hR_le N) (Nat.cast_nonneg N))
      (tendsto_const_div_atTop_nhds_zero_nat (p : ℝ))
  have hmod_zero : Tendsto (fun N : ℕ => ((N % p : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    squeeze_zero (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N))
      (fun N => div_le_div_of_nonneg_right
        (by exact_mod_cast (Nat.mod_lt N hp.pos).le) (Nat.cast_nonneg N))
      (tendsto_const_div_atTop_nhds_zero_nat (p : ℝ))
  have hratio : Tendsto (fun N : ℕ => (p : ℝ) * ((N / p : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) - ((N % p : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hmod_zero
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : (p : ℝ) * ((N / p : ℕ) : ℝ) + ((N % p : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.div_add_mod N p
    rw [show (1 : ℝ) = (N : ℝ) / (N : ℝ) by rw [div_self hN0], ← sub_div,
      show (N : ℝ) - ((N % p : ℕ) : ℝ) = (p : ℝ) * ((N / p : ℕ) : ℝ) by linarith]
  have hcomb : Tendsto (fun N : ℕ =>
      ((p : ℝ) * ((N / p : ℕ) : ℝ) / (N : ℝ)) * (countValue f a (N / p) / ((N / p : ℕ) : ℝ)) +
        R N / (N : ℝ)) atTop (nhds (1 / (p : ℝ))) := by
    simpa using (hratio.mul hmain).add hR_zero
  refine hcomb.congr' (eventually_atTop.mpr ⟨p, fun N hN => ?_⟩)
  have hq0 : ((N / p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos hN hp.pos).ne'
  dsimp only
  rw [hsplit N, add_div]
  congr 1
  calc (p : ℝ) * ((N / p : ℕ) : ℝ) / (N : ℝ) * (countValue f a (N / p) / ((N / p : ℕ) : ℝ))
      = (p : ℝ) * countValue f a (N / p) / (N : ℝ) * (((N / p : ℕ) : ℝ) / ((N / p : ℕ) : ℝ)) := by
          ring
    _ = (p : ℝ) * countValue f a (N / p) / (N : ℝ) := by rw [div_self hq0, mul_one]
