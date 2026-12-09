import OMAReductions.R_mo_119134_R1
open OMA.S_mo_119134
open Filter
open scoped Topology

private theorem invTwice : Tendsto (fun m : ℕ => 1 / (2 * (m : ℝ))) atTop (𝓝 0) := by
  simpa only [one_div,Function.comp_def] using (tendsto_inv_atTop_zero.comp
    (Tendsto.const_mul_atTop (show (0:ℝ) < 2 by norm_num) tendsto_natCast_atTop_atTop))

private theorem shiftedRatio {N : ℕ → ℕ} {c : ℝ}
    (hN : ∀ᶠ m : ℕ in atTop, (N m : ℝ) = (m : ℝ) + c) (k : ℕ) :
    Tendsto (fun m : ℕ => ((N m-k : ℕ) : ℝ) / (2 * (m : ℝ))) atTop (𝓝 (1/2)) := by
  have hNk : ∀ᶠ m : ℕ in atTop, k ≤ N m := by
    have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [ht (eventually_ge_atTop ((k:ℝ)-c)),hN] with m hm he
    change (k:ℝ)-c ≤ m at hm
    have hk : (k : ℝ) ≤ (N m : ℝ) := by rw [he]; linarith
    exact_mod_cast hk
  have hlim : Tendsto (fun m : ℕ => (1/2 : ℝ) + (c-(k:ℝ)) * (1 / (2 * (m : ℝ)))) atTop (𝓝 (1/2)) := by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add (invTwice.const_mul (c-(k:ℝ)))
  apply hlim.congr'
  filter_upwards [hN,hNk,eventually_ge_atTop (1:ℕ)] with m hN hNk hm
  rw [Nat.cast_sub hNk,hN]
  have hpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  field_simp (disch := positivity) <;> ring

private theorem scaledFalling {N : ℕ → ℕ} {c : ℝ}
    (hN : ∀ᶠ m : ℕ in atTop, (N m : ℝ) = (m : ℝ) + c) (k : ℕ) :
    Tendsto (fun m : ℕ => ((N m).descFactorial k : ℝ) / (2 * (m : ℝ))^k) atTop (𝓝 ((1/2)^k)) := by
  induction k with
  | zero => simp [Nat.descFactorial_zero]
  | succ k ih =>
    convert (shiftedRatio hN k).mul ih using 1
    · funext m
      rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ', div_mul_div_comm]
    · rw [pow_succ']

private theorem scaledChoose {N : ℕ → ℕ} {c : ℝ}
    (hN : ∀ᶠ m : ℕ in atTop, (N m : ℝ) = (m : ℝ) + c) (k : ℕ) :
    Tendsto (fun m : ℕ => ((N m).choose k : ℝ) * (1 / (2 * (m : ℝ)))^k)
      atTop (𝓝 ((1/2)^k / (k.factorial : ℝ))) := by
  convert (scaledFalling hN k).div_const (k.factorial : ℝ) using 1
  funext m
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_right_comm, mul_div_cancel_left₀ _ (by positivity : (k.factorial : ℝ) ≠ 0), div_pow, one_pow, mul_one_div]

private theorem chooseDominated {s N k : ℕ} (hs : 0 < s) (hN : N ≤ s) :
    (N.choose k : ℝ) * (1 / (s : ℝ)) ^ k ≤ 1 / (k.factorial : ℝ) := by
  have hfac : (0:ℝ) < k.factorial := by positivity
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have h : (k.factorial : ℝ)*(N.choose k : ℝ) ≤ (s : ℝ)^k := by
    exact_mod_cast (show k.factorial*N.choose k ≤ s^k by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hN _))
  rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (pow_pos hs' _) hfac,one_mul,mul_comm (N.choose k : ℝ)]
  exact h

private noncomputable def coinTerm (r s m k : ℕ) : ℝ :=
  if k < m-r-s+1 then
    ((m+r).choose k : ℝ) * ((m-r).choose (k+s) : ℝ) * (1 / (2 * (m : ℝ)))^(2*k+s) *
      (1 - 1 / (2 * (m : ℝ)))^(2*m-(2*k+s))
  else 0

private theorem coinAtom (r s k : ℕ) : Tendsto (fun m => coinTerm r s m k) atTop
    (𝓝 (Real.exp (-1) * (1 / ((2:ℝ)^(2*k+s) * (k.factorial:ℝ) * ((k+s).factorial:ℝ))))) := by
  have hp := scaledChoose (N := fun m => m+r) (c := r) (Eventually.of_forall fun m => by push_cast; rfl) k
  have hq := scaledChoose (N := fun m => m-r) (c := -(r:ℝ)) (by
    filter_upwards [eventually_ge_atTop r] with m hm
    rw [Nat.cast_sub hm,sub_eq_add_neg]) (k+s)
  let b (m : ℕ) : ℝ := 1 - 1 / (2*(m:ℝ))
  have hb : Tendsto b atTop (𝓝 1) := by simpa [b] using tendsto_const_nhds.sub invTwice
  have hbase : Tendsto (fun m : ℕ => b m ^ (2*m)) atTop (𝓝 (Real.exp (-1))) := by
    have twice : Tendsto (fun m : ℕ => 2*m) atTop atTop := by
      apply tendsto_atTop.2
      intro n
      filter_upwards [eventually_ge_atTop n] with m hm
      omega
    simpa only [Function.comp_def,Nat.cast_mul,Nat.cast_ofNat,neg_div,b,sub_eq_add_neg] using
      (Real.tendsto_one_add_div_pow_exp (-1)).comp twice
  have hneg : Tendsto (fun m : ℕ => (b m^(2*k+s))⁻¹) atTop (𝓝 1) := by
    simpa only [one_pow,inv_one] using
      (hb.pow (2*k+s)).inv₀ (by simp : (1:ℝ)^(2*k+s) ≠ 0)
  have hmul := (hp.mul hq).mul (hbase.mul hneg)
  have hlim : ((1/2:ℝ)^k / (k.factorial:ℝ)) * ((1/2:ℝ)^(k+s) / ((k+s).factorial:ℝ)) * (Real.exp (-1) * 1) =
      Real.exp (-1) * (1 / ((2:ℝ)^(2*k+s) * (k.factorial:ℝ) * ((k+s).factorial:ℝ))) := by
    rw [mul_one, div_mul_div_comm, ← pow_add, show k+(k+s)=2*k+s by omega, div_pow,one_pow]
    field_simp (disch := positivity) <;> ring
  rw [hlim] at hmul
  apply hmul.congr'
  filter_upwards [eventually_ge_atTop (r+s+k+1)] with m hm
  have hpos : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hbne : b m ≠ 0 := by
    have hh : (1:ℝ) / (2*(m:ℝ)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    exact (sub_pos.mpr hh).ne'
  rw [coinTerm,if_pos (show k < m-r-s+1 by omega), ← pow_sub₀ _ hbne (by omega : 2*k+s ≤ 2*m)]
  change _ = _ * b m^(2*m-(2*k+s))
  rw [show 2*k+s = k+(k+s) by omega, pow_add (1/(2*(m:ℝ))) k (k+s)]
  ring

private theorem coinBound (r s : ℕ) : ∀ᶠ m : ℕ in atTop,
    ∀ k, ‖coinTerm r s m k‖ ≤ 1 / (k.factorial : ℝ) := by
  filter_upwards [eventually_ge_atTop (r+1)] with m hm k
  by_cases hk : k < m-r-s+1
  · have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hp : (0:ℝ) ≤ 1 / (2*(m:ℝ)) := by positivity
    have hq : (0:ℝ) ≤ 1 - 1/(2*(m:ℝ)) := sub_nonneg.mpr ((div_le_one (by positivity)).2 (by linarith))
    have hq' : 1 - 1/(2*(m:ℝ)) ≤ 1 := by linarith
    have hA := chooseDominated (N := m+r) (k := k) (s := 2*m) (by omega) (by omega)
    have hB := chooseDominated (N := m-r) (k := k+s) (s := 2*m) (by omega) (by omega)
    have hB' : (1:ℝ) / ((k+s).factorial:ℝ) ≤ 1 :=
      (div_le_one (by positivity)).2 (by exact_mod_cast (show 1 ≤ (k+s).factorial from Nat.factorial_pos _))
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hA hB
    rw [coinTerm,if_pos hk,Real.norm_of_nonneg (by positivity)]
    calc
      _ = (((m+r).choose k : ℝ) * (1/(2*(m:ℝ)))^k) *
          (((m-r).choose (k+s) : ℝ) * (1/(2*(m:ℝ)))^(k+s)) * (1-1/(2*(m:ℝ)))^(2*m-(2*k+s)) := by
        rw [show 2*k+s = k+(k+s) by omega,pow_add]; ac_rfl
      _ ≤ (1/(k.factorial:ℝ)) * 1 * 1 := by
        exact mul_le_mul (mul_le_mul hA (hB.trans hB') (by positivity) (by positivity))
          (pow_le_one₀ hq hq') (by positivity) (by positivity)
      _ = _ := by ring
  · simp [coinTerm,hk]

private theorem poisson119134 (r s : ℕ) : Tendsto (fun m => netGainProbability m r s) atTop
    (𝓝 (Real.exp (-1) * ∑' k : ℕ, 1 / ((2:ℝ)^(2*k+s) * (k.factorial:ℝ) * ((k+s).factorial:ℝ)))) := by
  have hsum : Summable (fun k : ℕ => (1:ℝ) / (k.factorial : ℝ)) := by
    simpa only [one_pow] using Real.summable_pow_div_factorial 1
  rw [← tsum_mul_left]
  have ht := tendsto_tsum_of_dominated_convergence hsum (coinAtom r s) (coinBound r s)
  apply ht.congr
  intro m
  rw [tsum_eq_sum (s := Finset.range (m-r-s+1)) (fun k hk => by exact if_neg (fun h => hk (Finset.mem_range.mpr h)))]
  unfold netGainProbability
  apply Finset.sum_congr rfl
  intro k hk
  simp [coinTerm, Finset.mem_range.mp hk]

theorem OMA.solution : OMA.R_mo_119134_R1.H1 := poisson119134
