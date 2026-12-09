import OMAReductions.R_mse_922134_R1

open Filter Topology
open scoped BigOperators

/-!
Proof of `OMA.R_mse_922134_R1.H2` via elementary bounds on `Real.Gamma` over `[1, 2]`,
the functional equation `Real.Gamma_add_one`, and elementary bounds on `Real.log (n !)`.
-/

private lemma gamma_Icc_bounds :
    ∃ cLo cHi : ℝ, 0 < cLo ∧ cLo ≤ cHi ∧
      ∀ y ∈ Set.Icc (1 : ℝ) 2, cLo ≤ Real.Gamma y ∧ Real.Gamma y ≤ cHi := by
  have hcont : ContinuousOn Real.Gamma (Set.Icc (1 : ℝ) 2) := by
    intro y hy
    have hdiff : DifferentiableAt ℝ Real.Gamma y := by
      apply Real.differentiableAt_Gamma
      intro m heq
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [hy.1]
    exact hdiff.continuousAt.continuousWithinAt
  have hne : (Set.Icc (1 : ℝ) 2).Nonempty := ⟨1, by norm_num⟩
  obtain ⟨yMin, hyMin, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨yMax, hyMax, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hpos : 0 < Real.Gamma yMin := Real.Gamma_pos_of_pos (by linarith [hyMin.1])
  have hle : Real.Gamma yMin ≤ Real.Gamma yMax := hmin hyMax
  exact ⟨Real.Gamma yMin, Real.Gamma yMax, hpos, hle, fun y hy => ⟨hmin hy, hmax hy⟩⟩

private lemma gamma_add_nat_eq (y : ℝ) (hy : 1 ≤ y) :
    ∀ k : ℕ, Real.Gamma (y + k) = (∏ i ∈ Finset.range k, (y + i)) * Real.Gamma y
  | 0 => by simp
  | k + 1 => by
      have hne : y + (k : ℝ) ≠ 0 := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne, gamma_add_nat_eq y hy k,
        Finset.prod_range_succ]
      ring

private lemma factorial_eq_prod_range (k : ℕ) :
    (k.factorial : ℝ) = ∏ i ∈ Finset.range k, ((i : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Finset.prod_range_succ, ih]
      ring

private lemma factorial_succ_eq_prod_range (k : ℕ) :
    ((k + 1).factorial : ℝ) = ∏ i ∈ Finset.range k, ((i : ℝ) + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ih]
      push_cast
      ring

private lemma gamma_factorial_bounds {cLo cHi : ℝ}
    (hcLo : 0 < cLo)
    (hB : ∀ y ∈ Set.Icc (1 : ℝ) 2, cLo ≤ Real.Gamma y ∧ Real.Gamma y ≤ cHi)
    {x : ℝ} (hx : 2 ≤ x) :
    ((⌊x⌋₊ - 1).factorial : ℝ) * cLo ≤ Real.Gamma x ∧
      Real.Gamma x ≤ (⌊x⌋₊.factorial : ℝ) * cHi := by
  set m : ℕ := ⌊x⌋₊
  have hm2 : 2 ≤ m := Nat.le_floor (by norm_num; exact hx)
  set k : ℕ := m - 1
  have hk1 : k + 1 = m := by omega
  set y : ℝ := x - (k : ℝ)
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hm_eq : (m : ℝ) = (k : ℝ) + 1 := by
    rw [← hk1]; push_cast; ring
  have hy_mem : y ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hxy : y + (k : ℝ) = x := by simp only [y]; ring
  rw [← hxy, gamma_add_nat_eq y hy_mem.1 k]
  obtain ⟨hyLo, hyHi⟩ := hB y hy_mem
  have hprod_lo : (k.factorial : ℝ) ≤ ∏ i ∈ Finset.range k, (y + i) := by
    rw [factorial_eq_prod_range k]
    refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
    linarith [hy_mem.1]
  have hprod_hi : ∏ i ∈ Finset.range k, (y + i) ≤ ((k + 1).factorial : ℝ) := by
    rw [factorial_succ_eq_prod_range k]
    refine Finset.prod_le_prod (fun i _ => by
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith [hy_mem.1]) fun i _ => ?_
    linarith [hy_mem.2]
  have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range k, (y + i) :=
    Finset.prod_nonneg fun i _ => by
      have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith [hy_mem.1]
  rw [hk1] at hprod_hi
  constructor
  · exact mul_le_mul hprod_lo hyLo hcLo.le hprod_nonneg
  · exact mul_le_mul hprod_hi hyHi (Real.Gamma_pos_of_pos (by linarith [hy_mem.1])).le
      (by positivity)

private lemma factorial_le_pow_self (n : ℕ) : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      have h1 : (n : ℝ) ^ n ≤ ((n + 1 : ℕ) : ℝ) ^ n := by
        gcongr
        omega
      calc ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)
          ≤ ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ n := by gcongr
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ n := by gcongr
        _ = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ n := rfl

private lemma log_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  calc Real.log (n.factorial : ℝ)
      ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log hfac_pos (factorial_le_pow_self n)
    _ = (n : ℝ) * Real.log (n : ℝ) := Real.log_pow (n : ℝ) n

private lemma factorial_eq_prod_range_add_one (n : ℕ) :
    n.factorial = ∏ i ∈ Finset.range n, (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, Nat.factorial_succ, ih]; ring

private lemma log_factorial_ge {n K : ℕ} (hK : 2 ≤ K) (hn : K ≤ n) :
    (1 - 1 / (K : ℝ)) * (n : ℝ) * (Real.log (n : ℝ) - Real.log (K : ℝ)) ≤
      Real.log (n.factorial : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq : n / K ≤ n := Nat.div_le_self n K
  have hsplit : (n.factorial : ℝ) =
      (∏ i ∈ Finset.range (n / K), ((i + 1 : ℕ) : ℝ)) *
        (∏ i ∈ Finset.Ico (n / K) n, ((i + 1 : ℕ) : ℝ)) := by
    have hnat : n.factorial =
        (∏ i ∈ Finset.range (n / K), (i + 1)) * (∏ i ∈ Finset.Ico (n / K) n, (i + 1)) := by
      rw [Finset.prod_range_mul_prod_Ico (fun i => i + 1) hq, ← factorial_eq_prod_range_add_one]
    exact_mod_cast hnat
  have hnat_pos : 0 < ∏ i ∈ Finset.range (n / K), (i + 1) :=
    Finset.prod_pos fun i _ => by omega
  have hleft : (1 : ℝ) ≤ ∏ i ∈ Finset.range (n / K), ((i + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hnat_pos
  have hright : ((n : ℝ) / (K : ℝ)) ^ (n - n / K) ≤
      ∏ i ∈ Finset.Ico (n / K) n, ((i + 1 : ℕ) : ℝ) := by
    have hconst : ((n : ℝ) / (K : ℝ)) ^ (n - n / K) =
        ∏ _i ∈ Finset.Ico (n / K) n, ((n : ℝ) / (K : ℝ)) := by
      rw [Finset.prod_const, Nat.card_Ico]
    rw [hconst]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    rw [div_le_iff₀ hK_pos]
    have hmod := Nat.div_add_mod n K
    have hmod_lt : n % K < K := Nat.mod_lt n (by omega)
    have hnat_ineq : n ≤ (i + 1) * K := by
      have : n < (n / K + 1) * K := by nlinarith
      nlinarith
    exact_mod_cast hnat_ineq
  have hpow_le : ((n : ℝ) / (K : ℝ)) ^ (n - n / K) ≤ (n.factorial : ℝ) := by
    rw [hsplit]
    calc ((n : ℝ) / (K : ℝ)) ^ (n - n / K)
        = 1 * ((n : ℝ) / (K : ℝ)) ^ (n - n / K) := (one_mul _).symm
      _ ≤ (∏ i ∈ Finset.range (n / K), ((i + 1 : ℕ) : ℝ)) *
            (∏ i ∈ Finset.Ico (n / K) n, ((i + 1 : ℕ) : ℝ)) :=
          mul_le_mul hleft hright (by positivity) (by positivity)
  have hdiv_pos : 0 < (n : ℝ) / (K : ℝ) := div_pos hn_pos hK_pos
  have hpow_pos : 0 < ((n : ℝ) / (K : ℝ)) ^ (n - n / K) := pow_pos hdiv_pos _
  have hlog_pow : ((n - n / K : ℕ) : ℝ) * Real.log ((n : ℝ) / (K : ℝ)) ≤
      Real.log (n.factorial : ℝ) := by
    calc ((n - n / K : ℕ) : ℝ) * Real.log ((n : ℝ) / (K : ℝ))
        = Real.log (((n : ℝ) / (K : ℝ)) ^ (n - n / K)) := (Real.log_pow _ _).symm
      _ ≤ Real.log (n.factorial : ℝ) := Real.log_le_log hpow_pos hpow_le
  have h1le_div : 1 ≤ (n : ℝ) / (K : ℝ) := by
    rw [one_le_div hK_pos]
    exact_mod_cast hn
  have hlog_div_nonneg : 0 ≤ Real.log ((n : ℝ) / (K : ℝ)) := Real.log_nonneg h1le_div
  have hcoef : (1 - 1 / (K : ℝ)) * (n : ℝ) ≤ ((n - n / K : ℕ) : ℝ) := by
    rw [Nat.cast_sub hq]
    have hq_le : ((n / K : ℕ) : ℝ) ≤ (n : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hK_pos]
      exact_mod_cast Nat.div_mul_le_self n K
    linarith [show (1 - 1 / (K : ℝ)) * (n : ℝ) = (n : ℝ) - (n : ℝ) / (K : ℝ) by ring]
  have hmul := mul_le_mul_of_nonneg_right hcoef hlog_div_nonneg
  rw [Real.log_div hn_pos.ne' hK_pos.ne'] at hmul hlog_pow
  exact hmul.trans hlog_pow

private lemma tendsto_floor_sub_div_self (k : ℕ) :
    Tendsto (fun x : ℝ => ((⌊x⌋₊ - k : ℕ) : ℝ) / x) atTop (𝓝 1) := by
  have ht1 : Tendsto (fun x : ℝ => 1 - ((k : ℝ) + 1) / x) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at ht1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop ((k : ℝ) + 1)] with x hx
    have hx_pos : 0 < x := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hk_le : k ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
    rw [Nat.cast_sub hk_le]
    have hfl : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    rw [le_div_iff₀ hx_pos]
    have hmul : (1 - ((k : ℝ) + 1) / x) * x = x - ((k : ℝ) + 1) := by
      field_simp [hx_pos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    rw [div_le_one hx_pos]
    have hsub : ((⌊x⌋₊ - k : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.sub_le ⌊x⌋₊ k
    exact hsub.trans (Nat.floor_le hx_pos.le)

private lemma tendsto_log_floor_sub_div_log (k : ℕ) :
    Tendsto (fun x : ℝ => Real.log ((⌊x⌋₊ - k : ℕ) : ℝ) / Real.log x) atTop (𝓝 1) := by
  have hratio := tendsto_floor_sub_div_self k
  have hlog_ratio : Tendsto (fun x : ℝ => Real.log (((⌊x⌋₊ - k : ℕ) : ℝ) / x)) atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  rw [Real.log_one] at hlog_ratio
  have hquot : Tendsto (fun x : ℝ => Real.log (((⌊x⌋₊ - k : ℕ) : ℝ) / x) / Real.log x)
      atTop (𝓝 0) := by
    simpa using hlog_ratio.div_atTop Real.tendsto_log_atTop
  have hsum : Tendsto (fun x : ℝ => 1 + Real.log (((⌊x⌋₊ - k : ℕ) : ℝ) / x) / Real.log x)
      atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hquot
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop ((k : ℝ) + 3)] with x hx
  have hx_pos : 0 < x := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hx1 : 1 < x := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
  have hnk_pos : (0 : ℝ) < ((⌊x⌋₊ - k : ℕ) : ℝ) := by
    have hle : k + 1 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast (by omega : 0 < ⌊x⌋₊ - k)
  rw [Real.log_div hnk_pos.ne' hx_pos.ne']
  field_simp [hlog_ne]
  ring

private lemma tendsto_log_gamma_div :
    Tendsto (fun x : ℝ => Real.log (Real.Gamma x) / (x * Real.log x)) atTop (𝓝 1) := by
  obtain ⟨cLo, cHi, hcLo, hcLo_le, hB⟩ := gamma_Icc_bounds
  have hcHi : 0 < cHi := lt_of_lt_of_le hcLo hcLo_le
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K0, hK0⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < ε / 2)
  set K : ℕ := K0 + 2
  have hK2 : 2 ≤ K := by omega
  have hK_inv : 1 / (K : ℝ) < ε / 2 := by
    have hK_ge : (K0 + 1 : ℝ) ≤ (K : ℝ) := by norm_cast; omega
    have hpos0 : (0 : ℝ) < (K0 : ℝ) + 1 := by positivity
    exact lt_of_le_of_lt (one_div_le_one_div_of_le hpos0 hK_ge) hK0
  have hupper : Tendsto (fun x : ℝ =>
      ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) + Real.log cHi) / (x * Real.log x)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => ((⌊x⌋₊ - 0 : ℕ) : ℝ) / x) atTop (𝓝 1) :=
      tendsto_floor_sub_div_self 0
    have h2 : Tendsto (fun x : ℝ => Real.log ((⌊x⌋₊ - 0 : ℕ) : ℝ) / Real.log x) atTop (𝓝 1) :=
      tendsto_log_floor_sub_div_log 0
    have h3 : Tendsto (fun x : ℝ => Real.log cHi / (x * Real.log x)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have h1_le : 1 ≤ Real.log x := by
        rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hx)]
        exact hx
      have hx_nonneg : 0 ≤ x := le_trans (Real.exp_pos 1).le hx
      calc x = x * 1 := (mul_one x).symm
        _ ≤ x * Real.log x := mul_le_mul_of_nonneg_left h1_le hx_nonneg
    have hcomb := (h1.mul h2).add h3
    rw [one_mul, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_ne : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    simp only [Nat.sub_zero]
    field_simp [hx_pos.ne', hlog_ne]
  have hlower : Tendsto (fun x : ℝ =>
      ((1 - 1 / (K : ℝ)) * ((⌊x⌋₊ - 1 : ℕ) : ℝ) *
        (Real.log ((⌊x⌋₊ - 1 : ℕ) : ℝ) - Real.log (K : ℝ)) + Real.log cLo) /
        (x * Real.log x)) atTop (𝓝 (1 - 1 / (K : ℝ))) := by
    have h1 := tendsto_floor_sub_div_self 1
    have h2 : Tendsto (fun x : ℝ =>
        (Real.log ((⌊x⌋₊ - 1 : ℕ) : ℝ) - Real.log (K : ℝ)) / Real.log x) atTop (𝓝 1) := by
      have hsub := (tendsto_log_floor_sub_div_log 1).sub
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop :
          Tendsto (fun x : ℝ => Real.log (K : ℝ) / Real.log x) atTop (𝓝 0))
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hlog_ne : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
      field_simp [hlog_ne]
    have h3 : Tendsto (fun x : ℝ => Real.log cLo / (x * Real.log x)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      have h1_le : 1 ≤ Real.log x := by
        rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hx)]
        exact hx
      have hx_nonneg : 0 ≤ x := le_trans (Real.exp_pos 1).le hx
      calc x = x * 1 := (mul_one x).symm
        _ ≤ x * Real.log x := mul_le_mul_of_nonneg_left h1_le hx_nonneg
    have hcomb := ((tendsto_const_nhds (x := 1 - 1 / (K : ℝ))).mul h1 |>.mul h2).add h3
    rw [mul_one, mul_one, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_ne : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hx_pos.ne', hlog_ne]
  have hup_ev : ∀ᶠ x in atTop,
      ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) + Real.log cHi) / (x * Real.log x) < 1 + ε :=
    hupper.eventually (Iio_mem_nhds (by linarith))
  have hlo_ev : ∀ᶠ x in atTop,
      1 - ε <
        ((1 - 1 / (K : ℝ)) * ((⌊x⌋₊ - 1 : ℕ) : ℝ) *
          (Real.log ((⌊x⌋₊ - 1 : ℕ) : ℝ) - Real.log (K : ℝ)) + Real.log cLo) /
          (x * Real.log x) :=
    hlower.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((eventually_ge_atTop ((K : ℝ) + 2)).and (hup_ev.and hlo_ev))
  refine ⟨M, fun x hx => ?_⟩
  obtain ⟨hxK, hup_x, hlo_x⟩ := hM x hx
  have hx2 : 2 ≤ x := by
    have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    linarith
  have hm_ge : K + 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hm1 : 1 ≤ ⌊x⌋₊ := by omega
  have hn1 : 1 ≤ ⌊x⌋₊ - 1 := by omega
  have hnK : K ≤ ⌊x⌋₊ - 1 := by omega
  obtain ⟨hgam_lo, hgam_hi⟩ := gamma_factorial_bounds hcLo hB hx2
  have hgam_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (by linarith)
  have hfac1_pos : (0 : ℝ) < ((⌊x⌋₊ - 1).factorial : ℝ) :=
    by exact_mod_cast Nat.factorial_pos (⌊x⌋₊ - 1)
  have hfac2_pos : (0 : ℝ) < (⌊x⌋₊.factorial : ℝ) :=
    by exact_mod_cast Nat.factorial_pos ⌊x⌋₊
  have hlog_gam_lo : Real.log ((⌊x⌋₊ - 1).factorial : ℝ) + Real.log cLo ≤
      Real.log (Real.Gamma x) := by
    rw [← Real.log_mul hfac1_pos.ne' hcLo.ne']
    exact Real.log_le_log (mul_pos hfac1_pos hcLo) hgam_lo
  have hlog_gam_hi : Real.log (Real.Gamma x) ≤
      Real.log (⌊x⌋₊.factorial : ℝ) + Real.log cHi := by
    rw [← Real.log_mul hfac2_pos.ne' hcHi.ne']
    exact Real.log_le_log hgam_pos hgam_hi
  have hxlog_pos : 0 < x * Real.log x := mul_pos (by linarith) (Real.log_pos (by linarith))
  have hdiv_up : Real.log (Real.Gamma x) / (x * Real.log x) < 1 + ε := by
    calc Real.log (Real.Gamma x) / (x * Real.log x)
        ≤ (Real.log (⌊x⌋₊.factorial : ℝ) + Real.log cHi) / (x * Real.log x) :=
          div_le_div_of_nonneg_right hlog_gam_hi hxlog_pos.le
      _ ≤ ((⌊x⌋₊ : ℝ) * Real.log (⌊x⌋₊ : ℝ) + Real.log cHi) / (x * Real.log x) :=
          div_le_div_of_nonneg_right (add_le_add (log_factorial_le hm1) le_rfl) hxlog_pos.le
      _ < 1 + ε := hup_x
  have hdiv_lo : 1 - ε < Real.log (Real.Gamma x) / (x * Real.log x) := by
    calc 1 - ε
        < ((1 - 1 / (K : ℝ)) * ((⌊x⌋₊ - 1 : ℕ) : ℝ) *
            (Real.log ((⌊x⌋₊ - 1 : ℕ) : ℝ) - Real.log (K : ℝ)) + Real.log cLo) /
            (x * Real.log x) := hlo_x
      _ ≤ (Real.log ((⌊x⌋₊ - 1).factorial : ℝ) + Real.log cLo) / (x * Real.log x) :=
          div_le_div_of_nonneg_right (add_le_add (log_factorial_ge hK2 hnK) le_rfl) hxlog_pos.le
      _ ≤ Real.log (Real.Gamma x) / (x * Real.log x) :=
          div_le_div_of_nonneg_right hlog_gam_lo hxlog_pos.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

theorem OMA.solution : OMA.R_mse_922134_R1.H2 := by
  dsimp only [OMA.R_mse_922134_R1.H2]
  set scale := fun n : ℕ => ((n : ℝ) + 2) / Real.log ((n : ℝ) + 2)
  set index := fun x : ℝ => ⌊Real.log (Real.Gamma x)⌋₊
  have hgam := tendsto_log_gamma_div
  have hxlog : Tendsto (fun x : ℝ => x * Real.log x) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have h1_le : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hx)]
      exact hx
    have hx_nonneg : 0 ≤ x := le_trans (Real.exp_pos 1).le hx
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * Real.log x := mul_le_mul_of_nonneg_left h1_le hx_nonneg
  have hlog_gam_top : Tendsto (fun x : ℝ => Real.log (Real.Gamma x)) atTop atTop := by
    have hhalf : ∀ᶠ x in atTop, (1 / 2 : ℝ) ≤ Real.log (Real.Gamma x) / (x * Real.log x) :=
      hgam.eventually (Ici_mem_nhds (by norm_num))
    refine tendsto_atTop_mono' atTop ?_ (hxlog.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hhalf, eventually_ge_atTop (Real.exp 1)] with x hx1 hx2
    have h1_le : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hx2)]
      exact hx2
    have hxlog_pos : 0 < x * Real.log x :=
      mul_pos (lt_of_lt_of_le (Real.exp_pos 1) hx2) (by linarith)
    exact (le_div_iff₀ hxlog_pos).mp hx1
  have hidx_top : Tendsto index atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlog_gam_top.eventually_ge_atTop (N : ℝ))
    exact ⟨M, fun x hx => Nat.le_floor (hM x hx)⟩
  refine ⟨hidx_top, ?_⟩
  have hidx_ratio : Tendsto (fun x : ℝ => ((index x : ℝ) + 2) / Real.log (Real.Gamma x))
      atTop (𝓝 1) := by
    have hlo : Tendsto (fun x : ℝ => 1 - 1 / Real.log (Real.Gamma x)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_gam_top)
    have hhi : Tendsto (fun x : ℝ => 1 + 2 / Real.log (Real.Gamma x)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_gam_top)
    rw [sub_zero] at hlo
    rw [add_zero] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hlog_gam_top.eventually (eventually_ge_atTop (1 : ℝ))] with x hx
      have hfl : Real.log (Real.Gamma x) - 1 < (index x : ℝ) := by
        linarith [Nat.lt_floor_add_one (Real.log (Real.Gamma x))]
      rw [le_div_iff₀ (by linarith)]
      have : (1 - 1 / Real.log (Real.Gamma x)) * Real.log (Real.Gamma x) =
          Real.log (Real.Gamma x) - 1 := by
        field_simp [(by linarith : Real.log (Real.Gamma x) ≠ 0)]
      linarith
    · filter_upwards [hlog_gam_top.eventually (eventually_ge_atTop (1 : ℝ))] with x hx
      have hfl : (index x : ℝ) ≤ Real.log (Real.Gamma x) := Nat.floor_le (by linarith)
      rw [div_le_iff₀ (by linarith)]
      have : (1 + 2 / Real.log (Real.Gamma x)) * Real.log (Real.Gamma x) =
          Real.log (Real.Gamma x) + 2 := by
        field_simp [(by linarith : Real.log (Real.Gamma x) ≠ 0)]
      linarith
  have hnum : Tendsto (fun x : ℝ => ((index x : ℝ) + 2) / (x * Real.log x)) atTop (𝓝 1) := by
    have hmul := hidx_ratio.mul hgam
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hlog_gam_top.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_ge_atTop (Real.exp 1)] with x hxg hx2
    have hxg_ne : Real.log (Real.Gamma x) ≠ 0 := by linarith
    field_simp [hxg_ne]
  have hlog_log : Tendsto (fun x : ℝ => Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      refine ⟨(max B 0) ^ 2, fun t ht => ?_⟩
      calc B ≤ max B 0 := le_max_left B 0
        _ = Real.sqrt ((max B 0) ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
    have htwo_div : Tendsto (fun t : ℝ => (2 : ℝ) / Real.sqrt t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have hbase : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo_div ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        exact div_nonneg (Real.log_nonneg ht) (by linarith)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have ht_pos : 0 < t := by linarith
        have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
        have hsq_mul : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
        have hlog_sq : Real.log t = 2 * Real.log (Real.sqrt t) := by
          conv_lhs => rw [← hsq_mul, ← sq, Real.log_pow]
          ring
        have hlog_le : Real.log (Real.sqrt t) ≤ Real.sqrt t := by
          linarith [Real.log_le_sub_one_of_pos hsq_pos]
        rw [div_le_div_iff₀ ht_pos hsq_pos, hlog_sq]
        nlinarith [hsq_pos]
    exact hbase.comp Real.tendsto_log_atTop
  have hlog_num : Tendsto (fun x : ℝ =>
      Real.log (((index x : ℝ) + 2) / (x * Real.log x)) / Real.log x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log (((index x : ℝ) + 2) / (x * Real.log x)))
        atTop (𝓝 (Real.log 1)) := (Real.continuousAt_log one_ne_zero).tendsto.comp hnum
    rw [Real.log_one] at h1
    exact h1.div_atTop Real.tendsto_log_atTop
  have hden : Tendsto (fun x : ℝ => Real.log ((index x : ℝ) + 2) / Real.log x) atTop (𝓝 1) := by
    have hcomb := ((tendsto_const_nhds (x := (1 : ℝ))).add hlog_log).add hlog_num
    rw [add_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlogx_ge : 1 ≤ Real.log x := by
      rw [Real.le_log_iff_exp_le hx_pos]
      exact hx
    have hlogx_pos : 0 < Real.log x := by linarith
    have hxlog_pos : 0 < x * Real.log x := mul_pos hx_pos hlogx_pos
    have hidx2_pos : 0 < (index x : ℝ) + 2 := by positivity
    have hratio_pos : 0 < ((index x : ℝ) + 2) / (x * Real.log x) :=
      div_pos hidx2_pos hxlog_pos
    have hprod_eq : (index x : ℝ) + 2 =
        (x * Real.log x) * (((index x : ℝ) + 2) / (x * Real.log x)) := by
      field_simp [hxlog_pos.ne']
    conv_rhs => rw [hprod_eq]
    rw [Real.log_mul hxlog_pos.ne' hratio_pos.ne', Real.log_mul hx_pos.ne' hlogx_pos.ne']
    field_simp [hlogx_pos.ne']
  have hmain := hnum.div hden one_ne_zero
  rw [div_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlogx_ge : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx_pos]
    exact hx
  have hlogx_ne : Real.log x ≠ 0 := by linarith
  have hlog_idx_ne : Real.log ((index x : ℝ) + 2) ≠ 0 := by
    have h2 : (1 : ℝ) < (index x : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (index x : ℝ) := Nat.cast_nonneg _
      linarith
    exact (Real.log_pos h2).ne'
  dsimp only [index, Pi.div_def]
  field_simp [hx_pos.ne', hlogx_ne, hlog_idx_ne]
