import OMAStatements.S_mo_482430

namespace OMA.X_mo_482430

open OMA.S_mo_482430 Real Filter Asymptotics

lemma log_fact_le (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) ≤ 1 + ((m : ℝ) + 1) * Real.log m - m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have key : 1 / ((m:ℝ) + 1) ≤ Real.log ((m:ℝ) + 1) - Real.log m := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < m / (m + 1) by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at this
      have e : (m:ℝ) / (m + 1) - 1 = -(1 / ((m:ℝ) + 1)) := by field_simp; ring
      linarith
    have h2 : (1:ℝ) ≤ ((m:ℝ) + 1) * (Real.log ((m:ℝ) + 1) - Real.log m) := by
      have := mul_le_mul_of_nonneg_left key (by positivity : (0:ℝ) ≤ (m:ℝ) + 1)
      rwa [mul_one_div_cancel (by positivity)] at this
    push_cast
    nlinarith

lemma log_add_le (x j : ℝ) (hx : 0 < x) (hj : 0 ≤ j) : Real.log (x + j) ≤ Real.log x + j / x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (x + j) / x by positivity)
  rw [Real.log_div (by positivity) hx.ne'] at h
  have : (x + j) / x - 1 = j / x := by field_simp; ring
  linarith

lemma exp2_gt : (7:ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

lemma main_ineq (Lg : ℝ) (hL : 15 ≤ Lg) (r : ℕ) (hr1 : (r:ℝ) ≤ Real.exp 2 * Lg)
    (hr2 : Real.exp 2 * Lg < r + 1) :
    Real.exp 2 * Lg + 8 * Real.log Lg - 9 ≤
      Real.log ((((r + 1) * r).choose (r + 8) : ℕ) : ℝ) + ((r:ℝ) + 8) * Real.log Lg
        - Real.log ((r + 1).factorial : ℝ) - Real.log (r.factorial : ℝ) := by
  set a := Real.exp 2 * Lg with ha
  set rr : ℝ := (r : ℝ) with hrr
  have h7 := exp2_gt
  have ha100 : 101 < a := by nlinarith
  have hr100 : 100 ≤ rr := by linarith
  have hrN : 100 ≤ r := by
    have h : (100:ℝ) ≤ (r:ℝ) := hr100
    exact_mod_cast h
  have hrpos : 0 < rr := by linarith
  have hLpos : 0 < Lg := by linarith
  -- binomial lower bound
  have hsub : ((r + 1) * r + 1 - (r + 8) : ℕ) + 7 = r * r := by
    have : (r + 1) * r = r * r + r := by ring
    rw [this]
    have : 8 ≤ r * r := le_trans (by omega : 8 ≤ r) (Nat.le_mul_self r)
    omega
  have hsubR : (((r + 1) * r + 1 - (r + 8) : ℕ) : ℝ) = rr ^ 2 - 7 := by
    generalize hX : ((r + 1) * r + 1 - (r + 8) : ℕ) = X at hsub ⊢
    have h := congrArg (fun t : ℕ => (t : ℝ)) hsub
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
    rw [hrr]; nlinarith
  have hq : 0 < rr ^ 2 - 7 := by nlinarith
  have hC := Nat.pow_le_choose (α := ℝ) (r + 8) ((r + 1) * r)
  rw [hsubR] at hC
  have hCpos : (0:ℝ) < ((((r + 1) * r).choose (r + 8) : ℕ) : ℝ) := by
    have : r + 8 ≤ (r + 1) * r := by nlinarith
    exact_mod_cast Nat.choose_pos this
  have hlogC : ((r:ℝ) + 8) * Real.log (rr ^ 2 - 7) - Real.log ((r + 8).factorial : ℝ) ≤
      Real.log ((((r + 1) * r).choose (r + 8) : ℕ) : ℝ) := by
    have := Real.log_le_log (by positivity) hC
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at this
    push_cast at this
    linarith
  -- log (r^2 - 7) ≥ 2 log r - 7/(r^2-7)
  have hl1 : 2 * Real.log rr - 7 / (rr ^ 2 - 7) ≤ Real.log (rr ^ 2 - 7) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < (rr ^ 2 - 7) / rr ^ 2 by positivity)
    rw [Real.log_div hq.ne' (by positivity), Real.log_pow] at this
    have e : 1 - ((rr ^ 2 - 7) / rr ^ 2)⁻¹ = -(7 / (rr ^ 2 - 7)) := by
      field_simp; ring
    push_cast at this
    linarith
  have hl1' : (rr + 8) * (7 / (rr ^ 2 - 7)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hq]; nlinarith
  have hA : 2 * (rr * Real.log rr) + 16 * Real.log rr - 1 ≤ (rr + 8) * Real.log (rr ^ 2 - 7) := by
    have := mul_le_mul_of_nonneg_left hl1 (by positivity : (0:ℝ) ≤ rr + 8)
    nlinarith
  -- factorial bounds
  have hf8 := log_fact_le (r + 8) (by omega)
  have hf1 := log_fact_le (r + 1) (by omega)
  have hf0 := log_fact_le r (by omega)
  push_cast at hf8 hf1 hf0
  rw [← hrr] at hf8 hf1 hf0
  have hg8 : (rr + 8 + 1) * Real.log (rr + 8) ≤ rr * Real.log rr + 9 * Real.log rr + 9 := by
    have h := log_add_le rr 8 hrpos (by norm_num)
    have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ rr + 8 + 1)
    have e1 : (rr + 8 + 1) * (Real.log rr + 8 / rr) =
        rr * Real.log rr + 9 * Real.log rr + 8 + 72 / rr := by field_simp; ring
    have e2 : 72 / rr ≤ 1 := by rw [div_le_one hrpos]; linarith
    linarith
  have hg1 : (rr + 1 + 1) * Real.log (rr + 1) ≤ rr * Real.log rr + 2 * Real.log rr + 2 := by
    have h := log_add_le rr 1 hrpos (by norm_num)
    have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ rr + 1 + 1)
    have e1 : (rr + 1 + 1) * (Real.log rr + 1 / rr) =
        rr * Real.log rr + 2 * Real.log rr + 1 + 2 / rr := by field_simp; ring
    have e2 : 2 / rr ≤ 1 := by rw [div_le_one hrpos]; linarith
    linarith
  have hg0 : (rr + 1) * Real.log rr = rr * Real.log rr + Real.log rr := by ring
  -- the key concavity estimate
  have hlogr : Real.log rr ≤ 1 + Real.log Lg + rr / a := by
    have h := Real.log_le_sub_one_of_pos (show 0 < rr / a by positivity)
    rw [Real.log_div hrpos.ne' (by positivity), ha,
      Real.log_mul (Real.exp_pos 2).ne' hLpos.ne', Real.log_exp] at h
    rw [ha]; linarith
  have hF5a : rr * Real.log rr ≤ rr + rr * Real.log Lg + rr ^ 2 / a := by
    have := mul_le_mul_of_nonneg_left hlogr hrpos.le
    have e : rr * (1 + Real.log Lg + rr / a) = rr + rr * Real.log Lg + rr ^ 2 / a := by
      field_simp
    linarith
  have hF5b : a - 1 ≤ 2 * rr - rr ^ 2 / a := by
    rw [← sub_nonneg]
    have e : 2 * rr - rr ^ 2 / a - (a - 1) = (a - (a - rr) ^ 2) / a := by
      field_simp; ring
    rw [e]
    apply div_nonneg _ (by positivity)
    have h0 : 0 ≤ a - rr := by linarith
    have h1 : a - rr < 1 := by linarith
    nlinarith
  have hlogr0 : 0 ≤ Real.log rr := Real.log_nonneg (by linarith)
  have e8 : ((r:ℝ) + 8) * Real.log Lg = rr * Real.log Lg + 8 * Real.log Lg := by rw [hrr]; ring
  rw [e8]
  linarith

lemma eventually_lower :
    ∀ᶠ n : ℕ in atTop, Real.exp ((Real.exp 2 - 8) * Real.log n + 8 * Real.log (Real.log n) - 9)
      ≤ total n := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h15 : ∀ᶠ n : ℕ in atTop, 15 ≤ Real.log (n : ℝ) := hlog.eventually_ge_atTop 15
  have hcube : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ^ 3 ≤ (1 / 2) * (n : ℝ) := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (show (0:ℝ) < 1 / 2 by norm_num)
    have h' := tendsto_natCast_atTop_atTop.eventually h
    filter_upwards [h', h15] with n hn h15n
    have hnpos : (0:ℝ) ≤ n := by positivity
    simp only [norm_pow, Real.norm_eq_abs, id] at hn
    rw [abs_of_nonneg hnpos, abs_of_nonneg (by linarith)] at hn
    exact hn
  filter_upwards [h15, hcube] with n hL hc
  set Lg := Real.log (n : ℝ) with hLg
  have h7 := exp2_gt
  have hLpos : 0 < Lg := by linarith
  have hnpos : (0:ℝ) < n := by
    by_contra h
    push Not at h
    have : (n:ℝ) = 0 := le_antisymm h (by positivity)
    rw [hLg, this, Real.log_zero] at hL
    linarith
  set a := Real.exp 2 * Lg with ha
  set r := ⌊a⌋₊ with hr
  have ha0 : 0 ≤ a := by positivity
  have hr1 : (r:ℝ) ≤ a := Nat.floor_le ha0
  have hr2 : a < r + 1 := Nat.lt_floor_add_one a
  -- cutoff
  have hcut : (r:ℝ) + 1 < cutoff n := by
    unfold cutoff
    have hlogL2 : 1 ≤ Real.log (Real.log (n:ℝ) ^ 2) := by
      rw [← hLg, Real.log_pow]
      have : 1 ≤ Real.log Lg := by
        rw [Real.le_log_iff_exp_le hLpos]
        have := Real.exp_one_lt_d9
        linarith
      push_cast; linarith
    rw [← hLg] at hlogL2 ⊢
    rw [lt_div_iff₀ (by positivity)]
    have h1 : 8 * (n:ℝ) ≤ 8 * (n:ℝ) * Real.log (Lg ^ 2) := by
      have : (0:ℝ) ≤ 8 * n := by positivity
      nlinarith
    have h2 : ((r:ℝ) + 1) * Lg ^ 2 ≤ (Real.exp 2 * Lg + 1) * Lg ^ 2 := by
      have : (0:ℝ) ≤ Lg ^ 2 := by positivity
      nlinarith
    have h8 : Real.exp 2 < 8 := by
      have := Real.exp_one_lt_d9
      have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [e]; nlinarith [Real.exp_pos 1]
    have h3' : Real.exp 2 * Lg + 1 < 9 * Lg := by nlinarith
    have h3 : (Real.exp 2 * Lg + 1) * Lg ^ 2 < 9 * Lg ^ 3 := by
      have := mul_lt_mul_of_pos_right h3' (by positivity : (0:ℝ) < Lg ^ 2)
      nlinarith
    nlinarith
  have hM : r + 1 < ⌈cutoff n⌉₊ := by
    have := lt_of_lt_of_le hcut (Nat.le_ceil (cutoff n))
    exact_mod_cast this
  -- single term
  have hnonneg_s : ∀ s ∈ Finset.Icc (r + 8) ((r + 1) * r),
      (0:ℝ) ≤ (((r + 1) * r).choose s : ℝ) * (Lg / (n : ℝ)) ^ s := by
    intro s _; positivity
  have hterm_k : ∀ k ∈ Finset.Ico (r + 1) ⌈cutoff n⌉₊, (0:ℝ) ≤
      (n : ℝ) ^ (k + r) / ((k.factorial : ℝ) * (r.factorial : ℝ)) *
        (∑ s ∈ Finset.Icc (r + 8) (k * r), ((k * r).choose s : ℝ) * (Lg / (n : ℝ)) ^ s) /
        (n : ℝ) ^ k := by
    intro k _
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro s _; positivity
  have hterm_r : ∀ r' ∈ Finset.range ⌈cutoff n⌉₊, (0:ℝ) ≤
      ∑ k ∈ Finset.Ico (r' + 1) ⌈cutoff n⌉₊,
        (n : ℝ) ^ (k + r') / ((k.factorial : ℝ) * (r'.factorial : ℝ)) *
          (∑ s ∈ Finset.Icc (r' + 8) (k * r'), ((k * r').choose s : ℝ) * (Lg / (n : ℝ)) ^ s) /
          (n : ℝ) ^ k := by
    intro r' _
    apply Finset.sum_nonneg
    intro k _
    apply div_nonneg _ (by positivity)
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro s _; positivity
  have hstep1 := Finset.single_le_sum hterm_r (Finset.mem_range.2 (by omega : r < ⌈cutoff n⌉₊))
  have hstep2 := Finset.single_le_sum hterm_k
    (Finset.mem_Ico.2 ⟨le_refl _, hM⟩)
  have hs_mem : r + 8 ∈ Finset.Icc (r + 8) ((r + 1) * r) := by
    have h100 : 100 ≤ (r:ℝ) := by nlinarith
    have h100' : 100 ≤ r := by exact_mod_cast h100
    exact Finset.mem_Icc.2 ⟨le_refl _, by nlinarith⟩
  have hstep3 := Finset.single_le_sum hnonneg_s hs_mem
  -- value of the single term
  set C : ℝ := ((((r + 1) * r).choose (r + 8) : ℕ) : ℝ) with hC
  set Q : ℝ := C * Lg ^ (r + 8) / (((r + 1).factorial : ℝ) * (r.factorial : ℝ)) with hQ
  have hCpos : 0 < C := by
    have h100 : 100 ≤ (r:ℝ) := by nlinarith
    have h100' : 100 ≤ r := by exact_mod_cast h100
    have : r + 8 ≤ (r + 1) * r := by nlinarith
    rw [hC]; exact_mod_cast Nat.choose_pos this
  have hQpos : 0 < Q := by rw [hQ]; positivity
  have hval : (n : ℝ) ^ (r + 1 + r) / (((r + 1).factorial : ℝ) * (r.factorial : ℝ)) *
      (C * (Lg / (n : ℝ)) ^ (r + 8)) / (n : ℝ) ^ (r + 1) = Q / (n : ℝ) ^ 8 := by
    rw [hQ, div_pow]
    field_simp
    ring
  have hlogQ : a + 8 * Real.log Lg - 9 ≤ Real.log Q := by
    have hm := main_ineq Lg hL r hr1 hr2
    rw [hQ, Real.log_div (by positivity) (by positivity), Real.log_mul hCpos.ne' (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (by positivity)]
    push_cast
    rw [← ha] at hm
    linarith
  have hQbig : Real.exp (a + 8 * Real.log Lg - 9) ≤ Q := by
    calc Real.exp (a + 8 * Real.log Lg - 9) ≤ Real.exp (Real.log Q) := Real.exp_le_exp.2 hlogQ
      _ = Q := Real.exp_log hQpos
  have hn8 : (n : ℝ) ^ 8 = Real.exp (8 * Lg) := by
    rw [show (8:ℝ) * Lg = ((8:ℕ):ℝ) * Lg by norm_num, Real.exp_nat_mul, hLg,
      Real.exp_log hnpos]
  have hfinal : Real.exp ((Real.exp 2 - 8) * Lg + 8 * Real.log Lg - 9) ≤ Q / (n : ℝ) ^ 8 := by
    rw [hn8, le_div_iff₀ (Real.exp_pos _), ← Real.exp_add]
    have : (Real.exp 2 - 8) * Lg + 8 * Real.log Lg - 9 + 8 * Lg = a + 8 * Real.log Lg - 9 := by
      rw [ha]; ring
    rw [this]; exact hQbig
  unfold total
  rw [← hLg]
  have hs3 : C * (Lg / (n : ℝ)) ^ (r + 8) ≤
      ∑ s ∈ Finset.Icc (r + 8) ((r + 1) * r), (((r + 1) * r).choose s : ℝ) * (Lg / (n : ℝ)) ^ s := by
    rw [hC]; exact_mod_cast hstep3
  have hmono : (n : ℝ) ^ (r + 1 + r) / (((r + 1).factorial : ℝ) * (r.factorial : ℝ)) *
      (C * (Lg / (n : ℝ)) ^ (r + 8)) / (n : ℝ) ^ (r + 1) ≤
      (n : ℝ) ^ (r + 1 + r) / (((r + 1).factorial : ℝ) * (r.factorial : ℝ)) *
      (∑ s ∈ Finset.Icc (r + 8) ((r + 1) * r), (((r + 1) * r).choose s : ℝ) * (Lg / (n : ℝ)) ^ s) /
        (n : ℝ) ^ (r + 1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hs3 (by positivity)
  rw [hval] at hmono
  linarith

theorem key : ¬ (total =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (Real.exp 2 - 8))) := by
  intro h
  obtain ⟨c, hc⟩ := h.bound
  set c' := max c 1
  have hlog : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hbig : ∀ᶠ n : ℕ in atTop, (Real.log c' + 9) / 8 + 1 ≤ Real.log (Real.log (n : ℝ)) :=
    hlog.eventually_ge_atTop _
  have hpos : ∀ᶠ n : ℕ in atTop, (1 : ℕ) ≤ n := eventually_ge_atTop 1
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (hc.and (eventually_lower.and (hbig.and hpos))).exists
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn4
  have hc'pos : 0 < c' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hg : (n : ℝ) ^ (Real.exp 2 - 8) = Real.exp ((Real.exp 2 - 8) * Real.log n) := by
    rw [Real.rpow_def_of_pos hnpos, mul_comm]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hg, abs_of_pos (Real.exp_pos _)] at hn1
  have hlt : c' * Real.exp ((Real.exp 2 - 8) * Real.log n) <
      Real.exp ((Real.exp 2 - 8) * Real.log n + 8 * Real.log (Real.log n) - 9) := by
    have e : Real.exp ((Real.exp 2 - 8) * Real.log n + 8 * Real.log (Real.log n) - 9) =
        Real.exp (8 * Real.log (Real.log n) - 9) * Real.exp ((Real.exp 2 - 8) * Real.log n) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
    calc c' = Real.exp (Real.log c') := (Real.exp_log hc'pos).symm
      _ < Real.exp (8 * Real.log (Real.log n) - 9) := Real.exp_lt_exp.2 (by linarith)
  have hcc : c * Real.exp ((Real.exp 2 - 8) * Real.log n) ≤
      c' * Real.exp ((Real.exp 2 - 8) * Real.log n) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have := le_abs_self (total n)
  linarith

end OMA.X_mo_482430

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482430.main) := OMA.X_mo_482430.key
