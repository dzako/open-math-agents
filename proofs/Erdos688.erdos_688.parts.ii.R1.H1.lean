import OMAReductions.R_Erdos688_erdos_688_parts_ii_R1

-- Credit: @Oceanswave
/-! Nonnegativity of `Erdos688.epsilonFunction` and pure-`ℕ` prime-power sieve
upper bound for `Erdos688.erdos_688.parts.ii.R1.H1`. -/

open Filter Asymptotics

private lemma epsilonFunction_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ Erdos688.epsilonFunction n := by
  unfold Erdos688.epsilonFunction
  by_cases hne : {ε : ℝ | Erdos688.Erdos688Prop n ε}.Nonempty
  · have hzero : (0 : ℝ) ∈ {ε : ℝ | Erdos688.Erdos688Prop n ε} := by
      obtain ⟨ε₀, a, ha⟩ := hne
      refine ⟨a, fun m hm1 hmn => ?_⟩
      obtain ⟨p, hp, _, hpn, hmod⟩ := ha m hm1 hmn
      refine ⟨p, hp, ?_, hpn, hmod⟩
      rw [Real.rpow_zero]
      exact_mod_cast hp.one_lt
    have hbdd : BddAbove {ε : ℝ | Erdos688.Erdos688Prop n ε} := by
      refine ⟨1, fun ε hε => ?_⟩
      by_contra hgt
      push Not at hgt
      obtain ⟨a, ha⟩ := hε
      obtain ⟨p, _, hlt, hpn, _⟩ := ha 1 le_rfl (by omega)
      have hn1 : (n : ℝ) ≤ (n : ℝ) ^ ε := by
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hgt.le
      have hpr : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
      linarith
    exact le_csSup hbdd hzero
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

theorem OMA.solution : OMA.R_Erdos688_erdos_688_parts_ii_R1.H1 := by
  intro h2
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_ge (max (1 / c) 1)
  have hk1 : 1 ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1k_le : 1 / (k : ℝ) ≤ c := by
    rw [div_le_iff₀ hk_pos]
    have := (div_le_iff₀ hc).mp (le_trans (le_max_left _ _) hk)
    linarith
  obtain ⟨N, hN⟩ := h2 k hk1
  rw [eventually_atTop]
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hnn : 0 ≤ Erdos688.epsilonFunction n := epsilonFunction_nonneg hn2
  have hle : Erdos688.epsilonFunction n ≤ 1 / (k : ℝ) := by
    unfold Erdos688.epsilonFunction
    refine Real.sSup_le (fun ε hε => ?_) (by positivity)
    by_contra hgt
    push Not at hgt
    obtain ⟨a, ha⟩ := hε
    obtain ⟨m, hm1, hmn, huncov⟩ := hN n hnN a
    obtain ⟨p, hp, hlt, hpn, hmod⟩ := ha m hm1 hmn
    have hlt_inv : (n : ℝ) ^ (1 / (k : ℝ)) < (p : ℝ) := by
      have hmono : (n : ℝ) ^ (1 / (k : ℝ)) ≤ (n : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hgt.le
      exact lt_of_le_of_lt hmono hlt
    have hpow_r : (n : ℝ) < (p : ℝ) ^ k := by
      have h1 := pow_lt_pow_left₀ hlt_inv (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by omega : k ≠ 0)
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) k, ← Real.rpow_mul (Nat.cast_nonneg n),
        one_div_mul_cancel hk_pos.ne', Real.rpow_one] at h1
      exact h1
    have hpow_n : n < p ^ k := by exact_mod_cast hpow_r
    exact huncov p hp hpow_n hpn hmod
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), mul_one]
  exact hle.trans h1k_le
