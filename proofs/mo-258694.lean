import OMAStatements.S_mo_258694

-- Problem: MO 258694 (no prime p satisfies 126 - 126^0.525 ≤ p ≤ 126)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_258694.main := by
  rintro ⟨p, hp, hlo, hhi⟩
  -- 126 ^ 0.525 = 126 ^ (21/40) < 13, since 126 ^ 21 < 13 ^ 40
  have hpow : (126 : ℝ) ^ (0.525 : ℝ) < 13 := by
    have h21 : (126 : ℝ) ^ (21 : ℕ) < (13 : ℝ) ^ (40 : ℕ) := by norm_num
    have hpos : (0 : ℝ) ≤ 126 := by norm_num
    have key : ((126 : ℝ) ^ ((21 : ℝ) / 40)) ^ (40 : ℕ) = (126 : ℝ) ^ (21 : ℕ) := by
      rw [← Real.rpow_natCast ((126 : ℝ) ^ ((21 : ℝ) / 40)) 40, ← Real.rpow_mul hpos]
      norm_num
    have hlt : ((126 : ℝ) ^ ((21 : ℝ) / 40)) ^ (40 : ℕ) < (13 : ℝ) ^ (40 : ℕ) := by
      rw [key]; exact h21
    have hbase : (0 : ℝ) ≤ (126 : ℝ) ^ ((21 : ℝ) / 40) := Real.rpow_nonneg hpos _
    have h13 := (pow_lt_pow_iff_left₀ hbase (by norm_num : (0 : ℝ) ≤ 13)
      (by norm_num : (40 : ℕ) ≠ 0)).mp hlt
    rwa [show (0.525 : ℝ) = 21 / 40 by norm_num]
  -- hence p > 113 and p ≤ 126
  have hp114 : 114 ≤ p := by
    have h1 : (113 : ℝ) < (126 : ℝ) - (126 : ℝ) ^ (0.525 : ℝ) := by linarith
    have h2 : (113 : ℝ) < (p : ℝ) := lt_of_lt_of_le h1 hlo
    have h3 : (113 : ℕ) < p := by exact_mod_cast h2
    omega
  have hp126 : p ≤ 126 := by exact_mod_cast hhi
  interval_cases p <;> norm_num at hp
