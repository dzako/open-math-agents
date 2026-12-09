import OMAReductions.R_Green60_green_60_R2

private lemma pow_ge_rpow_of_nat_pow_le (a b k : ℕ) (hk : 0 < k) (h : a ^ (k + 1) ≤ b ^ k) :
    (b : ℝ) ≥ (a : ℝ) ^ (1 + 1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hle_real : (a : ℝ) ^ (k + 1) ≤ (b : ℝ) ^ k := by exact_mod_cast h
  have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
  have hpow : ((a : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k = (a : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul ha_nn]
    have hexp : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hk_pos.ne']
    rw [hexp, Real.rpow_natCast]
  by_contra hlt
  push_neg at hlt
  have hpow_lt : (b : ℝ) ^ k < ((a : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k :=
    pow_lt_pow_left₀ hlt hb_nn hk.ne'
  rw [hpow] at hpow_lt
  linarith

theorem OMA.solution : OMA.R_Green60_green_60_R2.H1 := by
  rintro ⟨k, hk, hbound⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact ⟨1 / (k : ℝ), div_pos one_pos hk_pos, fun A hAsq hAcard =>
    pow_ge_rpow_of_nat_pow_le A.card _ k hk (hbound A hAsq hAcard)⟩
