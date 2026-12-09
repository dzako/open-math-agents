import OMAStatements.S_arxiv_2409_02338

private lemma root_sub_ne_zero {s ρ ρ' : ℂ} (hsum : ρ + ρ' = s) (hmul : ρ * ρ' = 1)
    (hs : s ^ 2 ≠ 4) : ρ - ρ' ≠ 0 := by
  intro h
  have h1 : ρ = ρ' := sub_eq_zero.mp h
  subst h1
  apply hs
  have h2 : s = 2 * ρ := by linear_combination -hsum
  rw [h2]
  linear_combination 4 * hmul

private lemma root_quad {s ρ ρ' : ℂ} (hsum : ρ + ρ' = s) (hmul : ρ * ρ' = 1) :
    ρ ^ 2 - s * ρ + 1 = 0 := by
  linear_combination ρ * hsum - hmul

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02338.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk heven s hs ρ ρ' hsum hmul
    have hs2 : s ^ 2 = 1 := by
      rcases hs with rfl | rfl <;> norm_num
    have hne : ρ - ρ' ≠ 0 := root_sub_ne_zero hsum hmul (by rw [hs2]; norm_num)
    rw [div_eq_iff hne]
    have hq1 : ρ ^ 2 - s * ρ + 1 = 0 := root_quad hsum hmul
    have hq2 : ρ' ^ 2 - s * ρ' + 1 = 0 :=
      root_quad (by rw [add_comm]; exact hsum) (by rw [mul_comm]; exact hmul)
    have h3_1 : ρ ^ 3 = -s := by
      linear_combination (ρ + s) * hq1 + ρ * hs2
    have h3_2 : ρ' ^ 3 = -s := by
      linear_combination (ρ' + s) * hq2 + ρ' * hs2
    have h6_1 : ρ ^ 6 = 1 := by
      calc ρ ^ 6 = (ρ ^ 3) ^ 2 := by ring
        _ = (-s) ^ 2 := by rw [h3_1]
        _ = s ^ 2 := by ring
        _ = 1 := hs2
    have h6_2 : ρ' ^ 6 = 1 := by
      calc ρ' ^ 6 = (ρ' ^ 3) ^ 2 := by ring
        _ = (-s) ^ 2 := by rw [h3_2]
        _ = s ^ 2 := by ring
        _ = 1 := hs2
    have hdiv : k - 1 = 6 * ((k - 1) / 6) + (k - 1) % 6 := (Nat.div_add_mod (k - 1) 6).symm
    have hpow1 : ρ ^ (k - 1) = ρ ^ ((k - 1) % 6) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, h6_1, one_pow, one_mul]
    have hpow2 : ρ' ^ (k - 1) = ρ' ^ ((k - 1) % 6) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, h6_2, one_pow, one_mul]
    rw [hpow1, hpow2]
    rcases heven with ⟨t, ht⟩
    have hm : k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 4 := by omega
    rcases hm with hm | hm | hm
    · have hr : (k - 1) % 6 = 5 := by omega
      rw [hm, hr]
      norm_num
      calc ρ ^ 5 - ρ' ^ 5 = ρ ^ 3 * ρ ^ 2 - ρ' ^ 3 * ρ' ^ 2 := by ring
        _ = (-s) * ρ ^ 2 - (-s) * ρ' ^ 2 := by rw [h3_1, h3_2]
        _ = -s * (ρ + ρ') * (ρ - ρ') := by ring
        _ = -(s ^ 2) * (ρ - ρ') := by rw [hsum]; ring
        _ = ρ' - ρ := by rw [hs2]; ring
    · have hr : (k - 1) % 6 = 1 := by omega
      rw [hm, hr]
      norm_num
    · have hr : (k - 1) % 6 = 3 := by omega
      rw [hm, hr]
      norm_num
      rw [h3_1, h3_2]
      ring
  · intro k hk heven s hs ρ ρ' hsum hmul
    have hs2 : s ^ 2 = 2 := by
      rcases hs with rfl | rfl
      · norm_cast; exact Real.sq_sqrt (by norm_num)
      · rw [neg_sq]; norm_cast; exact Real.sq_sqrt (by norm_num)
    have hne : ρ - ρ' ≠ 0 := root_sub_ne_zero hsum hmul (by rw [hs2]; norm_num)
    rw [div_eq_iff hne]
    have hq1 : ρ ^ 2 - s * ρ + 1 = 0 := root_quad hsum hmul
    have hq2 : ρ' ^ 2 - s * ρ' + 1 = 0 :=
      root_quad (by rw [add_comm]; exact hsum) (by rw [mul_comm]; exact hmul)
    have h4_1 : ρ ^ 4 = -1 := by
      linear_combination (ρ ^ 2 + s * ρ + 1) * hq1 + ρ ^ 2 * hs2
    have h4_2 : ρ' ^ 4 = -1 := by
      linear_combination (ρ' ^ 2 + s * ρ' + 1) * hq2 + ρ' ^ 2 * hs2
    have h8_1 : ρ ^ 8 = 1 := by
      calc ρ ^ 8 = (ρ ^ 4) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [h4_1]
        _ = 1 := by norm_num
    have h8_2 : ρ' ^ 8 = 1 := by
      calc ρ' ^ 8 = (ρ' ^ 4) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [h4_2]
        _ = 1 := by norm_num
    have h2_sum : ρ ^ 2 + ρ * ρ' + ρ' ^ 2 = 1 := by
      calc ρ ^ 2 + ρ * ρ' + ρ' ^ 2 = (ρ + ρ') ^ 2 - ρ * ρ' := by ring
        _ = s ^ 2 - 1 := by rw [hsum, hmul]
        _ = 1 := by rw [hs2]; norm_num
    have h3_sub : ρ ^ 3 - ρ' ^ 3 = ρ - ρ' := by
      calc ρ ^ 3 - ρ' ^ 3 = (ρ - ρ') * (ρ ^ 2 + ρ * ρ' + ρ' ^ 2) := by ring
        _ = (ρ - ρ') * 1 := by rw [h2_sum]
        _ = ρ - ρ' := by ring
    have hdiv : k - 1 = 8 * ((k - 1) / 8) + (k - 1) % 8 := (Nat.div_add_mod (k - 1) 8).symm
    have hpow1 : ρ ^ (k - 1) = ρ ^ ((k - 1) % 8) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, h8_1, one_pow, one_mul]
    have hpow2 : ρ' ^ (k - 1) = ρ' ^ ((k - 1) % 8) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, h8_2, one_pow, one_mul]
    rw [hpow1, hpow2]
    rcases heven with ⟨t, ht⟩
    have hm : k % 8 = 0 ∨ k % 8 = 2 ∨ k % 8 = 4 ∨ k % 8 = 6 := by omega
    rcases hm with hm | hm | hm | hm
    · have hr : (k - 1) % 8 = 7 := by omega
      rw [hm, hr]
      norm_num
      calc ρ ^ 7 - ρ' ^ 7 = ρ ^ 4 * ρ ^ 3 - ρ' ^ 4 * ρ' ^ 3 := by ring
        _ = (-1) * ρ ^ 3 - (-1) * ρ' ^ 3 := by rw [h4_1, h4_2]
        _ = -(ρ ^ 3 - ρ' ^ 3) := by ring
        _ = -(ρ - ρ') := by rw [h3_sub]
        _ = ρ' - ρ := by ring
    · have hr : (k - 1) % 8 = 1 := by omega
      rw [hm, hr]
      norm_num
    · have hr : (k - 1) % 8 = 3 := by omega
      rw [hm, hr]
      norm_num
      exact h3_sub
    · have hr : (k - 1) % 8 = 5 := by omega
      rw [hm, hr]
      norm_num
      calc ρ ^ 5 - ρ' ^ 5 = ρ ^ 4 * ρ - ρ' ^ 4 * ρ' := by ring
        _ = (-1) * ρ - (-1) * ρ' := by rw [h4_1, h4_2]
        _ = ρ' - ρ := by ring
  · intro k hk heven s hs ρ ρ' hsum hmul
    have hs2 : s ^ 2 = 3 := by
      rcases hs with rfl | rfl
      · norm_cast; exact Real.sq_sqrt (by norm_num)
      · rw [neg_sq]; norm_cast; exact Real.sq_sqrt (by norm_num)
    have hne : ρ - ρ' ≠ 0 := root_sub_ne_zero hsum hmul (by rw [hs2]; norm_num)
    rw [div_eq_iff hne]
    have hq1 : ρ ^ 2 - s * ρ + 1 = 0 := root_quad hsum hmul
    have hq2 : ρ' ^ 2 - s * ρ' + 1 = 0 :=
      root_quad (by rw [add_comm]; exact hsum) (by rw [mul_comm]; exact hmul)
    have h2_1 : ρ ^ 2 = s * ρ - 1 := by linear_combination hq1
    have h2_2 : ρ' ^ 2 = s * ρ' - 1 := by linear_combination hq2
    have h3_1 : ρ ^ 3 = 2 * ρ - s := by
      linear_combination (ρ + s) * hq1 + ρ * hs2
    have h3_2 : ρ' ^ 3 = 2 * ρ' - s := by
      linear_combination (ρ' + s) * hq2 + ρ' * hs2
    have h6_1 : ρ ^ 6 = -1 := by
      calc ρ ^ 6 = (ρ ^ 3) ^ 2 := by ring
        _ = (2 * ρ - s) ^ 2 := by rw [h3_1]
        _ = 4 * ρ ^ 2 - 4 * s * ρ + s ^ 2 := by ring
        _ = 4 * (s * ρ - 1) - 4 * s * ρ + 3 := by rw [h2_1, hs2]
        _ = -1 := by ring
    have h6_2 : ρ' ^ 6 = -1 := by
      calc ρ' ^ 6 = (ρ' ^ 3) ^ 2 := by ring
        _ = (2 * ρ' - s) ^ 2 := by rw [h3_2]
        _ = 4 * ρ' ^ 2 - 4 * s * ρ' + s ^ 2 := by ring
        _ = 4 * (s * ρ' - 1) - 4 * s * ρ' + 3 := by rw [h2_2, hs2]
        _ = -1 := by ring
    have h12_1 : ρ ^ 12 = 1 := by
      calc ρ ^ 12 = (ρ ^ 6) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [h6_1]
        _ = 1 := by norm_num
    have h12_2 : ρ' ^ 12 = 1 := by
      calc ρ' ^ 12 = (ρ' ^ 6) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [h6_2]
        _ = 1 := by norm_num
    have h3_sub : ρ ^ 3 - ρ' ^ 3 = 2 * (ρ - ρ') := by
      rw [h3_1, h3_2]
      ring
    have h5_sub : ρ ^ 5 - ρ' ^ 5 = ρ - ρ' := by
      have h5_1 : ρ ^ 5 = ρ - s := by
        calc ρ ^ 5 = ρ ^ 3 * ρ ^ 2 := by ring
          _ = (2 * ρ - s) * (s * ρ - 1) := by rw [h3_1, h2_1]
          _ = 2 * s * ρ ^ 2 - (s ^ 2 + 2) * ρ + s := by ring
          _ = 2 * s * (s * ρ - 1) - (3 + 2) * ρ + s := by rw [h2_1, hs2]
          _ = (2 * s ^ 2 - 5) * ρ - s := by ring
          _ = (2 * 3 - 5) * ρ - s := by rw [hs2]
          _ = ρ - s := by ring
      have h5_2 : ρ' ^ 5 = ρ' - s := by
        calc ρ' ^ 5 = ρ' ^ 3 * ρ' ^ 2 := by ring
          _ = (2 * ρ' - s) * (s * ρ' - 1) := by rw [h3_2, h2_2]
          _ = 2 * s * ρ' ^ 2 - (s ^ 2 + 2) * ρ' + s := by ring
          _ = 2 * s * (s * ρ' - 1) - (3 + 2) * ρ' + s := by rw [h2_2, hs2]
          _ = (2 * s ^ 2 - 5) * ρ' - s := by ring
          _ = (2 * 3 - 5) * ρ' - s := by rw [hs2]
          _ = ρ' - s := by ring
      rw [h5_1, h5_2]
      ring
    have hdiv : k - 1 = 12 * ((k - 1) / 12) + (k - 1) % 12 := (Nat.div_add_mod (k - 1) 12).symm
    have hpow1 : ρ ^ (k - 1) = ρ ^ ((k - 1) % 12) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, h12_1, one_pow, one_mul]
    have hpow2 : ρ' ^ (k - 1) = ρ' ^ ((k - 1) % 12) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, h12_2, one_pow, one_mul]
    rw [hpow1, hpow2]
    rcases heven with ⟨t, ht⟩
    have hm : k % 12 = 0 ∨ k % 12 = 2 ∨ k % 12 = 4 ∨ k % 12 = 6 ∨ k % 12 = 8 ∨ k % 12 = 10 := by omega
    rcases hm with hm | hm | hm | hm | hm | hm
    · have hr : (k - 1) % 12 = 11 := by omega
      rw [hm, hr]
      norm_num
      calc ρ ^ 11 - ρ' ^ 11 = ρ ^ 6 * ρ ^ 5 - ρ' ^ 6 * ρ' ^ 5 := by ring
        _ = (-1) * ρ ^ 5 - (-1) * ρ' ^ 5 := by rw [h6_1, h6_2]
        _ = -(ρ ^ 5 - ρ' ^ 5) := by ring
        _ = -(ρ - ρ') := by rw [h5_sub]
        _ = ρ' - ρ := by ring
    · have hr : (k - 1) % 12 = 1 := by omega
      rw [hm, hr]
      norm_num
    · have hr : (k - 1) % 12 = 3 := by omega
      rw [hm, hr]
      norm_num
      exact h3_sub
    · have hr : (k - 1) % 12 = 5 := by omega
      rw [hm, hr]
      norm_num
      exact h5_sub
    · have hr : (k - 1) % 12 = 7 := by omega
      rw [hm, hr]
      norm_num
      calc ρ ^ 7 - ρ' ^ 7 = ρ ^ 6 * ρ - ρ' ^ 6 * ρ' := by ring
        _ = (-1) * ρ - (-1) * ρ' := by rw [h6_1, h6_2]
        _ = ρ' - ρ := by ring
    · have hr : (k - 1) % 12 = 9 := by omega
      rw [hm, hr]
      norm_num
      calc ρ ^ 9 - ρ' ^ 9 = ρ ^ 6 * ρ ^ 3 - ρ' ^ 6 * ρ' ^ 3 := by ring
        _ = (-1) * ρ ^ 3 - (-1) * ρ' ^ 3 := by rw [h6_1, h6_2]
        _ = -(ρ ^ 3 - ρ' ^ 3) := by ring
        _ = -(2 * (ρ - ρ')) := by rw [h3_sub]
