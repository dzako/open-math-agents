import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1.H1 := by
  intro h A hA
  obtain ⟨hA0, hAstr, hAleast⟩ := hA
  have hcond : ∀ j : ℕ, (∀ a b : ℕ, a ≤ b → b ≤ j → A (j + 1) ≠ ∑ i ∈ Finset.Icc a b, A i) ∧
      ∀ m : ℕ, A j < m → m < A (j + 1) → ∃ a b : ℕ, a ≤ b ∧ b ≤ j ∧ m = ∑ i ∈ Finset.Icc a b, A i := by
    intro j
    obtain ⟨hmem, hmin⟩ := hAleast j
    refine ⟨fun a b hab hbj => ?_, fun m hm1 hm2 => ?_⟩
    · apply hmem.2 a b
      intro x hx
      simp only [Finset.mem_Icc, Finset.mem_Iic] at hx ⊢
      omega
    · by_contra hno
      push_neg at hno
      have hm_in : m ∈ {m : ℕ | A j < m ∧ ∀ a b, Finset.Icc a b ⊆ Finset.Iic j → m ≠ ∑ i ∈ Finset.Icc a b, A i} := by
        refine ⟨hm1, fun a b hsub => ?_⟩
        by_cases hab : a ≤ b
        · have hbj : b ≤ j := by
            have : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
            exact Finset.mem_Iic.mp (hsub this)
          exact hno a b hab hbj
        · have hempty : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
          rw [hempty, Finset.sum_empty]
          omega
      have := hmin hm_in
      omega
  have hbound := h A hA0 hAstr hcond
  change (fun k : ℕ => (A k : ℝ) - (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) =o[atTop]
    (fun k : ℕ => (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M0, hM0⟩ := exists_nat_gt c⁻¹
  set M : ℕ := max M0 1
  have hM1 : 1 ≤ M := le_max_right M0 1
  have hM_gt : c⁻¹ < (M : ℝ) := lt_of_lt_of_le hM0 (by exact_mod_cast le_max_left M0 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨K₀, hK₀⟩ := hbound M hM1
  rw [eventually_atTop]
  refine ⟨max K₀ 16, fun k hk => ?_⟩
  have hkK : K₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk16 : 16 ≤ k := le_trans (le_max_right _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog_gt1 : 1 < Real.log (k : ℝ) := by
    have h1 : Real.exp 1 < (k : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 16)) (by exact_mod_cast hk16)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  have hloglog_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlog_gt1
  have hkl_pos : 0 < (k : ℝ) * Real.log (k : ℝ) := mul_pos hk_pos (by linarith)
  have htarget_pos : 0 < (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) :=
    div_pos hkl_pos hloglog_pos
  have hsub : (A k : ℝ) - (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) =
      ((A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)) / Real.log (Real.log (k : ℝ)) := by
    field_simp [hloglog_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos htarget_pos, hsub, abs_div, abs_of_pos hloglog_pos]
  have hM_inv : 1 / (M : ℝ) ≤ c := by
    rw [div_le_iff₀ hM_pos]
    calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ ≤ c * (M : ℝ) := mul_le_mul_of_nonneg_left hM_gt.le hc.le
  have hk_bd := hK₀ k hkK
  have hnum_le : |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| ≤
      c * ((k : ℝ) * Real.log (k : ℝ)) := by
    have h1 : |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| ≤
        ((k : ℝ) * Real.log (k : ℝ)) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr hk_bd
    have h2 : ((k : ℝ) * Real.log (k : ℝ)) / (M : ℝ) = (1 / (M : ℝ)) * ((k : ℝ) * Real.log (k : ℝ)) := by ring
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right hM_inv hkl_pos.le)
  calc |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| / Real.log (Real.log (k : ℝ))
      ≤ (c * ((k : ℝ) * Real.log (k : ℝ))) / Real.log (Real.log (k : ℝ)) :=
        div_le_div_of_nonneg_right hnum_le hloglog_pos.le
    _ = c * ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by ring
