import OMAStatements.S_mo_304817

open scoped BigOperators

private lemma int_check_mo_304817 :
    ∀ a ∈ Finset.Icc (-2 : ℤ) 2, ∀ b ∈ Finset.Icc (-2 : ℤ) 2, ∀ c ∈ Finset.Icc (-2 : ℤ) 2,
      0 < a ^ 2 + b ^ 2 + c ^ 2 → a ^ 2 + b ^ 2 + c ^ 2 ≤ 4 →
      ¬ (a = 1 ∧ b = 1 ∧ c = 1) →
      12 * a + 9 * b + 28 * c ≤ 0 ∨
        (12 * a + 9 * b + 28 * c) ^ 2 * 3 < 49 ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304817.main) := by
  intro hmain
  let x : Fin 3 → ℝ := fun i => (![(12 : ℝ), 9, 28] i) / Real.sqrt 1009
  have hx_norm : (∑ i : Fin 3, x i ^ 2) = 1 := by
    simp only [x, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    rw [div_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hr_pos : (0 : ℝ) < 2 := by norm_num
  let ones : Fin 3 → ℤ := ![1, 1, 1]
  have hones_norm : OMA.S_mo_304817.normSq ones = 3 := by
    simp [OMA.S_mo_304817.normSq, ones, Fin.sum_univ_three]
  have hones_adm : OMA.S_mo_304817.admissible 2 ones := by
    refine ⟨?_, ?_⟩
    · rw [hones_norm]; omega
    · rw [hones_norm]; norm_num
  obtain ⟨y, hy_adm, hy_max, t, _ht0, ht⟩ := hmain 3 x 2 hx_norm hr_pos ⟨ones, hones_adm⟩
  have hy_norm_pos : 0 < OMA.S_mo_304817.normSq y := hy_adm.1
  have hy_norm_le : OMA.S_mo_304817.normSq y ≤ 4 := by
    have h2 : ((OMA.S_mo_304817.normSq y : ℤ) : ℝ) ≤ ((4 : ℤ) : ℝ) := by
      have := hy_adm.2
      norm_num at this ⊢
      exact this
    exact_mod_cast h2
  have hy_mem : ∀ i : Fin 3, y i ∈ Finset.Icc (-2 : ℤ) 2 := by
    intro i
    have hsq : y i ^ 2 ≤ 4 := by
      have hle : y i ^ 2 ≤ ∑ j : Fin 3, y j ^ 2 := by
        exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
      exact hle.trans (by simpa [OMA.S_mo_304817.normSq] using hy_norm_le)
    rw [Finset.mem_Icc]
    constructor <;> nlinarith
  have hy_eq : y = ones := by
    by_contra hne
    have hne' : ¬ (y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 1) := by
      intro ⟨h0, h1, h2⟩
      apply hne
      ext i
      fin_cases i <;> simp [ones, h0, h1, h2]
    have hns : OMA.S_mo_304817.normSq y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      simp [OMA.S_mo_304817.normSq, Fin.sum_univ_three, add_assoc]
    have hchk := int_check_mo_304817 (y 0) (hy_mem 0) (y 1) (hy_mem 1) (y 2) (hy_mem 2)
      (by omega) (by omega) hne'
    have hscore_le : OMA.S_mo_304817.score x ones ≤ OMA.S_mo_304817.score x y :=
      hy_max ones hones_adm
    have hones_score : OMA.S_mo_304817.score x ones = 49 / (Real.sqrt 1009 * Real.sqrt 3) := by
      simp [OMA.S_mo_304817.score, hones_norm, x, ones, Fin.sum_univ_three]
      ring
    have hy_score : OMA.S_mo_304817.score x y =
        ((12 * y 0 + 9 * y 1 + 28 * y 2 : ℤ) : ℝ) /
          (Real.sqrt 1009 * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ)) := by
      simp [OMA.S_mo_304817.score, x, Fin.sum_univ_three]
      ring
    rw [hones_score, hy_score] at hscore_le
    have hden1 : 0 < Real.sqrt 1009 * Real.sqrt 3 := by positivity
    have hden2 : 0 < Real.sqrt 1009 * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ) := by
      have : (0 : ℝ) < (OMA.S_mo_304817.normSq y : ℝ) := by exact_mod_cast hy_norm_pos
      positivity
    rcases hchk with hle0 | hlt
    · have hle0R : ((12 * y 0 + 9 * y 1 + 28 * y 2 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle0
      have hlhs : 0 < 49 / (Real.sqrt 1009 * Real.sqrt 3) := by positivity
      have hrhs : ((12 * y 0 + 9 * y 1 + 28 * y 2 : ℤ) : ℝ) /
          (Real.sqrt 1009 * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle0R hden2.le
      linarith
    · have hcross : 49 * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ) ≤
          ((12 * y 0 + 9 * y 1 + 28 * y 2 : ℤ) : ℝ) * Real.sqrt 3 := by
        have h1 : 49 / Real.sqrt 3 ≤
            ((12 * y 0 + 9 * y 1 + 28 * y 2 : ℤ) : ℝ) / Real.sqrt (OMA.S_mo_304817.normSq y : ℝ) := by
          have hs1009 : 0 < Real.sqrt 1009 := by positivity
          have hle' : (49 / Real.sqrt 3) / Real.sqrt 1009 ≤
              (((12 * y 0 + 9 * y 1 + 28 * y 2 : ℤ) : ℝ) / Real.sqrt (OMA.S_mo_304817.normSq y : ℝ)) / Real.sqrt 1009 := by
            simpa [div_div, mul_comm] using hscore_le
          have hle'' := mul_le_mul_of_nonneg_right hle' hs1009.le
          rwa [div_mul_cancel₀ _ hs1009.ne', div_mul_cancel₀ _ hs1009.ne'] at hle''
        have hs3 : 0 < Real.sqrt 3 := by positivity
        have hsy : 0 < Real.sqrt (OMA.S_mo_304817.normSq y : ℝ) := by
          have : (0 : ℝ) < (OMA.S_mo_304817.normSq y : ℝ) := by exact_mod_cast hy_norm_pos
          positivity
        rw [div_le_div_iff₀ hs3 hsy] at h1
        exact h1
      have hsq : (49 * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ)) ^ 2 ≤
          (((12 * y 0 + 9 * y 1 + 28 * y 2 : ℤ) : ℝ) * Real.sqrt 3) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hcross 2
      have hsq' : 49 ^ 2 * (OMA.S_mo_304817.normSq y : ℝ) ≤
          ((12 * y 0 + 9 * y 1 + 28 * y 2 : ℤ) : ℝ) ^ 2 * 3 := by
        have hy0 : (0 : ℝ) ≤ (OMA.S_mo_304817.normSq y : ℝ) := by exact_mod_cast hy_norm_pos.le
        calc 49 ^ 2 * (OMA.S_mo_304817.normSq y : ℝ)
            = 49 ^ 2 * (Real.sqrt (OMA.S_mo_304817.normSq y : ℝ)) ^ 2 := by rw [Real.sq_sqrt hy0]
          _ = (49 * Real.sqrt (OMA.S_mo_304817.normSq y : ℝ)) ^ 2 := by ring
          _ ≤ (((12 * y 0 + 9 * y 1 + 28 * y 2 : ℤ) : ℝ) * Real.sqrt 3) ^ 2 := hsq
          _ = ((12 * y 0 + 9 * y 1 + 28 * y 2 : ℤ) : ℝ) ^ 2 * (Real.sqrt 3) ^ 2 := by ring
          _ = ((12 * y 0 + 9 * y 1 + 28 * y 2 : ℤ) : ℝ) ^ 2 * 3 := by
            rw [Real.sq_sqrt (by norm_num)]
      have hltR : ((12 * y 0 + 9 * y 1 + 28 * y 2 : ℤ) : ℝ) ^ 2 * 3 <
          49 ^ 2 * (OMA.S_mo_304817.normSq y : ℝ) := by
        rw [hns]
        exact_mod_cast hlt
      linarith
  have ht1 := ht 1
  have ht2 := ht 2
  rw [hy_eq] at ht1 ht2
  simp [x, ones] at ht1 ht2
  rw [abs_le] at ht1 ht2
  have hrel : 28 * (t * (9 / Real.sqrt 1009)) = 9 * (t * (28 / Real.sqrt 1009)) := by ring
  linarith
