import OMAStatements.S_mo_91183

open OMA.S_mo_91183

theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  let x : Fin 3 → ℝ × ℝ := ![(3, 0), (0, 1), (4, 0)]
  let u : Fin 3 → ℝ := ![3 / 5, 0, 4 / 5]
  let z : Fin 3 → ℝ := ![3, 0, 4]
  refine ⟨x, u, z, 15, 1, ?_, by norm_num, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  · simp [u, Fin.sum_univ_three]
    norm_num
  · intro i
    fin_cases i
    · simp [column, x, u]; norm_num
    · simp [column, x, u]
    · simp [column, x, u]; norm_num
  · simp [loss, column, x, z, Fin.sum_univ_three]
  · have hl0 : loss (column x) z = 0 := by
      simp [loss, column, x, z, Fin.sum_univ_three]
    rw [hl0]
    simp only [loss, column, x, u, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    have hsq : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
    have hterm : (3 * 3 + 0 * 0 - 3 / 5 * Real.sqrt 15 * (3 / 5 * Real.sqrt 15)) ^ 2 = (18 / 5 : ℝ) ^ 2 := by
      have : 3 / 5 * Real.sqrt 15 * (3 / 5 * Real.sqrt 15) = (9 / 25) * (Real.sqrt 15 * Real.sqrt 15) := by ring
      rw [this, hsq]
      norm_num
    have hnn1 : (0 : ℝ) ≤ (0 * 3 + 1 * 0 - 0 * Real.sqrt 15 * (3 / 5 * Real.sqrt 15)) ^ 2 := sq_nonneg _
    have hnn2 : (0 : ℝ) ≤ (4 * 3 + 0 * 0 - 4 / 5 * Real.sqrt 15 * (3 / 5 * Real.sqrt 15)) ^ 2 := sq_nonneg _
    rw [hterm]
    nlinarith
