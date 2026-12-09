import OMAStatements.S_mo_238590

open OMA.S_mo_238590

theorem OMA.solution : type_of% @OMA.S_mo_238590.main := by
  intro C hC
  set t : ℝ := 1 / (2 * C + 2)
  have ht : 0 < t := by positivity
  refine ⟨t, ht, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [t]
    rw [div_lt_one (by positivity)]
    linarith
  · rw [sq, ← mul_assoc, mul_lt_iff_lt_one_left ht]
    dsimp [t]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  · simp [A, Matrix.det_fin_two]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> ring
  · intro i j
    have ht2 : 0 ≤ t ^ 2 / 2 := by positivity
    fin_cases i <;> fin_cases j <;> simp [A]
    · have : (1 + t ^ 2) / 2 - 2⁻¹ = t ^ 2 / 2 := by ring
      rw [this, abs_of_nonneg ht2]
    · have : (1 - t ^ 2) / 2 - 2⁻¹ = -(t ^ 2 / 2) := by ring
      rw [this, abs_neg, abs_of_nonneg ht2]
    · have : (t ^ 2 - 1) / 2 - -1 / 2 = t ^ 2 / 2 := by ring
      rw [this, abs_of_nonneg ht2]
    · have : (-t ^ 2 + -1) / 2 - -1 / 2 = -(t ^ 2 / 2) := by ring
      rw [this, abs_neg, abs_of_nonneg ht2]
