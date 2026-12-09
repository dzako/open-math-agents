import OMAStatements.S_mo_186500

/-!
# Proof for MathOverflow 186500

Proves `OMA.S_mo_186500.main`: verifies directly that `A = !![1, 0; 0, 2]` and
`B = !![1, 1; 1, 1]` are symmetric (`Aᵀ = A`, `Bᵀ = B`), `det A = 2`, `det B = 0`, `B ≠ 0`, and
`A * B ≠ B * A`.
-/

/-- Proves `OMA.S_mo_186500.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_186500.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_186500.A]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_186500.B]
  · simp [OMA.S_mo_186500.A, Matrix.det_fin_two]
  · simp [OMA.S_mo_186500.B, Matrix.det_fin_two]
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [OMA.S_mo_186500.B] at h00
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [OMA.S_mo_186500.A, OMA.S_mo_186500.B, Matrix.mul_apply, Fin.sum_univ_two] at h01
