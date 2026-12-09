import OMAStatements.S_mo_44926

theorem OMA.solution : type_of% @OMA.S_mo_44926.main := by
  intro n A hA
  have h := congrArg Matrix.det hA.mul_conjTranspose
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin] at h
  exact h
