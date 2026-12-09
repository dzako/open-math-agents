import OMAStatements.S_mo_230335

theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA hB hP hQ
  rw [Polynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => (show |P.coeff x.1 * Q.coeff x.2| ≤ A * B by
    rw [abs_mul]
    exact mul_le_mul (hP _) (hQ _) (abs_nonneg _) hA)).trans ?_
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_assoc]
