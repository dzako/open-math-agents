import OMAStatements.S_mo_229028

open Polynomial

-- At 0 and 1/2, the geometric mean is sqrt (7/4), which exceeds p(1/4) = 21/16.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229028.main) := by
  intro h
  let p : ℝ[X] := 1 + X + X ^ 2
  have cp (k : ℕ) : p.coeff k = if k ≤ 2 then 1 else 0 := by
    simp only [p, coeff_add, coeff_one, coeff_X, coeff_X_pow]
    split_ifs <;> first | omega | norm_num
  have hn (k : ℕ) : 0 ≤ p.coeff k := by
    rw [cp]
    split_ifs <;> norm_num
  have hc (k : ℕ) (hk : 1 ≤ k) : p.coeff (k - 1) * p.coeff (k + 1) ≤ p.coeff k ^ 2 := by
    simp only [cp]
    split_ifs <;> first | omega | norm_num
  have b := h p hn hc 0 (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
  norm_num [p] at b
  rw [← Real.sqrt_eq_rpow] at b
  exact (not_le_of_gt (by rw [Real.lt_sqrt (by norm_num)]; norm_num)) b
