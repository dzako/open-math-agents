import OMAStatements.S_mo_389251

theorem OMA.solution : type_of% @OMA.S_mo_389251.main := by
  intro n a q k hk
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have e : q ^ ((k + j) ^ 2) = q ^ (k ^ 2) * q ^ (j ^ 2) * (q ^ 2) ^ (k * j) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  have e2 : q ^ 2 = Complex.exp Complex.I := by
    simp only [q]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hk2 : (q ^ 2) ^ k = Complex.exp (Complex.I * k) := by
    rw [e2, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [e, pow_mul, hk2]
  first | (field_simp; ring) | field_simp
