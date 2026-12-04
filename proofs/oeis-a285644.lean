import OMAStatements.S_oeis_a285644
open OMA.S_oeis_a285644 PowerSeries

lemma coefficient_contradiction (a : ℕ → ℤ)
    (hg : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + X - X ^ 2 - 90 * X ^ 3 + 100 * X ^ 5 + 100000 * X ^ 6 - 100000 * X ^ 8)
    (hrule : ∀ n : ℕ, 3 < n → a n = 101 * a (n - 2) - 100 * a (n - 4)) : False := by
  let f := PowerSeries.mk a
  have hp : (1 : ℤ) • (f * X ^ 0)
      + (-101 : ℤ) • (f * X ^ 2)
      + (100 : ℤ) • (f * X ^ 4) =
      (1 : ℤ) • X ^ 0
      + (1 : ℤ) • X ^ 1
      + (-1 : ℤ) • X ^ 2
      + (-90 : ℤ) • X ^ 3
      + (100 : ℤ) • X ^ 5
      + (100000 : ℤ) • X ^ 6
      + (-100000 : ℤ) • X ^ 8 := by
    convert hg using 1 <;> simp only [f, zsmul_eq_mul] <;> push_cast <;> ring
  have hc := congrArg (coeff 5) hp
  simp only [f, map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at hc
  grind
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285644.main) := by
  intro h
  exact coefficient_contradiction a h.1 h.2.2.2
