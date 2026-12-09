import OMAStatements.S_oeis_a039692

/- R. J. Mathar's row-sum conjecture for A039692, using Vladimir Kruchinin's entry
formula. First Lean proof in PR #25469. Its exchange of sums and Fibonacci diagonal
are retained here. Summing the Stirling recurrence directly gives the factorial. -/

open Finset OMA.S_oeis_a039692

private lemma rowSum (n k : ℕ) (hk : k ≤ n) :
    ∑ m ∈ range (n + 1), Nat.stirlingFirst k m = k.factorial := by
  induction k with
  | zero => simp [sum_range_succ', Nat.stirlingFirst]
  | succ k ih =>
    have prev := ih (by omega)
    have shift : ∑ m ∈ range n, k * Nat.stirlingFirst k (m+1) = k * k.factorial := by
      rw [← prev, mul_sum, sum_range_succ']
      cases k <;> simp
    rw [sum_range_succ, Nat.stirlingFirst_eq_zero_of_lt (by omega : k < n), add_zero] at prev
    rw [sum_range_succ']
    simp only [Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_succ_zero,
      add_zero, sum_add_distrib, shift, prev, Nat.factorial_succ, Nat.add_mul, one_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a039692.main := by
  intro n _
  unfold entry
  rw [← mul_sum, sum_comm, Nat.fib_succ_eq_sum_choose,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_div, ← sum_mul, ← Nat.cast_sum, rowSum n k (by simpa using hk)]
  field_simp
