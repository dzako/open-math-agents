import OMAReductions.R_three_consecutive_integral_fibonacci_means_R1

open OMA.S_three_consecutive_integral_fibonacci_means

theorem OMA.solution : OMA.R_three_consecutive_integral_fibonacci_means_R1.H1 := by
  intro m
  have rangeEq : Finset.Icc 1 m = (Finset.range (m + 1)).erase 0 := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  have sumEq := Nat.fib_succ_eq_succ_sum (m + 1)
  rw [← Finset.sum_erase_add (Finset.range (m + 1)) Nat.fib (by simp : 0 ∈ Finset.range (m + 1)),
    Nat.fib_zero, add_zero, ← rangeEq] at sumEq
  have fibEq : (∑ k ∈ Finset.Icc 1 m, Nat.fib k) = m.succ.succ.fib - 1 := by
    change (∑ k ∈ Finset.Icc 1 m, Nat.fib k) = (m + 1 + 1).fib - 1
    omega
  rw [HasIntegralFibonacciMean, fibEq]
