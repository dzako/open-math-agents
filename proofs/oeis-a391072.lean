import OMAStatements.S_oeis_a391072

open Finset Filter OMA.S_oeis_a391072

theorem OMA.solution : type_of% @OMA.S_oeis_a391072.main := by
  refine tendsto_atTop.2 fun bound => ?_
  filter_upwards [eventually_ge_atTop (bound + 3)] with n hn
  have hp (i : ℕ) : i - 1 ≤ p i :=
    Nat.le_nth fun hf => (Nat.infinite_setOf_prime hf).elim
  have hgt (i : ℕ) (hi : 2 ≤ i) : 3 ≤ p i := by
    have h := (Nat.nth_monotone Nat.infinite_setOf_prime :
      Monotone (Nat.nth Nat.Prime)) (show 1 ≤ i - 1 by omega)
    simpa [p, Nat.nth_prime_one_eq_three] using h
  have hprod : 1 ≤ ∏ i ∈ Ico 2 n, (p i - 2) := by
    apply Finset.one_le_prod'
    intro i hi
    have h := hgt i (mem_Ico.mp hi).1
    omega
  have hle : p n ≤ p n * ∏ i ∈ Ico 2 n, (p i - 2) := by
    simpa using Nat.mul_le_mul_left (p n) hprod
  unfold candidates
  rw [if_neg (by omega), if_neg (by omega)]
  have := hp n
  omega
