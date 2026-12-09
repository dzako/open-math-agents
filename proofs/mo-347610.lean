import OMAStatements.S_mo_347610
import Mathlib

/-!
# Binomial tail bound for 3-colouring candidate enumeration

Proves `OMA.S_mo_347610.main`:
For every `n : ℕ` and `k ≤ n / 3`, we have `n - n / 3 ≤ n - k`, hence
`2 ^ (n - n / 3) ≤ 2 ^ (n - k)`. Distributing `2 ^ (n - n / 3)` into the sum over
`Finset.range (n / 3 + 1)` and extending to `Finset.range (n + 1)` via `n / 3 ≤ n` gives
`∑ k ∈ Finset.range (n + 1), n.choose k * 1 ^ k * 2 ^ (n - k) = (1 + 2) ^ n = 3 ^ n`.
-/

open OMA.S_mo_347610

open OMA.S_mo_347610 in
theorem OMA.solution : type_of% @OMA.S_mo_347610.main := by
  intro n
  have hdiv : n / 3 ≤ n := Nat.div_le_self n 3
  calc
    2 ^ (n - n / 3) * ∑ k ∈ Finset.range (n / 3 + 1), Nat.choose n k
        = ∑ k ∈ Finset.range (n / 3 + 1), 1 ^ k * 2 ^ (n - n / 3) * Nat.choose n k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ ≤ ∑ k ∈ Finset.range (n / 3 + 1), 1 ^ k * 2 ^ (n - k) * Nat.choose n k := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hpow : 2 ^ (n - n / 3) ≤ 2 ^ (n - k) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          rw [one_pow, one_mul, one_mul]
          exact Nat.mul_le_mul_right (Nat.choose n k) hpow
    _ ≤ ∑ k ∈ Finset.range (n + 1), 1 ^ k * 2 ^ (n - k) * Nat.choose n k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro k hk
          rw [Finset.mem_range] at hk ⊢
          omega
    _ = (1 + 2) ^ n := (add_pow (1 : ℕ) 2 n).symm
    _ = 3 ^ n := by norm_num
