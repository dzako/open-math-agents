import OMAStatements.S_oeis_a053482
import Mathlib

open OMA.S_oeis_a053482

/-- `b c n = ∑ C(n,k) k! c^k`, which satisfies `b c (n+1) = c (n+1) b c n + 1`. -/
def OMA.a053482_b (c : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (k.factorial : ℤ) * c ^ k

theorem OMA.a053482_bsucc (c : ℤ) (n : ℕ) :
    OMA.a053482_b c (n + 1) = c * ((n : ℤ) + 1) * OMA.a053482_b c n + 1 := by
  unfold OMA.a053482_b
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.factorial_zero, pow_zero, Nat.cast_one, mul_one]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hz : ((n + 1).choose (k + 1) : ℤ) * ((k : ℤ) + 1) = ((n : ℤ) + 1) * (n.choose k : ℤ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  linear_combination ((k.factorial : ℤ) * c ^ k * c) * hz

theorem OMA.a053482_eq (n : ℕ) : a n = 2 * OMA.a053482_b 2 n - OMA.a053482_b 1 n := by
  unfold a OMA.a053482_b
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [one_pow, pow_succ]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a053482.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have s1 : m + 3 - 1 = m + 2 := rfl
  have s2 : m + 3 - 2 = m + 1 := rfl
  simp only [s1, s2, Nat.add_sub_cancel, OMA.a053482_eq, OMA.a053482_bsucc]
  push_cast
  ring
