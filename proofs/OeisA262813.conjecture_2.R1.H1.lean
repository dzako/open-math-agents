import OMAReductions.R_OeisA262813_conjecture_2_R1

open Finset
/-!
# Step H1 of the reduction OeisA262813.conjecture_2.R1

At each of the seven indices 1, 9, 21, 35, 98, 152 and 306 the count `OeisA262813.a` equals one.

Only the upstream definition `OeisA262813.a` is used. The helper lemma below truncates the three
summation ranges to explicit bounds `X`, `Y`, `Z` beyond which every summand vanishes (because
`x ^ 3`, `y ^ 2` or the triangular number alone already exceeds `n`). The truncated sums are small
and are evaluated by the kernel.
-/

namespace OMA.Helpers

theorem a262813_triangular_mono {a b : ℕ} (h : a ≤ b) : Nat.triangular a ≤ Nat.triangular b := by
  unfold Nat.triangular; gcongr

theorem term_zero {n s : ℕ} (h : s ≠ n) : (if s == n then 1 else 0) = 0 := by simp [h]

/-- Truncation of the three sums defining `OeisA262813.a`. -/
theorem a262813_trunc (n X Y Z : ℕ) (hX : X ≤ n + 1) (hY : Y ≤ n + 1) (hZ1 : 1 ≤ Z)
    (hZ : Z ≤ n + 1) (hx : n < X ^ 3) (hy : n < Y ^ 2) (hz : n < Nat.triangular Z) :
    OeisA262813.a n = ∑ x ∈ range X, ∑ y ∈ range Y, ∑ z ∈ Ico 1 Z,
        (if x ^ 3 + y ^ 2 + Nat.triangular z == n then 1 else 0) := by
  unfold OeisA262813.a
  rw [← sum_range_add_sum_Ico _ hX]
  have h1 : ∑ x ∈ Ico X (n + 1), ∑ y ∈ range (n + 1), ∑ z ∈ Ico 1 (n + 1),
      (if x ^ 3 + y ^ 2 + Nat.triangular z == n then 1 else 0) = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y _ => sum_eq_zero fun z _ =>
      term_zero (by have := Nat.pow_le_pow_left (mem_Ico.mp hx).1 3; omega)
  rw [h1, Nat.add_zero]
  apply sum_congr rfl
  intro x _
  rw [← sum_range_add_sum_Ico _ hY]
  have h2 : ∑ y ∈ Ico Y (n + 1), ∑ z ∈ Ico 1 (n + 1),
      (if x ^ 3 + y ^ 2 + Nat.triangular z == n then 1 else 0) = 0 :=
    sum_eq_zero fun y hy => sum_eq_zero fun z _ =>
      term_zero (by have := Nat.pow_le_pow_left (mem_Ico.mp hy).1 2; omega)
  rw [h2, Nat.add_zero]
  apply sum_congr rfl
  intro y _
  rw [← sum_Ico_consecutive _ hZ1 hZ]
  have h3 : ∑ z ∈ Ico Z (n + 1),
      (if x ^ 3 + y ^ 2 + Nat.triangular z == n then 1 else 0) = 0 :=
    sum_eq_zero fun z hz =>
      term_zero (by have := a262813_triangular_mono (mem_Ico.mp hz).1; omega)
  rw [h3, Nat.add_zero]

end OMA.Helpers

theorem OMA.solution : OMA.R_OeisA262813_conjecture_2_R1.H1 := by
  intro n hn
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with h | h | h | h | h | h | h <;> subst h
  · rw [OMA.Helpers.a262813_trunc 1 2 2 2 ?_ ?_ ?_ ?_ ?_ ?_ ?_] <;> decide +kernel
  · rw [OMA.Helpers.a262813_trunc 9 3 4 4 ?_ ?_ ?_ ?_ ?_ ?_ ?_] <;> decide +kernel
  · rw [OMA.Helpers.a262813_trunc 21 3 5 7 ?_ ?_ ?_ ?_ ?_ ?_ ?_] <;> decide +kernel
  · rw [OMA.Helpers.a262813_trunc 35 4 6 8 ?_ ?_ ?_ ?_ ?_ ?_ ?_] <;> decide +kernel
  · rw [OMA.Helpers.a262813_trunc 98 5 10 14 ?_ ?_ ?_ ?_ ?_ ?_ ?_] <;> decide +kernel
  · rw [OMA.Helpers.a262813_trunc 152 6 13 17 ?_ ?_ ?_ ?_ ?_ ?_ ?_] <;> decide +kernel
  · rw [OMA.Helpers.a262813_trunc 306 7 18 25 ?_ ?_ ?_ ?_ ?_ ?_ ?_] <;> decide +kernel
