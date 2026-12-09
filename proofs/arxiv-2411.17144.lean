import OMAStatements.S_arxiv_2411_17144
import Mathlib

open LaurentPolynomial

open LaurentPolynomial in
theorem OMA.geomHelper (c : ℤ) (L : ℕ) :
    (1 - (T 1 : LaurentPolynomial ℤ)) * ∑ j ∈ Finset.range L, T ((j : ℤ) + c) = T c - T ((L : ℤ) + c) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h : (T ((((n + 1 : ℕ)) : ℤ) + c) : LaurentPolynomial ℤ) = T 1 * T ((n : ℤ) + c) := by
      rw [← T_add]; congr 1; push_cast; ring
    rw [h]; ring

open LaurentPolynomial in
theorem OMA.rowHelper (M i : ℤ) (L : ℕ) :
    (T M : LaurentPolynomial ℤ) * ((1 - T 1) * (1 - T (-1)) * ∑ j ∈ Finset.range L, T ((j : ℤ) - i)) =
      (1 - T (-1)) * (T (M - i) - T (M + L - i)) := by
  have h1 : (T M : LaurentPolynomial ℤ) * ∑ j ∈ Finset.range L, T ((j : ℤ) - i) =
      ∑ j ∈ Finset.range L, T ((j : ℤ) + (M - i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← T_add]; congr 1; ring
  have h2 := OMA.geomHelper (M - i) L
  have h3 : (T (M + L - i) : LaurentPolynomial ℤ) = T ((L : ℤ) + (M - i)) := by congr 1; ring
  rw [h3, ← h2, ← h1]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17144.main := by
  intro M parts N _ _
  have key : (T M : LaurentPolynomial ℤ) * ((1 - T 1) * (1 - T (-1)) *
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i))) =
      ∑ i ∈ Finset.range N, (1 - T (-1)) * (T (M - i) - T (M + (parts i : ℤ) - i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => OMA.rowHelper M i (parts i))
  rw [mul_sub, mul_one, key, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring
