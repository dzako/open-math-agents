import OMAStatements.S_mo_439282
import Mathlib

open Finset

theorem OMA.antidiag_leibniz (A : Type) [Ring A] (δ : A →+ A)
    (h : ∀ a b : A, δ (a * b) = δ a * b + a * δ b) (N : ℕ) (a b : A) :
    (⇑δ)^[N] (a * b) = ∑ ij ∈ antidiagonal N, N.choose ij.1 • ((⇑δ)^[ij.1] a * (⇑δ)^[ij.2] b) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => (⇑δ)^[i] a * (⇑δ)^[j] b),
      Function.iterate_succ_apply', ih, map_sum]
    simp only [map_nsmul, h, smul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro ij _
      rw [Function.iterate_succ_apply']
    · apply Finset.sum_congr rfl
      intro ij hij
      have hij' : n = ij.1 + ij.2 := (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm
      rw [Nat.choose_symm_of_eq_add hij', Function.iterate_succ_apply']

theorem OMA.solution : type_of% @OMA.S_mo_439282.main := by
  intro A _ δ h N a b
  rw [OMA.antidiag_leibniz A δ h N a b,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => N.choose i • ((⇑δ)^[i] a * (⇑δ)^[j] b))]
