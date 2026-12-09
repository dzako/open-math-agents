import OMAStatements.S_mo_427816
import Mathlib

/-!
Induction on the polynomial: sums of primitives are primitives of sums, and the monomial
a X^n has the primitive (a / (n+1)) X^(n+1), since n+1 is nonzero in characteristic zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_427816.main := by
  intro K _ _ p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by rw [Polynomial.derivative_add, hP, hQ]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / ((n : K) + 1)), ?_⟩
    have h : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [Polynomial.derivative_monomial_succ, div_mul_cancel₀ a h]
