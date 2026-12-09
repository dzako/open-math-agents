import OMAReductions.R_mo_234468_R1
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-!
Proof of `H2` for `mo-234468.R1`.
-/

open Polynomial

theorem OMA.solution : OMA.R_mo_234468_R1.H2 := by
  refine ⟨⟨by decide, ?_⟩, fun n hn => ?_⟩
  · have hdiv : Nat.divisors 3 = {1, 3} := by decide
    have hpoly : OMA.S_mo_234468.divisorPolynomial 3 = X * (X ^ (2 ^ 1) + 1) := by
      unfold OMA.S_mo_234468.divisorPolynomial
      rw [hdiv, Finset.sum_pair (by decide)]
      ring
    rw [hpoly]
    exact dvd_mul_left _ _
  · by_contra! hlt
    have hn0 : 0 < n := hn.1
    have hn12 : n = 1 ∨ n = 2 := by omega
    rcases hn12 with rfl | rfl
    · have hdiv : Nat.divisors 1 = {1} := by decide
      have hpoly : OMA.S_mo_234468.divisorPolynomial 1 = X := by
        unfold OMA.S_mo_234468.divisorPolynomial
        rw [hdiv, Finset.sum_singleton, pow_one]
      have hdvd := hn.2
      rw [hpoly] at hdvd
      have hdeg := natDegree_le_of_dvd hdvd X_ne_zero
      have hd2 : (X ^ (2 ^ 1) + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
      have hdx : (X : ℚ[X]).natDegree = 1 := natDegree_X
      omega
    · have hdiv : Nat.divisors 2 = {1, 2} := by decide
      have hpoly : OMA.S_mo_234468.divisorPolynomial 2 = X ^ 2 + X := by
        unfold OMA.S_mo_234468.divisorPolynomial
        rw [hdiv, Finset.sum_pair (by decide)]
        ring
      rcases hn.2 with ⟨q, hq⟩
      rw [hpoly] at hq
      have hqne : q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq
        have := congr_arg (eval 1) hq
        norm_num at this
      have hne2 : (X ^ (2 ^ 1) + 1 : ℚ[X]) ≠ 0 := by
        intro h0
        have := congr_arg (eval 0) h0
        norm_num at this
      have hdeg : (X ^ 2 + X : ℚ[X]).natDegree =
          (X ^ (2 ^ 1) + 1 : ℚ[X]).natDegree + q.natDegree := by
        rw [hq, natDegree_mul hne2 hqne]
      have hd1 : (X ^ 2 + X : ℚ[X]).natDegree = 2 := by compute_degree!
      have hd2 : (X ^ (2 ^ 1) + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
      have hqd0 : q.natDegree = 0 := by omega
      have hq0 : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hqd0
      rw [hq0] at hq
      have hev0 := congr_arg (eval 0) hq
      simp at hev0
      rw [← hev0, C_0, mul_zero] at hq
      have := congr_arg (eval 1) hq
      norm_num at this
