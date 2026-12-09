import OMAStatements.S_mo_474694
import Mathlib

/-!
Take determinants: det A ^ 2 = det (A Aᵀ) = 1 and det A ^ 2 = det (A A) = det (-1) = (-1)^m.
So (-1)^m = 1 in K, and since 2 ≠ 0 we have -1 ≠ 1, hence m is even.
-/

theorem OMA.solution : type_of% @OMA.S_mo_474694.main := by
  intro K _ h2 m A hT hA
  have e1 : A.det * A.det = 1 := by
    have := congrArg Matrix.det hT
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have e2 : A.det * A.det = (-1) ^ m := by
    have := congrArg Matrix.det hA
    rwa [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, mul_one, Fintype.card_fin] at this
  refine (neg_one_pow_eq_one_iff_even (R := K) ?_).1 (e2.symm.trans e1)
  intro h
  exact h2 (by linear_combination -h)
