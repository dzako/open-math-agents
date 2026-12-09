import OMAStatements.S_mo_404172
import Mathlib

open Polynomial OMA.S_mo_404172

theorem OMA.solution : type_of% @OMA.S_mo_404172.main := by
  intro h k l q b hk _ _ _ _ _ k' l' S
  have hk' : 0 < k' := Nat.div_pos (Nat.gcd_le_left _ hk) (Nat.gcd_pos_of_pos_left _ hk)
  have hprim : IsPrimitiveRoot (root k') k' := Complex.isPrimitiveRoot_exp k' (ne_of_gt hk')
  have hmin : cyclotomic k' ℚ = minpoly ℚ (root k') := Polynomial.cyclotomic_eq_minpoly_rat hprim hk'
  have hS : S = aeval (root k') (phasePolynomial h l' k' q b) := by
    simp only [S, phasePolynomial, map_sum, map_pow, aeval_X]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [root, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hP : aeval (root k') (phasePolynomial h l' k' q b) = aeval (root k') (phaseRemainder h l' k' q b) := by
    have := Polynomial.modByMonic_add_div (phasePolynomial h l' k' q b) (cyclotomic k' ℚ)
    conv_lhs => rw [← this]
    have h0 : aeval (root k') (cyclotomic k' ℚ) = 0 := by rw [hmin]; exact minpoly.aeval _ _
    rw [map_add, map_mul, h0, zero_mul, add_zero]
    rfl
  have h1 : S = aeval (root k') (phaseRemainder h l' k' q b) := hS.trans hP
  refine ⟨h1, ?_⟩
  rw [h1]
  constructor
  · intro hne hR
    apply hne
    rw [hR, map_zero]
  · intro hR hz
    have hdvd : minpoly ℚ (root k') ∣ phaseRemainder h l' k' q b := minpoly.dvd ℚ _ hz
    rw [← hmin] at hdvd
    have hlt := Polynomial.degree_modByMonic_lt (phasePolynomial h l' k' q b) (cyclotomic.monic k' ℚ)
    have hle := Polynomial.degree_le_of_dvd hdvd hR
    exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)
