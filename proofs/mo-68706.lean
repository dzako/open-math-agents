import OMAStatements.S_mo_68706
import Mathlib

/-!
Part 1: S is a quotient of R[X] through aeval x, and dim R[X] = dim R + 1 for R Noetherian.
Part 2: take x the inverse of a uniformizer p in the fraction field K of the DVR R. Every element
of K is a/(u p^n) = (a u^-1) x^n, so aeval x is surjective; x is a root of p X - 1; if x were
integral it would lie in R (a DVR is integrally closed), making p a unit. A field has dimension 0
and a DVR dimension 1.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_68706.main := by
  refine ⟨fun R S _ _ _ _ x h => ?_, fun R _ _ _ => ?_⟩
  · exact (ringKrullDim_le_of_surjective (aeval x : R[X] →ₐ[R] S).toRingHom h).trans
      Polynomial.ringKrullDim_of_isNoetherianRing.le
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hinj := IsFractionRing.injective R (FractionRing R)
    have hp : algebraMap R (FractionRing R) ϖ ≠ 0 := (map_ne_zero_iff _ hinj).2 hϖ.ne_zero
    refine ⟨(algebraMap R (FractionRing R) ϖ)⁻¹, hinj, fun z => ?_, ?_, ?_,
      ringKrullDim_eq_zero_of_field _, IsDiscreteValuationRing.ringKrullDim_eq_one R⟩
    · obtain ⟨a, b, hb, hz⟩ := IsFractionRing.div_surjective (A := R) z
      obtain ⟨n, u, hbu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (nonZeroDivisors.ne_zero hb) hϖ
      refine ⟨C (a * ↑u⁻¹) * X ^ n, ?_⟩
      rw [← hz, hbu]
      simp only [map_mul, map_pow, aeval_C, aeval_X, map_units_inv]
      ring
    · refine ⟨C ϖ * X - 1, fun h => ?_, ?_⟩
      · have h0 := congrArg (fun q : R[X] => q.coeff 0) h
        simp at h0
      · simp only [map_sub, map_mul, aeval_C, aeval_X, map_one]
        rw [mul_inv_cancel₀ hp, sub_self]
    · intro hint
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
      have h1 : algebraMap R (FractionRing R) (ϖ * y) = algebraMap R (FractionRing R) 1 := by
        rw [map_mul, hy, map_one, mul_inv_cancel₀ hp]
      exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ (hinj h1))
