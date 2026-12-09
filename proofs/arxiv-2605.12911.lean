import OMAStatements.S_arxiv_2605_12911
import Mathlib

open scoped TensorProduct
open UniversalEnvelopingAlgebra OMA.S_arxiv_2605_12911

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_12911.main := by
  intro L I _ _ _ X
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow]
  have hΔ : primitiveCoproduct (ι ℂ (X i)) = ι ℂ (X i) ⊗ₜ[ℂ] (1 : UniversalEnvelopingAlgebra ℂ L) + (1 : UniversalEnvelopingAlgebra ℂ L) ⊗ₜ[ℂ] ι ℂ (X i) := by
    unfold primitiveCoproduct
    rw [lift_ι_apply]
    rfl
  rw [hΔ, sq, add_mul, mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]
  simp only [one_mul, mul_one, ← sq, two_smul, one_pow]
  abel
