import OMAStatements.S_mo_54295
import Mathlib

open scoped Kronecker Matrix

theorem OMA.solution : type_of% @OMA.S_mo_54295.main := by
  intro n X Y
  ext ⟨i, j⟩
  simp [Matrix.mulVec, dotProduct, Matrix.vec, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Fintype.sum_prod_type]
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1 <;> (refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring)
