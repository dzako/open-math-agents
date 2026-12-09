import OMAStatements.S_mo_410566
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_410566.main := by
  intro m A11 a12 a21 α hA hdet v1
  haveI : Invertible A11 := A11.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hA)
  have hinl : ∀ i, ((OMA.S_mo_410566.blockA A11 a12 a21 α).mulVec (Sum.elim v1 (fun _ => 1)))
      (Sum.inl i) = (A11.mulVec v1 + a12) i := by
    intro i
    simp [OMA.S_mo_410566.blockA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks, Matrix.replicateCol]
  have hinr : ((OMA.S_mo_410566.blockA A11 a12 a21 α).mulVec (Sum.elim v1 (fun _ => 1)))
      (Sum.inr ()) = a21 ⬝ᵥ v1 + α := by
    simp [OMA.S_mo_410566.blockA, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks, Matrix.replicateRow]
  -- Schur complement: `α = a21 ⬝ A11⁻¹ a12`.
  have hschur : α = a21 ⬝ᵥ (⅟A11 *ᵥ a12) := by
    unfold OMA.S_mo_410566.blockA at hdet
    rw [det_fromBlocks₁₁, mul_eq_zero] at hdet
    rcases hdet with h | h
    · exact absurd h hA
    · rw [Matrix.det_unique] at h
      have e : (replicateRow Unit a21 * ⅟A11 * replicateCol Unit a12) default default =
          a21 ⬝ᵥ (⅟A11 *ᵥ a12) := by
        simp only [Matrix.mul_apply, replicateRow_apply, replicateCol_apply, dotProduct,
          Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      simp only [Matrix.sub_apply, Matrix.of_apply] at h
      rw [e] at h
      linarith
  constructor
  · intro h
    funext i
    have := congrFun h (Sum.inl i)
    rw [hinl] at this
    simpa using this
  · intro h
    have hv : v1 = ⅟A11 *ᵥ (-a12) := by
      have h' : A11 *ᵥ v1 = -a12 := eq_neg_of_add_eq_zero_left h
      rw [← h', Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]
    funext x
    rcases x with i | u
    · rw [hinl, h]; rfl
    · rcases u
      rw [hinr, hv, Matrix.mulVec_neg, dotProduct_neg, hschur]
      simp
