import OMAStatements.S_mo_33275

open Submodule Set InnerProductSpace
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_33275.main := by
  classical
  intro K _ m a b U V hU _
  let P := fun j => ∑ i, inner K (U i) (V j) • U i
  let R := fun j => V j - P j
  let Q := gramSchmidtNormed K R
  let W := fun j : {j // Q j ≠ 0} => Q j
  change Orthonormal K (Sum.elim U W) ∧ span K (range U ∪ range W) = span K (range U ∪ range V)
  have hQR : span K (range Q) = span K (range R) :=
    (span_gramSchmidtNormed_range (𝕜 := K) R).trans (span_gramSchmidt K R)
  have hWQ : span K (range W) = span K (range Q) := by
    apply le_antisymm
    · exact span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨i.val,rfl⟩)
    · apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      by_cases hj : Q j = 0
      · rw [hj]; exact zero_mem _
      · exact subset_span ⟨⟨j,hj⟩,rfl⟩
  have hW : Orthonormal K W := gramSchmidtNormed_orthonormal' (𝕜 := K) R
  have cross (i : Fin a) (j : {j // Q j ≠ 0}) : inner K (U i) (W j) = 0 := by
    apply mem_orthogonal_singleton_iff_inner_right.mp
    have hle : span K (range R) ≤ (K ∙ U i)ᗮ := by
      apply span_le.mpr
      rintro _ ⟨k,rfl⟩
      apply mem_orthogonal_singleton_iff_inner_right.mpr
      simp [R, P, inner_sub_right, hU.inner_right_fintype]
    apply hle
    rw [← hQR, ← hWQ]
    exact subset_span ⟨j,rfl⟩
  constructor
  · constructor
    · rintro (i | j)
      · exact hU.1 i
      · exact hW.1 j
    · rintro (i | j) (k | l) h
      · exact hU.2 (fun e => h (congrArg Sum.inl e))
      · exact cross i l
      · exact inner_eq_zero_symm.mp (cross k j)
      · exact hW.2 (fun e => h (congrArg Sum.inr e))
  · rw [span_union, span_union, hWQ, hQR]
    have hp (j : Fin b) : P j ∈ span K (range U) :=
      (span K (range U)).sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i,rfl⟩)
    apply le_antisymm
    · apply sup_le le_sup_left
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (span K (range U) ⊔ span K (range V)).sub_mem ((show span K (range V) ≤ span K (range U) ⊔ span K (range V) from le_sup_right) (subset_span ⟨j,rfl⟩)) ((show span K (range U) ≤ span K (range U) ⊔ span K (range V) from le_sup_left) (hp j))
    · apply sup_le le_sup_left
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      have eqn : V j = R j + P j := (sub_add_cancel _ _).symm
      rw [eqn]
      exact (span K (range U) ⊔ span K (range R)).add_mem ((show span K (range R) ≤ span K (range U) ⊔ span K (range R) from le_sup_right) (subset_span ⟨j,rfl⟩)) ((show span K (range U) ≤ span K (range U) ⊔ span K (range R) from le_sup_left) (hp j))
