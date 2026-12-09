import OMAStatements.S_mo_283130

open scoped TensorProduct Matrix

theorem OMA.solution : type_of% @OMA.S_mo_283130.main := by
  refine ⟨?_, ?_⟩
  · intro K V W _ _ _ _ _ f n
    refine ⟨fun v v' => ?_, fun vs => ?_⟩
    · rw [TensorProduct.map_tmul]
    · exact exteriorPower.map_apply_ιMulti f vs
  · intro K V W _ _ _ _ _ m n b c
    refine ⟨fun A => ?_, fun f => ?_⟩
    · refine ⟨Matrix.toLin b c A, ?_, ?_⟩
      · exact LinearMap.toMatrix_toLin b c A
      · intro g hg
        have h : g = Matrix.toLin b c (LinearMap.toMatrix b c g) := (Matrix.toLin_toMatrix b c g).symm
        rw [h, hg]
    · exact LinearMap.toMatrix_transpose f
