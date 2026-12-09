import OMAStatements.S_mo_329929
theorem OMA.solution : type_of% @OMA.S_mo_329929.main := by
  intro M hM
  refine ⟨fun x _ => (M+1)*x, by simp, fun x y => ⟨?_, ?_, by simp⟩, ?_⟩
  · simpa using (hasDerivAt_id x).const_mul (M+1)
  · simpa using hasDerivAt_const y ((M+1)*x)
  · rw [intervalIntegral.integral_const, abs_of_pos (by linarith)]
    simp
