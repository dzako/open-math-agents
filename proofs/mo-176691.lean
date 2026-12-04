import OMAStatements.S_mo_176691

theorem OMA.solution : type_of% @OMA.S_mo_176691.main := by
  refine ⟨fun s => ?_, fun s hs => ?_⟩
  · have hd : HasDerivAt (fun t : ℝ => 1 - t) (0 - 1) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
    simpa using hd
  · have h : (1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr hs.symm
    field_simp
    ring
