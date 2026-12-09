import OMAStatements.S_mo_155953

theorem OMA.solution : type_of% @OMA.S_mo_155953.main := by
  constructor
  · intro m
    refine le_antisymm (Nat.find_le (Nat.lt_succ_self m)) ?_
    exact Nat.find_spec (show ∃ n : ℕ, m < n from ⟨m + 1, Nat.lt_succ_self m⟩)
  · have hfun : (fun m : ℕ => (((m + 1 : ℕ) : ℝ) - m) / Real.sqrt m) =
        (fun m : ℕ => (1 : ℝ) / Real.sqrt m) := by
      ext m
      simp
    rw [hfun]
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
