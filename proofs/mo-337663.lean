import OMAStatements.S_mo_337663

theorem OMA.solution : type_of% @OMA.S_mo_337663.main := by
  have hn (r : ℝ) : deriv (fun t : ℝ => -t) r = -1 := by
    exact ((hasDerivAt_id r).neg).deriv
  refine ⟨fun x y => ?_, fun x y u v _ h => ?_, by norm_num⟩
  · norm_num [hn]
  · linarith
