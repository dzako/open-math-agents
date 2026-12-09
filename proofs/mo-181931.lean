import OMAStatements.S_mo_181931

theorem OMA.solution : type_of% @OMA.S_mo_181931.main := by
  intro K P _ _ rank det degree line hr hd v target hdeg
  refine ⟨v + line target - line (det v), ?_, ?_, ?_⟩
  · rw [map_sub, map_add, hr, hr]; ring
  · rw [map_sub, map_add, hd, hd]; abel
  · rw [map_sub, map_add, hd, hd, map_sub, map_add, hdeg]; abel
