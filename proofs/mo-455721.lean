import OMAStatements.S_mo_455721

theorem OMA.solution : type_of% @OMA.S_mo_455721.main := by
  have h2 : OMA.S_mo_455721.ballOne.card = 5 := by
    simp [OMA.S_mo_455721.ballOne, OMA.S_mo_455721.generators, OMA.S_mo_455721.inverse]
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  refine ⟨?_, h2, by rw [h2]; norm_num⟩
  simp [OMA.S_mo_455721.generators, OMA.S_mo_455721.mul, OMA.S_mo_455721.inverse]
