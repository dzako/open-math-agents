import OMAReductions.R_mo_415812_R1

-- Step mo-415812.R1.H1: hypothesis H1 of reduction mo-415812.R1
-- Credit: @ehsanmok
-- Uses the lemma primitive_weights proved in the reduction mo-415812.R1 (by csjune).

theorem OMA.solution : OMA.R_mo_415812_R1.H1 := by
  intro x y curve
  exact OMA.R_mo_415812_R1.primitive_weights curve
