import OMAStatements.S_mo_267862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_267862.main := by
  refine ⟨finRotate 3, !![1,0,0;0,1,1;0,0,1], !![1,1,0;0,1,0;0,0,1], !![1,1,0;0,1,0;0,0,1], ?_⟩
  unfold OMA.S_mo_267862.InBoth OMA.S_mo_267862.Upper
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals first
    | (intro i; fin_cases i <;> rfl)
    | (intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd h (by decide)))
    | (ext i j; fin_cases i <;> fin_cases j <;> rfl)
    | skip
  · rintro ⟨_, _, h⟩
    have := h 2 1 (by decide)
    revert this; decide
