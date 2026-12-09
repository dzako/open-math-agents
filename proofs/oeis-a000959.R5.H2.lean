import OMAReductions.R_oeis_a000959_R5

-- Step oeis-a000959.R5.H2: hypothesis H2 of reduction oeis-a000959.R5
-- Credit: @bobcy2015
-- H2 := ∀ t : ℕ, 1 ≤ t → t < 200 → gilbreath (b 2) t 1 ≤ 2

open OMA.S_oeis_a000959

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem OMA.solution : OMA.R_oeis_a000959_R5.H2 := by
  have h : ∀ t : Fin 200, 1 ≤ t.val → gilbreath (b 2) t.val 1 ≤ 2 := by
    decide +kernel
  intro t ht hlt
  exact h ⟨t, hlt⟩ ht

