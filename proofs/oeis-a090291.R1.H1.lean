import OMAReductions.R_oeis_a090291_R1

open OMA.S_oeis_a090291

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a090291_R1.H1 := by
  intro n hn h3
  interval_cases n
  · refine ⟨3, by decide, by decide, ?_⟩
    intro k hk
    interval_cases k <;> decide
  · refine ⟨11, by decide, by decide, ?_⟩
    intro k hk
    interval_cases k <;> decide
  · refine ⟨23, by decide, by decide, ?_⟩
    intro k hk
    interval_cases k <;> decide

