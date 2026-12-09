import OMAReductions.R_oeis_a075409_R1

/-- Explicit symmetric prime pairs about each factorial from `2!` through `8!`. -/
theorem OMA.solution : OMA.R_oeis_a075409_R1.H1 := by
  intro n hn₂ hn₈
  interval_cases n
  · refine ⟨0, ?_, ?_, ?_⟩ <;> norm_num [Nat.factorial]
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num [Nat.factorial]
  · refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num [Nat.factorial]
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num [Nat.factorial]
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num [Nat.factorial]
  · refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num [Nat.factorial]
  · refine ⟨31, ?_, ?_, ?_⟩ <;> norm_num [Nat.factorial]
