import OMAReductions.R_oeis_a075469_R1

/-- Explicit symmetric prime pairs about `n^n` for `2 ≤ n ≤ 6`. -/
theorem OMA.solution : OMA.R_oeis_a075469_R1.H1 := by
  intro n hn₂ hn₆
  interval_cases n
  · refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num
