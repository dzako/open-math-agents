import OMAReductions.R_oeis_a035050_R1

set_option maxRecDepth 1000000 in
theorem OMA.solution : OMA.R_oeis_a035050_R1.H1 := by
  intro n h1 h2
  interval_cases n <;> first
    | refine ⟨1, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨2, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨5, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨7, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨11, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨15, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨20, ?_, ?_, ?_⟩ <;> norm_num <;> done
    | refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num <;> done
