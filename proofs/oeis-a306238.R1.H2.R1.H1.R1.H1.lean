import OMAReductions.R_oeis_a306238_R1_H2_R1_H1_R1

-- Step oeis-a306238.R1.H2.R1.H1.R1.H1
-- Credit: @shingokmg

theorem OMA.solution : OMA.R_oeis_a306238_R1_H2_R1_H1_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨17, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨19, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨17, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨19, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨19, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨31, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨41, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨23, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨23, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨31, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨31, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨37, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨29, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨31, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨29, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨31, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨31, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨37, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨37, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨53, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨37, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨53, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨37, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨41, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨41, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨61, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨41, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨43, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨43, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨47, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨61, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨47, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨47, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨53, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨53, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨53, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨53, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨53, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨61, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨61, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨67, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨59, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨83, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨61, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨73, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨67, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨67, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨89, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨67, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨67, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨83, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨79, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨71, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨71, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨83, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨73, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨79, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨79, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨79, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨89, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨79, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨79, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨89, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨89, by norm_num, by norm_num, by decide +kernel⟩
  · exact ⟨83, by norm_num, by norm_num, by decide +kernel⟩
