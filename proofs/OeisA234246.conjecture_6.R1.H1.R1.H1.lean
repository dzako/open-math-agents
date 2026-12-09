import OMAReductions.R_OeisA234246_conjecture_6_R1_H1_R1

-- Step OeisA234246.conjecture_6.R1.H1.R1.H1: hypothesis H1 of reduction OeisA234246.conjecture_6.R1.H1.R1
-- Credit: @circular-reference-101

theorem OMA.solution : OMA.R_OeisA234246_conjecture_6_R1_H1_R1.H1 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨9, 9, 3, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨9, 57, 6, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨25, 63, 7, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨15, 105, 7, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨27, 95, 9, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨35, 105, 8, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨39, 161, 12, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨21, 183, 11, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨21, 185, 12, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨49, 215, 14, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨77, 195, 12, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨21, 273, 12, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨93, 209, 15, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨25, 301, 16, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨91, 303, 16, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨33, 627, 19, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨45, 621, 20, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨99, 581, 23, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨63, 803, 27, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨81, 981, 26, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨247, 1075, 32, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨207, 1415, 35, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨133, 1615, 35, by decide, by decide, by norm_num, by decide +kernel⟩
  · exact ⟨35, 2187, 38, by decide, by decide, by norm_num, by decide +kernel⟩
