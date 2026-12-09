import OMAReductions.R_oeis_a068704_R1

open OMA.S_oeis_a068704

theorem OMA.solution : OMA.R_oeis_a068704_R1.H1 := by
  intro n h1 h10
  interval_cases n
  · exact ⟨1, by omega, by rw [show powerConcat 1 1 = 11 by decide]; norm_num⟩
  · exact ⟨2, by omega, by rw [show powerConcat 2 2 = 421 by decide]; norm_num⟩
  · exact ⟨1, by omega, by rw [show powerConcat 3 1 = 31 by decide]; norm_num⟩
  · exact ⟨1, by omega, by rw [show powerConcat 4 1 = 41 by decide]; norm_num⟩
  · exact ⟨2, by omega, by rw [show powerConcat 5 2 = 2551 by decide]; norm_num⟩
  · exact ⟨1, by omega, by rw [show powerConcat 6 1 = 61 by decide]; norm_num⟩
  · exact ⟨1, by omega, by rw [show powerConcat 7 1 = 71 by decide]; norm_num⟩
  · exact ⟨2, by omega, by rw [show powerConcat 8 2 = 6481 by decide]; norm_num⟩
  · exact ⟨2, by omega, by rw [show powerConcat 9 2 = 8191 by decide]; norm_num⟩
  · exact ⟨1, by omega, by rw [show powerConcat 10 1 = 101 by decide]; norm_num⟩
