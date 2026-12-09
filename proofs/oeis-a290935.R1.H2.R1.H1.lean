import OMAReductions.R_oeis_a290935_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a290935.R1.H2.R1.H1: explicit x, y, z, w with 2n+1 = x^2+y^2+z^2+w^2 and
-- x^2+3y^2+5z^2+7w^2 and that minus 2 both prime, for each 300 < n ≤ 400 (norm_num).

theorem OMA.solution : OMA.R_oeis_a290935_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a290935_R1_H2_R1.H1
  intro n h1 h2
  interval_cases n
  · exact ⟨1, 3, 8, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 3, 24, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 22, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 10, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 21, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 16, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 11, 22, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 6, 24, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 21, 3, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, 14, 20, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 18, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 16, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 23, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 18, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 13, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 17, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 3, 25, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 24, 6, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 2, 25, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 24, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 19, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 4, 20, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 9, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 22, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 25, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 3, 24, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 5, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 16, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 15, 12, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 6, 0, 25, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 13, 22, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 10, 9, 22, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 5, 25, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 20, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 18, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 0, 12, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 25, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 24, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 26, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 26, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 15, 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 16, 20, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7, 25, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 3, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 1, 20, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 22, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 9, 18, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 2, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 13, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 8, 21, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 26, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 26, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 15, 15, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 26, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 26, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 24, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 21, 15, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 17, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 21, 9, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 16, 20, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 1, 25, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 18, 20, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 23, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 20, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 21, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 0, 27, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 25, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 26, 6, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 15, 15, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 4, 20, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 17, 3, 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 15, 6, 22, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 7, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 27, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 23, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 22, 16, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 27, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 24, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 11, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 8, 24, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 15, 3, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 23, 14, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 14, 9, 21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 21, 18, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, 11, 25, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 10, 12, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 10, 25, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 10, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 9, 24, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 26, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 5, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13, 6, 24, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 9, 25, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 8, 20, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 21, 18, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 0, 27, 8, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 1, 28, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 16, 21, 10, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 26, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 20, 20, by norm_num, by norm_num, by norm_num⟩
