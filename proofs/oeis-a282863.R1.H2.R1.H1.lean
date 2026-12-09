import OMAReductions.R_oeis_a282863_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a282863.R1.H2.R1.H1: explicit x, y, z, w with n = x^2+y^2+z^2+w^2 and
-- 72x^3 + (y - z)^3 = (2m)^2, for each 300 < n ≤ 400 (checked by norm_num).

theorem OMA.solution : OMA.R_oeis_a282863_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a282863_R1_H2_R1.H1
  intro n h1 h2
  interval_cases n
  · exact ⟨2, 2, 2, 17, by norm_num, 12, by norm_num⟩
  · exact ⟨3, 0, 2, 17, by norm_num, 22, by norm_num⟩
  · exact ⟨1, 9, 11, 10, by norm_num, 4, by norm_num⟩
  · exact ⟨12, 4, 12, 0, by norm_num, 176, by norm_num⟩
  · exact ⟨0, 4, 0, 17, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 17, 1, 4, by norm_num, 32, by norm_num⟩
  · exact ⟨0, 3, 3, 17, by norm_num, 0, by norm_num⟩
  · exact ⟨12, 0, 8, 10, by norm_num, 176, by norm_num⟩
  · exact ⟨1, 4, 6, 16, by norm_num, 4, by norm_num⟩
  · exact ⟨1, 2, 4, 17, by norm_num, 4, by norm_num⟩
  · exact ⟨2, 1, 9, 15, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 14, 10, 4, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 12, 12, 5, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 7, 3, 16, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 17, 1, 5, by norm_num, 32, by norm_num⟩
  · exact ⟨1, 11, 13, 5, by norm_num, 4, by norm_num⟩
  · exact ⟨2, 12, 0, 13, by norm_num, 24, by norm_num⟩
  · exact ⟨2, 17, 5, 0, by norm_num, 24, by norm_num⟩
  · exact ⟨2, 17, 5, 1, by norm_num, 24, by norm_num⟩
  · exact ⟨8, 0, 0, 16, by norm_num, 96, by norm_num⟩
  · exact ⟨0, 4, 4, 17, by norm_num, 0, by norm_num⟩
  · exact ⟨8, 1, 1, 16, by norm_num, 96, by norm_num⟩
  · exact ⟨0, 7, 7, 15, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 0, 0, 18, by norm_num, 0, by norm_num⟩
  · exact ⟨18, 0, 0, 1, by norm_num, 324, by norm_num⟩
  · exact ⟨18, 1, 1, 0, by norm_num, 324, by norm_num⟩
  · exact ⟨18, 1, 1, 1, by norm_num, 324, by norm_num⟩
  · exact ⟨0, 18, 2, 0, by norm_num, 32, by norm_num⟩
  · exact ⟨1, 0, 2, 18, by norm_num, 4, by norm_num⟩
  · exact ⟨18, 1, 1, 2, by norm_num, 324, by norm_num⟩
  · exact ⟨0, 9, 5, 15, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 18, 2, 2, by norm_num, 32, by norm_num⟩
  · exact ⟨18, 0, 0, 3, by norm_num, 324, by norm_num⟩
  · exact ⟨1, 8, 10, 13, by norm_num, 4, by norm_num⟩
  · exact ⟨18, 1, 1, 3, by norm_num, 324, by norm_num⟩
  · exact ⟨4, 0, 8, 16, by norm_num, 32, by norm_num⟩
  · exact ⟨0, 16, 0, 9, by norm_num, 32, by norm_num⟩
  · exact ⟨0, 13, 13, 0, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 17, 1, 7, by norm_num, 32, by norm_num⟩
  · exact ⟨18, 0, 0, 4, by norm_num, 324, by norm_num⟩
  · exact ⟨1, 12, 14, 0, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 13, 13, 2, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 13, 13, 1, by norm_num, 12, by norm_num⟩
  · exact ⟨0, 18, 2, 4, by norm_num, 32, by norm_num⟩
  · exact ⟨0, 14, 10, 7, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 15, 11, 0, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 15, 11, 1, by norm_num, 4, by norm_num⟩
  · exact ⟨18, 2, 2, 4, by norm_num, 324, by norm_num⟩
  · exact ⟨18, 0, 0, 5, by norm_num, 324, by norm_num⟩
  · exact ⟨0, 5, 1, 18, by norm_num, 4, by norm_num⟩
  · exact ⟨18, 1, 1, 5, by norm_num, 324, by norm_num⟩
  · exact ⟨8, 12, 12, 0, by norm_num, 96, by norm_num⟩
  · exact ⟨8, 0, 0, 17, by norm_num, 96, by norm_num⟩
  · exact ⟨0, 17, 1, 8, by norm_num, 32, by norm_num⟩
  · exact ⟨0, 15, 11, 3, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 16, 0, 10, by norm_num, 32, by norm_num⟩
  · exact ⟨2, 0, 8, 17, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 9, 9, 14, by norm_num, 0, by norm_num⟩
  · exact ⟨1, 3, 5, 18, by norm_num, 4, by norm_num⟩
  · exact ⟨18, 0, 0, 6, by norm_num, 324, by norm_num⟩
  · exact ⟨0, 0, 0, 19, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 15, 11, 4, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 1, 1, 19, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 18, 2, 6, by norm_num, 32, by norm_num⟩
  · exact ⟨2, 0, 0, 19, by norm_num, 12, by norm_num⟩
  · exact ⟨1, 0, 2, 19, by norm_num, 4, by norm_num⟩
  · exact ⟨2, 1, 1, 19, by norm_num, 12, by norm_num⟩
  · exact ⟨2, 18, 6, 2, by norm_num, 24, by norm_num⟩
  · exact ⟨0, 2, 2, 19, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 19, 3, 0, by norm_num, 32, by norm_num⟩
  · exact ⟨0, 19, 3, 1, by norm_num, 32, by norm_num⟩
  · exact ⟨1, 1, 3, 19, by norm_num, 4, by norm_num⟩
  · exact ⟨18, 0, 0, 7, by norm_num, 324, by norm_num⟩
  · exact ⟨0, 19, 3, 2, by norm_num, 32, by norm_num⟩
  · exact ⟨18, 1, 1, 7, by norm_num, 324, by norm_num⟩
  · exact ⟨12, 6, 14, 0, by norm_num, 176, by norm_num⟩
  · exact ⟨0, 4, 0, 19, by norm_num, 4, by norm_num⟩
  · exact ⟨2, 9, 17, 2, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 19, 3, 3, by norm_num, 32, by norm_num⟩
  · exact ⟨3, 1, 3, 19, by norm_num, 22, by norm_num⟩
  · exact ⟨5, 16, 10, 0, by norm_num, 48, by norm_num⟩
  · exact ⟨0, 7, 3, 18, by norm_num, 4, by norm_num⟩
  · exact ⟨2, 3, 3, 19, by norm_num, 12, by norm_num⟩
  · exact ⟨0, 8, 8, 16, by norm_num, 0, by norm_num⟩
  · exact ⟨5, 6, 0, 18, by norm_num, 48, by norm_num⟩
  · exact ⟨0, 19, 3, 4, by norm_num, 32, by norm_num⟩
  · exact ⟨0, 5, 1, 19, by norm_num, 4, by norm_num⟩
  · exact ⟨18, 0, 0, 8, by norm_num, 324, by norm_num⟩
  · exact ⟨1, 10, 12, 12, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 17, 1, 10, by norm_num, 32, by norm_num⟩
  · exact ⟨1, 11, 13, 10, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 14, 14, 0, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 14, 14, 1, by norm_num, 0, by norm_num⟩
  · exact ⟨0, 13, 9, 12, by norm_num, 4, by norm_num⟩
  · exact ⟨1, 13, 15, 0, by norm_num, 4, by norm_num⟩
  · exact ⟨0, 14, 14, 2, by norm_num, 0, by norm_num⟩
  · exact ⟨2, 14, 14, 1, by norm_num, 12, by norm_num⟩
  · exact ⟨5, 12, 2, 15, by norm_num, 50, by norm_num⟩
  · exact ⟨2, 13, 1, 15, by norm_num, 24, by norm_num⟩
  · exact ⟨0, 0, 0, 20, by norm_num, 0, by norm_num⟩
