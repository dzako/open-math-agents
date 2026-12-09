import OMAReductions.R_oeis_a291624_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a291624.R1.H2.R1.H1: for each 300 < n ≤ 400 not divisible by 4, explicit x, y, z, w
-- with n = x^2+y^2+z^2+w^2 and p - 2, p, p + 4 prime for p = x + 2y + 5z (norm_num); 4 ∣ n cases by omega.

theorem OMA.solution : OMA.R_oeis_a291624_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a291624_R1_H2_R1.H1
  intro n h1 h2 _ h4
  interval_cases n
  · exact ⟨16, 6, 3, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 2, 3, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨7, 0, 0, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 1, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 0, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨8, 0, 7, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 9, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 9, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨13, 0, 0, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 13, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 0, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨9, 2, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 0, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 9, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨8, 0, 1, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3, 0, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 0, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨1, 16, 2, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 0, 1, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 0, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 5, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨11, 4, 0, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 0, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 9, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 0, 2, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 0, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 1, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 1, 1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1, 2, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨2, 18, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 1, 5, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1, 0, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨18, 0, 5, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 0, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨18, 0, 5, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 1, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 8, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨17, 8, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 18, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 5, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨19, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 19, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 1, 1, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨19, 0, 0, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨7, 8, 16, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 0, 0, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 19, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨7, 18, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 7, 1, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨0, 4, 19, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 4, 19, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, 9, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨4, 2, 19, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, 18, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, 18, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨4, 12, 15, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 0, 0, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 19, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨8, 0, 1, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 0, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨14, 0, 1, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 15, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨19, 0, 0, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 19, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · omega
