import OMAReductions.R_oeis_a072296_R1_H1_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a072296.R1.H1.R1.H2.R1.H1: each 60 < m <= 210 with m % 6 = 2 or 4 as a sum of two primes (norm_num).

theorem OMA.solution : OMA.R_oeis_a072296_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a072296_R1_H1_R1_H2_R1.H1
  intro m h1 h2 hm
  interval_cases m
  · omega
  · exact ⟨3, 59, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 61, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 61, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 67, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 71, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 73, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 79, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 83, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨5, 83, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 89, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨5, 89, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨19, 79, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 97, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 101, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 103, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 107, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨5, 113, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨13, 109, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨11, 113, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨19, 109, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 127, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 131, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨5, 131, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 137, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 139, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 139, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨11, 137, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 149, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 151, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 151, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 157, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 157, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 163, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 167, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨5, 167, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 173, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨5, 173, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 179, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 181, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 181, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨11, 179, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 191, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 193, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨3, 197, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨3, 199, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨7, 199, by norm_num, by norm_num, by norm_num⟩
  · omega
  · exact ⟨11, 197, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
