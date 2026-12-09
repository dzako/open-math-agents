import OMAReductions.R_oeis_a020744_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a020744.R1.H2.R1.H1: each odd 5 < m ≤ 155 as a sum of three primes (norm_num).

theorem OMA.solution : OMA.R_oeis_a020744_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a020744_R1_H2_R1.H1
  intro m h1 h2 ho
  interval_cases m
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 5, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 5, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 5, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 5, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 59, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 5, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 71, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 5, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 79, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 5, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 5, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 7, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 101, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 103, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 107, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 5, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 7, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 13, 109, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 11, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 13, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 127, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 5, 131, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 3, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 5, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 7, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨3, 11, 137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by decide)
  · exact ⟨2, 2, 151, by norm_num, by norm_num, by norm_num, by norm_num⟩
