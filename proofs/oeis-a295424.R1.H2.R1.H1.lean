import OMAReductions.R_oeis_a295424_R1_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a295424.R1.H2.R1.H1: each even 600 < n <= 750 as p + q with p, q prime and p a member
-- of a twin-prime pair (p - 2 or p + 2 prime), all by norm_num.

theorem OMA.solution : OMA.R_oeis_a295424_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a295424_R1_H2_R1.H1
  intro n h1 h2 he h4
  interval_cases n
  · exact absurd he (by decide)
  · exact ⟨3, 599, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 601, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 601, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 601, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 607, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 607, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 607, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 613, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 613, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 617, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 619, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 619, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 619, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 617, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 619, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 619, by norm_num, by norm_num, by norm_num, 11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 631, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 631, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 631, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41, 599, by norm_num, by norm_num, by norm_num, 43, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 631, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 641, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 643, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 643, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 647, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 647, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 647, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 653, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 653, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 653, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 659, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 661, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 661, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 661, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 659, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 661, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13, 661, by norm_num, by norm_num, by norm_num, 11, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 673, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 673, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 677, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 677, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 677, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 683, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 683, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 683, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 673, by norm_num, by norm_num, by norm_num, 17, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 691, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 691, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 691, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 683, by norm_num, by norm_num, by norm_num, 19, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 691, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 701, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 701, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 701, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 691, by norm_num, by norm_num, by norm_num, 17, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 709, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 709, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 709, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17, 701, by norm_num, by norm_num, by norm_num, 19, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11, 709, by norm_num, by norm_num, by norm_num, 13, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 719, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 719, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 719, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19, 709, by norm_num, by norm_num, by norm_num, 17, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 727, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 727, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 727, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 733, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 733, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 733, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 739, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 739, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨3, 743, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5, 743, by norm_num, by norm_num, by norm_num, 3, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7, 743, by norm_num, by norm_num, by norm_num, 5, by norm_num, by norm_num⟩
