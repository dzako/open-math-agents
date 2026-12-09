import OMAReductions.R_oeis_a056927_R1_H1_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Step oeis-a056927.R1.H1.R1.H1: an explicit prime between m^2 and (m+1)^2 for each even
-- 64 ≤ m ≤ 213 (norm_num).

theorem OMA.solution : OMA.R_oeis_a056927_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a056927_R1_H1_R1.H1
  intro m h1 h2 he
  interval_cases m
  · exact ⟨4099, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨4357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨4637, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨4903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨5779, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨6089, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨6421, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨6733, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7057, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7411, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨7753, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨8101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨8467, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨8837, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨9221, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨9613, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨10007, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨10427, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨10831, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11239, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨11677, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨12101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨12547, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13001, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13457, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨13931, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨14401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨14887, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨15377, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨15877, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨16411, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨16901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨17957, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨18503, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19051, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨19603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨20173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨20743, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨21317, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨21911, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨22501, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨23719, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨24337, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨24967, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨25601, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨26249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨26903, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨27581, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨28229, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨28901, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨29587, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨30293, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨30977, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨31687, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨32401, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨33149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨33857, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨34603, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨35353, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨36107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨36871, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨37643, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨38431, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨39209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨40009, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨40813, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨41617, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨42437, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨43271, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨44101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
  · exact ⟨44953, by norm_num, by norm_num, by norm_num⟩
  · exact absurd he (by decide)
